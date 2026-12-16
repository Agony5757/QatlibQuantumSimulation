module

public import QatlibQuantumSimulation.Papers.ProdForm25.Steps
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.RecursiveSuzuki.RecursiveSuzukiConsumers
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Time evolution with a certified count of exponentials

Theorem 10 and Lemma 4 of arXiv:2507.10501v2. The generators are the
skew-Hermitian matrices −iH. The index k here starts at zero, so the
order in the paper is p = 2(k+1). The count includes both central half-steps.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki

namespace QatlibQuantumSimulation.ProdForm25

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem mass_bounds (hs : List (Matrix I I ℂ)) {b : ℝ}
    (bound : ∀ X ∈ hs, ‖X‖ ≤ b) :
    suzukiMass hs ≤ hs.length * b ∧ ‖hs.sum‖ ≤ hs.length * b := by
  induction hs with
  | nil => simp [suzukiMass]
  | cons X xs ih =>
    obtain ⟨a, c⟩ := ih (fun Y hY => bound Y (by simp [hY]))
    have v := bound X (by simp)
    simp only [suzukiMass, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul] at *
    exact ⟨by linarith, (norm_add_le _ _).trans (by linarith)⟩

private theorem budget_le {x : ℝ} (hx : x ≤ 1) (hx0 : 0 ≤ x)
    (k m : ℕ) :
    2 * m * Real.exp x * x^(2*k+3) / ((2*k+3).factorial : ℝ) ≤ m * x^(2*k+3) := by
  have fact : (6:ℝ) ≤ (2*k+3).factorial := by
    exact_mod_cast (show 6 ≤ (2*k+3).factorial from
      Nat.factorial_le (show 3 ≤ 2*k+3 by omega))
  have e : 2 * Real.exp x ≤ (2*k+3).factorial := by
    linarith [(Real.exp_le_exp.mpr hx).trans Real.exp_one_lt_three.le]
  apply (div_le_iff₀ (show (0:ℝ) < (2*k+3).factorial by linarith)).mpr
  calc
    _ = (m * x^(2*k+3)) * (2 * Real.exp x) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e (by positivity)

/-- Lemma 4. A uniform spectral norm bound gives a certified finite-repetition error.
The small-step condition is checked at the same repetition count as the executed word. -/
theorem segment_bound (hs : List (Matrix I I ℂ)) (k m : ℕ) (t : ℝ)
    (anti : ∀ X ∈ hs, Xᴴ = -X) {b : ℝ} (hb : 0 ≤ b)
    (bound : ∀ X ∈ hs, ‖X‖ ≤ b) (hm : 0 < m)
    (small : 2 * 5^k * (hs.length * b * |t|) ≤ m) :
    ‖(recursiveSuzukiWord hs k t m).prod - NormedSpace.exp (t • hs.sum)‖ ≤
      (2 * 5^k * (hs.length * b * |t|))^(2*k+3) / (m : ℝ)^(2*k+2) := by
  let a := (3 : ℝ)^k * suzukiMass hs + ‖hs.sum‖
  let c := (2 : ℝ) * 5^k * (hs.length * b * |t|)
  obtain ⟨h₁,h₂⟩ := mass_bounds hs bound
  have h0 : 0 ≤ suzukiMass hs := by
    unfold suzukiMass
    apply List.sum_nonneg
    intro x hx
    obtain ⟨X, _, rfl⟩ := List.mem_map.mp hx
    exact norm_nonneg X
  have hbase : a ≤ 2 * 5^k * (hs.length * b) := by
    have h3 : (3:ℝ)^k ≤ 5^k := by gcongr; norm_num
    have h5 : (1:ℝ) ≤ 5^k := one_le_pow₀ (by norm_num)
    unfold a
    linarith [mul_le_mul h3 h₁ h0 (by positivity), mul_le_mul_of_nonneg_right h5
      (show 0 ≤ (hs.length : ℝ) * b by positivity)]
  have hm' : 0 < (m:ℝ) := by positivity
  have upper : a * |t/m| ≤ c / m := by
    rw [abs_div, abs_of_pos hm', ← mul_div_assoc]
    unfold c
    exact div_le_div_of_nonneg_right (by rw [← mul_assoc]; gcongr) hm'.le
  have hx : a * |t/m| ≤ 1 := upper.trans ((div_le_one hm').mpr small)
  have hp : 0 ≤ a * |t/m| := by unfold a; positivity
  apply (recursive_suzuki_actual_simulation_and_cost I hs k m t anti hm).2.2.trans
  apply (budget_le hx hp k m).trans
  calc
    _ ≤ m * (c / m)^(2*k+3) := by gcongr
    _ = c^(2*k+3) / (m : ℝ)^(2*k+2) := by rw [div_pow, pow_succ (m:ℝ)]; field_simp

/-- Theorem 10, in the equivalent p-th power form with positive precision.
There is a single explicit recursive product meeting the tolerance and the
unfused exponential budget. An exponential is not an elementary hardware gate. -/
theorem simulation_budget (hs : List (Matrix I I ℂ)) (k : ℕ) (t : ℝ)
    (anti : ∀ X ∈ hs, Xᴴ = -X) {b ε : ℝ} (hb : 0 ≤ b)
    (bound : ∀ X ∈ hs, ‖X‖ ≤ b) (he : 0 < ε) (he' : ε ≤ 1)
    (scale : 1 ≤ 2 * 5^k * (hs.length * b * |t|)) :
    let p := 2*(k+1)
    ∃ m : ℕ, 0 < m ∧
      let w := recursiveSuzukiWord hs k t m
      w.prod ∈ Matrix.unitaryGroup I ℂ ∧
      ‖w.prod - NormedSpace.exp (t • hs.sum)‖ ≤ ε ∧
      (w.length : ℝ)^p * ε ≤ ((hs.length : ℝ) * 5^p)^p * (hs.length * b * |t|)^(p+1) := by
  obtain ⟨m, hm, small, lower, cost⟩ :=
    exponential_budget k hs.length (u := hs.length * b * |t|) (by positivity) scale he he'
  obtain ⟨hu, length, _⟩ := recursive_suzuki_actual_simulation_and_cost I hs k m t anti hm
  refine ⟨m, hm, hu, ?_, ?_⟩
  · apply (segment_bound hs k m t anti hb bound hm small).trans
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm ε, show 2*k+2 = 2*(k+1) by omega, show 2*k+3 = 2*(k+1)+1 by omega]
    exact lower
  · rw [length]
    exact cost

end QatlibQuantumSimulation.ProdForm25
