module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Repetition count in Theorem 10 of arXiv:2507.10501v2

Select the least integer satisfying the precision inequality after raising
to a positive integral power. This avoids numerical roots and the need to
distinguish exact integers in the ceiling step.
-/

@[expose] public section

namespace QatlibQuantumSimulation.ProdForm25

/-- If the aggregate scale is at least one and the tolerance is in (0,1],
the minimum feasible repetition count also obeys the small-step condition.
Its cost to the power p is within a factor 2^p of the continuous relaxation. -/
theorem choose_steps {p : ℕ} (hp : p ≠ 0) {c ε : ℝ} (hc : 1 ≤ c)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ m : ℕ, 0 < m ∧ c ≤ m ∧ c^(p+1) ≤ (m : ℝ)^p * ε ∧
      (m : ℝ)^p * ε ≤ (2 : ℝ)^p * c^(p+1) := by
  classical
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have feasible : ∃ m : ℕ, c^(p+1) ≤ (m : ℝ)^p * ε := by
    obtain ⟨n, hn⟩ := exists_nat_gt (c^(p+1) / ε)
    have h1 : 1 ≤ (n : ℝ) :=
      (one_le_div he |>.2 (he'.trans (one_le_pow₀ hc))).trans hn.le
    exact ⟨n, (div_le_iff₀ he).mp (hn.le.trans (le_self_pow₀ h1 hp))⟩
  let m := Nat.find feasible
  have lower : c^(p+1) ≤ (m : ℝ)^p * ε := Nat.find_spec feasible
  have hcm : c ≤ m := by
    apply le_of_pow_le_pow_left₀ hp (Nat.cast_nonneg m)
    exact (pow_le_pow_right₀ hc (Nat.le_succ p)).trans (lower.trans
      (mul_le_of_le_one_right (by positivity) he'))
  have hm : 0 < m := by exact_mod_cast hc0.trans_le hcm
  refine ⟨m, hm, hcm, lower, ?_⟩
  by_cases h : m = 1
  · rw [h, Nat.cast_one, one_pow, one_mul]
    exact he'.trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ hc))
  have prev : ((m-1 : ℕ) : ℝ)^p * ε < c^(p+1) :=
    lt_of_not_ge (Nat.find_min feasible (show m-1 < m by omega))
  have hdouble : (m : ℝ) ≤ 2 * ((m-1 : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ 2 * (m-1) by omega)
  calc
    _ ≤ (2 * ((m-1 : ℕ) : ℝ))^p * ε := by gcongr
    _ = 2^p * (((m-1 : ℕ) : ℝ)^p * ε) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := by gcongr

/-- The power-form exponential count of Theorem 10, with k denoting half-order minus one.
Here u is L times the magnitude of the largest generator times absolute time. -/
theorem exponential_budget (k L : ℕ) {u ε : ℝ} (hu : 0 ≤ u)
    (hc : 1 ≤ 2 * 5^k * u) (he : 0 < ε) (he' : ε ≤ 1) :
    let p := 2*(k+1)
    ∃ m : ℕ, 0 < m ∧ 2 * 5^k * u ≤ m ∧ (2 * 5^k * u)^(p+1) ≤ (m : ℝ)^p * ε ∧
      ((m * (2 * L * 5^k) : ℕ) : ℝ)^p * ε ≤
        ((L : ℝ) * 5^p)^p * u^(p+1) := by
  let p := 2*(k+1)
  obtain ⟨m, hm, small, lower, upper⟩ := choose_steps (p := p) (by unfold p; omega) hc he he'
  refine ⟨m, hm, small, lower, ?_⟩
  have factor : (2:ℝ)*5^k ≤ 3^p := by
    rw [show p = 2*(k+1) from rfl, pow_mul, pow_succ, mul_comm (2:ℝ)]
    gcongr <;> norm_num
  have coeff : (2*(L:ℝ)*5^k) * 2 * (2*5^k) * 3 ≤ L * 5^p := by
    rw [show p = 2*(k+1) from rfl, mul_comm 2 (k+1), pow_mul, pow_succ (5:ℝ) k]
    nlinarith [show 0 ≤ (L:ℝ)*(5^k)^2 by positivity]
  push_cast
  calc
    _ = (2*(L:ℝ)*5^k)^p * ((m:ℝ)^p * ε) := by rw [mul_pow]; ring
    _ ≤ (2*(L:ℝ)*5^k)^p * (2^p * (2 * 5^k * u)^(p+1)) := by gcongr
    _ = ((2*(L:ℝ)*5^k) * 2 * (2*5^k))^p * (2*5^k) * u^(p+1) := by
      rw [mul_pow (2 * 5^k) u, pow_succ (2 * 5^k : ℝ)]
      simp only [mul_pow]
      ring
    _ ≤ ((2*(L:ℝ)*5^k) * 2 * (2*5^k))^p * 3^p * u^(p+1) := by gcongr
    _ ≤ _ := by rw [← mul_pow]; gcongr

end QatlibQuantumSimulation.ProdForm25
