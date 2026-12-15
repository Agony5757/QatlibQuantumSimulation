module

public import QatlibQuantumSimulation.Papers.BanachSuzuki23.Coefficients
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.GeneralTrotterOrderConsumers

/-!
# Actual matrix error for the first binary and triple Jordan products

Wang, arXiv:2306.13791v4, Theorems 2.1 and 3.1. The estimate here is for
one step in the finite complex matrix algebra. There is no Hermitian hypothesis.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.SuzukiFourth

namespace QatlibQuantumSimulation.BanachSuzuki23

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

private noncomputable def trunc (xs : List M) (t : ℝ) : M :=
  ∑ n ∈ Finset.range 3, t^n • suzukiSeries xs n

private theorem approx (xs : List M) (t b : ℝ) (le : suzukiMass xs ≤ b) :
    ‖suzukiExponentialWord xs t - trunc xs t‖ ≤ Real.exp (|t| * b) * (|t| * b)^3 / 6 := by
  have h := general_trotter_taylor_tail xs t 3
  rw [show ((3:ℕ).factorial : ℝ) = 6 by norm_num [Nat.factorial]] at h
  have := general_trotter_mass_nonneg xs
  apply h.trans
  gcongr

private theorem averaged (xs ys : List M) (H : M) (t b : ℝ)
    (lx : suzukiMass xs ≤ b) (ly : suzukiMass ys ≤ b) (lh : ‖H‖ ≤ b)
    (eq : (1/2:ℝ) • (trunc xs t + trunc ys t) = trunc [H] t) :
    ‖(1/2:ℝ) • (suzukiExponentialWord xs t + suzukiExponentialWord ys t) -
      NormedSpace.exp (t • H)‖ ≤ Real.exp (|t| * b) * (|t| * b)^3 / 3 := by
  have hu := approx [H] t b (by simpa [suzukiMass] using lh)
  simp only [suzukiExponentialWord, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] at hu
  apply (norm_sub_le_norm_sub_add_norm_sub _ (trunc [H] t) _).trans
  rw [norm_sub_rev (trunc [H] t)]
  have iden : (1/2:ℝ) • (suzukiExponentialWord xs t + suzukiExponentialWord ys t) -
      trunc [H] t = (1/2:ℝ) • ((suzukiExponentialWord xs t - trunc xs t) +
        (suzukiExponentialWord ys t - trunc ys t)) := by
    rw [← eq]
    module
  rw [iden, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have h := (norm_add_le _ _).trans (add_le_add (approx xs t b lx) (approx ys t b ly))
  linarith

private theorem trunc_eq (xs ys : List M) (H : M) (t : ℝ)
    (eq : avg ⟨suzukiSeries xs 1, suzukiSeries xs 2⟩
      ⟨suzukiSeries ys 1, suzukiSeries ys 2⟩ = init H) :
    (1/2:ℝ) • (trunc xs t + trunc ys t) = trunc [H] t := by
  simp only [avg, init, Jet.mk.injEq] at eq
  have e1 : suzukiSeries [H] 1 = H := by simp
  have e2 : suzukiSeries [H] 2 = (1/2:ℝ) • (H*H) := by
    norm_num [suzukiSeries_singleton, Nat.factorial, pow_two, one_div]
  unfold trunc
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, suzukiSeries_zero, e1, e2]
  rw [← eq.2, ← eq.1]
  module

/-- Theorem 2.1, one binary step, with the sum of the two individual operator norms. -/
theorem binary_error (A B : M) (t : ℝ) :
    let x := |t| * (‖A‖+‖B‖)
    ‖(1/2:ℝ) • (suzukiExponentialWord [A,B] t + suzukiExponentialWord [B,A] t) -
      NormedSpace.exp (t • (A+B))‖ ≤ Real.exp x * x^3 / 3 := by
  apply averaged [A,B] [B,A] (A+B) t (‖A‖ + ‖B‖) (by simp [suzukiMass]) (by simp [suzukiMass, add_comm]) (norm_add_le A B)
  apply trunc_eq
  simp only [init, avg, Jet.mk.injEq]
  simp only [suzukiSeries_cons_one, suzukiSeries_cons_two, suzukiSeries_nil_succ,
    pow_two, zero_add, mul_zero, add_zero, mul_add, add_mul]
  constructor <;> module

/-- Theorem 3.1, one triple step with B fixed as the middle argument. -/
theorem triple_error (A B C : M) (t : ℝ) :
    let x := |t| * (‖A‖+‖B‖+‖C‖)
    ‖(1/2:ℝ) • (suzukiExponentialWord [A,B,C] t + suzukiExponentialWord [C,B,A] t) -
      NormedSpace.exp (t • (A+B+C))‖ ≤ Real.exp x * x^3 / 3 := by
  have h := (norm_add_le (A+B) C).trans (add_le_add_left (norm_add_le A B) _)
  apply averaged [A,B,C] [C,B,A] (A+B+C) t (‖A‖ + ‖B‖ + ‖C‖) (by simp [suzukiMass, add_assoc])
    (by simp [suzukiMass]; linarith) h
  apply trunc_eq
  simp only [avg, init, Jet.mk.injEq, suzukiSeries_cons_one, suzukiSeries_cons_two,
    suzukiSeries_nil_succ, pow_two, zero_add, mul_zero, add_zero, mul_add, add_mul]
  constructor <;> module

end QatlibQuantumSimulation.BanachSuzuki23
