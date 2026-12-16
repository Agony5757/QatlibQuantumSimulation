module

public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.LieStrang.ProductFormulaConsumers

/-!
# The two Hamiltonians in the stated order

Lopez-Cerezo, arXiv:2507.10501v2, Chapter 3, Section 2, Theorem 6
and the symmetric three-factor construction in Section 3. The product
printed there has A on the left. The library enumerates steps in time
order, so the first-order call takes B first.
-/

@[expose] public section

open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang

namespace QatlibQuantumSimulation.ProdForm25

variable {D : ℕ} {A B : Operator D}

/-- One Lie segment with the printed factor order, acting on column vectors. -/
noncomputable def lieSegment (A B : Operator D) (s : ℝ) :=
  HamiltonianEvolution A s * HamiltonianEvolution B s

/-- An explicit finite-repetition version of the error before taking the limit in Theorem 6. -/
theorem lie_error (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) {m : ℕ} (hm : 0 < m) :
    ‖lieSegment A B (t/m) ^ m - HamiltonianEvolution (A+B) t‖ ≤
      (t^2 / 2 * ‖pfComm A B‖) / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hu : lieSegment A B (t/m) ∈ Matrix.unitaryGroup (Fin D) ℂ :=
    (Matrix.unitaryGroup _ _).mul_mem (hamiltonianEvolution_unitary hA _)
      (hamiltonianEvolution_unitary hB _)
  have hs : ‖lieSegment A B (t/m) - HamiltonianEvolution (A+B) (t/m)‖ ≤
      (t/m)^2 / 2 * ‖pfComm A B‖ := by
    rw [add_comm A B]
    exact product_formula_lie_two_term D B A _ hB hA
  have hx : HamiltonianEvolution (A+B) (t/m) ^ m = HamiltonianEvolution (A+B) t := by
    rw [pf_evolution_pow]
    congr 1
    field_simp
  rw [← hx]
  exact (pf_unitary_power_error _ _ hu (hamiltonianEvolution_unitary (hA.add hB) _) m).trans
    ((mul_le_mul_of_nonneg_left hs hm'.le).trans_eq (by field_simp))

/-- The Lie product converges in operator norm in every finite dimension. -/
theorem lie_limit (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ) :
    Tendsto (fun m : ℕ => lieSegment A B (t/m) ^ m) atTop
      (𝓝 (HamiltonianEvolution (A+B) t)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Tendsto (fun m : ℕ => (t^2 / 2 * ‖pfComm A B‖) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · exact (eventually_gt_atTop 0).mono fun _ hm => lie_error hA hB t hm

/-- Each symmetric segment has three unfused exponentials. The estimate applies to the
same list and to negative as well as positive total times. -/
theorem symmetric_error (hA : A.IsHermitian) (hB : B.IsHermitian) (t : ℝ)
    {m : ℕ} (hm : 0 < m) :
    ‖(pfStrang A B (t/m))^m - HamiltonianEvolution (A+B) t‖ ≤
        |t|^3/(m : ℝ)^2 *
          (‖pfComm B (pfComm B A)‖/12 + ‖pfComm A (pfComm A B)‖/24) ∧
    (List.replicate m [HamiltonianEvolution A (t/(2*m)), HamiltonianEvolution B (t/m),
      HamiltonianEvolution A (t/(2*m))]).flatten.length = 3*m := by
  exact product_formula_strang_paid_precision D m A B t _ hA hB hm (by positivity) le_rfl

end QatlibQuantumSimulation.ProdForm25
