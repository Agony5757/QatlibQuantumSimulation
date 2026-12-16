module

public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.LieStrang.CommutatorProductFormula
public import Mathlib.Data.Fin.Rev

/-!
# The printed order of the finite Lie product

Lopez-Cerezo, arXiv:2507.10501v2, Chapter 3, Section 2, Corollary 4.
The paper orders matrices from left to right. The interpreter instead prepends
each step, so the program must consume the Hamiltonians in reverse order.
-/

@[expose] public section

open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.LieStrang

namespace QatlibQuantumSimulation.ProdForm25

variable {D L : ℕ}

private theorem interpretation (xs : List (Operator D × ℕ)) :
    pfInterpret xs = (xs.reverse.map Prod.fst).prod := by
  induction xs with
  | nil => simp [pfInterpret]
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs from rfl, pfInterpret_append, ih]
    simp [pfInterpret]

/-- Use the time-ordered word to implement the written product. The cost counts
each exponential separately, even when adjacent factors can be fused. -/
theorem ordered_family (H : Fin L → Operator D) (hH : ∀ i, (H i).IsHermitian)
    (t : ℝ) (m : ℕ) :
    pfFamily (H ∘ Fin.rev) t m =
      (List.ofFn (fun i => HamiltonianEvolution (H i) (t/m))).prod ^ m ∧
    (pfFamilyWord (H ∘ Fin.rev) t m).length = L * m := by
  refine ⟨?_, (product_formula_actual_word_and_tariffs D L m (H ∘ Fin.rev) t
    (fun _ => 1) (fun i => hH i.rev)).2.1⟩
  rw [pfFamily, pfFamilyWord, pfInterpret_repeat, interpretation]
  congr 2
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_ofFn, Function.comp_apply]
    congr 2
    apply Fin.ext
    simp only [Fin.val_rev, List.length_ofFn]
    simp only [List.length_ofFn] at hj
    omega

/-- Corollary 4 in operator norm, including the empty list and arbitrary real time. -/
theorem family_limit (H : Fin L → Operator D) (hH : ∀ i, (H i).IsHermitian) (t : ℝ) :
    Tendsto (fun m : ℕ => (List.ofFn (fun i => HamiltonianEvolution (H i) (t/m))).prod ^ m)
      atTop (𝓝 (HamiltonianEvolution (∑ i, H i) t)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Tendsto (fun m : ℕ => (t^2 / 2 * pfCommutatorSum (H ∘ Fin.rev)) / (m : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · refine (eventually_gt_atTop 0).mono fun m hm => ?_
    have step := product_formula_finite_family_segmented D L m (H ∘ Fin.rev) t hm (fun i => hH i.rev)
    have total : ∑ i, (H ∘ Fin.rev) i = ∑ i, H i := Equiv.sum_comp Fin.revPerm H
    rw [(ordered_family H hH t m).1, total] at step
    exact step.trans_eq (by ring)

end QatlibQuantumSimulation.ProdForm25
