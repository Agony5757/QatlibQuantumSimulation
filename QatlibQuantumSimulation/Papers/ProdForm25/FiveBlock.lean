module

public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.RecursiveSuzuki.Basic

/-!
# The five-block scheme in Chapter 3, Section 4

Lopez-Cerezo, arXiv:2507.10501v2, pp. 38–40. The product convention at
Theorem 10 counts each half-step separately. The results below concern
formal coefficients and unmerged factors, without a precision-to-depth claim.
-/

@[expose] public section

open Matrix
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki

namespace QatlibQuantumSimulation.ProdForm25

/-- For the five-block lift from order 2k to 2(k+1), the unique central time
coefficient is negative but has absolute value strictly below one. -/
theorem middle_step (k : ℕ) (hk : 0 < k) :
    ∃ s : ℝ, s = recursiveSuzukiScale (k-1) ∧ 0 < s ∧ s < 1 ∧
      -1 < 1 - 4*s ∧ 1 - 4*s < 0 ∧
      4 * s^(2*k+1) + (1 - 4*s)^(2*k+1) = 0 := by
  have h := recursiveSuzukiScale_bounds (k-1)
  refine ⟨_, rfl, by linarith [h.1], by linarith [h.2], by linarith [h.2], by linarith [h.1], ?_⟩
  rw [show 2*k+1 = 2*(k-1)+3 by omega]
  exact recursiveSuzukiScale_order_condition (k-1)

/-- Index the symmetric word by half its order and count the exponentials
in repetitions of that exact, unfused word. -/
theorem order_and_cost {I : Type} [Fintype I] [DecidableEq I]
    (hs : List (Matrix I I ℂ)) (k r : ℕ) (hk : 0 < k) :
    let word := recursiveSuzukiGenerators hs (k-1)
    word.reverse = word ∧
    (List.replicate r word).flatten.length = r * (2 * hs.length * 5^(k-1)) ∧
    ∀ n : ℕ, n ≤ 2*k →
      suzukiSeries word n = ((n.factorial : ℝ)⁻¹) • hs.sum^n := by
  refine ⟨recursiveSuzukiGenerators_reverse _ _, ?_, ?_⟩
  · simp [List.length_flatten, List.map_replicate, (recursive_suzuki_length_and_mass I hs (k-1)).1,
      Nat.mul_comm]
  · intro n hn
    exact recursive_suzuki_all_even_order_coefficients I hs (k-1) n (by omega)

end QatlibQuantumSimulation.ProdForm25
