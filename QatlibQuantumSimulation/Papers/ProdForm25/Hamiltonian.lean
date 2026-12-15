module

public import QatlibQuantumSimulation.Papers.ProdForm25.SimulationCost
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit

/-!
# Product formula for Hermitian inputs in Theorem 10 of arXiv:2507.10501v2

Both the error and the count below refer to exactly the same repeated
word. The hypothesis b can be instantiated by the maximum operator norm.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki

namespace QatlibQuantumSimulation.ProdForm25

/-- Hermitian generators, signed time, uniform spectral norm budget and positive precision.
After clearing the positive p-th root the source count becomes an integer-power inequality. -/
theorem hamiltonian_budget {D : ℕ} (hs : List (Operator D)) (k : ℕ) (t : ℝ)
    (herm : ∀ H ∈ hs, H.IsHermitian) {b ε : ℝ} (hb : 0 ≤ b)
    (bound : ∀ H ∈ hs, ‖H‖ ≤ b) (he : 0 < ε) (he' : ε ≤ 1)
    (scale : 1 ≤ 2 * 5^k * (hs.length * b * |t|)) :
    let p := 2*(k+1)
    ∃ m : ℕ, 0 < m ∧
      let w := recursiveSuzukiWord (hs.map fun H => (-Complex.I) • H) k t m
      w.prod ∈ Matrix.unitaryGroup (Fin D) ℂ ∧
      ‖w.prod - HamiltonianEvolution hs.sum t‖ ≤ ε ∧
      (w.length : ℝ)^p * ε ≤ ((hs.length : ℝ) * 5^p)^p * (hs.length * b * |t|)^(p+1) := by
  let xs := hs.map fun H => (-Complex.I) • H
  have hanti : ∀ X ∈ xs, Xᴴ = -X := by
    intro X hx
    obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hx
    rw [Matrix.conjTranspose_smul, (herm H hH).eq, ← neg_smul]
    simp only [RCLike.star_def, map_neg, Complex.conj_I]
  have hbound : ∀ X ∈ xs, ‖X‖ ≤ b := by
    intro X hx
    obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hx
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact bound H hH
  have hsum : t • xs.sum = (-Complex.I * (t : ℂ)) • hs.sum := by
    rw [mul_comm, mul_smul, Complex.coe_smul]
    unfold xs
    rw [← List.smul_sum]
  have h := simulation_budget xs k t hanti hb hbound he he' (by simpa [xs] using scale)
  simp only [hsum, xs, List.length_map] at h
  exact h

end QatlibQuantumSimulation.ProdForm25
