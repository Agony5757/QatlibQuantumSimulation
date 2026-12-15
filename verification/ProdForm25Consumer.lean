module

import QatlibQuantumSimulation.Papers.ProdForm25.SegmentBounds
import QatlibQuantumSimulation.Papers.ProdForm25.FiveBlock
import QatlibQuantumSimulation.Papers.ProdForm25.OrderedFamily
import QatlibQuantumSimulation.Papers.ProdForm25.Hamiltonian

/-! Observable consequences of the first-order, symmetric and five-block constructions. -/

open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.OperatorErrors.OperatorError
open Qatlib.Concepts.TrotterFormula.LieStrang
open Qatlib.Concepts.TrotterFormula.RecursiveSuzuki
open QatlibQuantumSimulation.ProdForm25

namespace QatlibQuantumSimulation.Verification.ProdForm25

/-- A vanishing commutator makes every positive repetition count exact. -/
theorem commuting_exact {D : ℕ} (A B : Operator D) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (same : A * B = B * A) (t : ℝ) {m : ℕ} (hm : 0 < m) :
    (HamiltonianEvolution A (t/m) * HamiltonianEvolution B (t/m)) ^ m =
      HamiltonianEvolution (A+B) t := by
  have h := lie_error hA hB t hm
  have hz : pfComm A B = 0 := sub_eq_zero.mpr same
  rw [hz, norm_zero, mul_zero, zero_div] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

/-- The source's dimension and matrix order are recovered by direct instantiation. -/
theorem qubit_limit {n : ℕ} (A B : Operator (2^n)) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) :
    Tendsto (fun m : ℕ => (HamiltonianEvolution A (t/m) * HamiltonianEvolution B (t/m)) ^ m)
      atTop (𝓝 (HamiltonianEvolution (A+B) t)) := lie_limit hA hB t

/-- Two Strang segments use six raw exponential factors, before fusing neighbours. -/
theorem six_factors {D : ℕ} (A B : Operator D) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (t : ℝ) :
    (List.replicate 2 [HamiltonianEvolution A (t/(2*(2:ℕ))), HamiltonianEvolution B (t/(2:ℕ)),
      HamiltonianEvolution A (t/(2*(2:ℕ)))]).flatten.length = 6 :=
  (symmetric_error hA hB t (m := 2) (by decide)).2

/-- One fourth-order step on two terms uses twenty unfused half-step factors. -/
theorem fourth_order_length (A B : Operator 2) :
    (recursiveSuzukiGenerators [A,B] 1).length = 20 := by
  have h := (order_and_cost [A,B] 2 1 (by decide)).2.1
  simpa using h

/-- The finite sum formula applies to any number of n-qubit terms. -/
theorem qubit_family {n L : ℕ} (H : Fin L → Operator (2^n))
    (h : ∀ i, (H i).IsHermitian) (t : ℝ) :
    Tendsto (fun r : ℕ => (List.ofFn (fun i => HamiltonianEvolution (H i) (t/r))).prod ^ r)
      atTop (𝓝 (HamiltonianEvolution (∑ i, H i) t)) := family_limit H h t

/-- A two-term, unit-time fourth-order simulation with accuracy 1/16.
The same product which meets the error budget uses at most 6,000 exponentials. -/
theorem concrete_budget {D : ℕ} (A B : Operator D)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (a : ‖A‖ ≤ 1) (b : ‖B‖ ≤ 1) :
    ∃ m : ℕ, 0 < m ∧
      let w := recursiveSuzukiWord [(-Complex.I) • A, (-Complex.I) • B] 1 1 m
      ‖w.prod - HamiltonianEvolution (A+B) 1‖ ≤ 1/16 ∧ w.length ≤ 6000 := by
  obtain ⟨m, hm, _, err, size⟩ := hamiltonian_budget [A,B] 1 1
    (by simp [hA, hB]) (b := 1) (ε := 1/16) (by norm_num) (by simp [a, b])
    (by norm_num) (by norm_num) (by norm_num)
  refine ⟨m, hm, by simpa using err, ?_⟩
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at size
  have bound : (↑(recursiveSuzukiWord [(-Complex.I) • A, (-Complex.I) • B] 1 1 m).length : ℝ)
      ≤ 6000 := by
    apply le_of_pow_le_pow_left₀ (show (4:ℕ) ≠ 0 by decide) (by norm_num)
    norm_num at size ⊢
    linarith
  exact_mod_cast bound

/-- Paying for an explicit segment count instead of the relaxed bound gives 1,700
unfused factors. Here the inputs are already signed, skew-Hermitian generators. -/
theorem fixed_eighty_five {D : ℕ} (X Y : Operator D) (hx : Xᴴ = -X) (hy : Yᴴ = -Y)
    (a : ‖X‖ ≤ 1) (b : ‖Y‖ ≤ 1) :
    let w := recursiveSuzukiWord [X,Y] 1 1 85
    ‖w.prod - NormedSpace.exp (X+Y)‖ ≤ 1/16 ∧ w.length = 1700 := by
  have anti : ∀ Z ∈ [X,Y], Zᴴ = -Z := by simp [hx, hy]
  have step := segment_bound [X,Y] 1 85 1 anti (b := 1) (by norm_num) (by simp [a,b])
    (by decide) (by norm_num)
  have len := (recursive_suzuki_actual_simulation_and_cost (Fin D) [X,Y] 1 85 1 anti
    (by decide)).2.1
  refine ⟨?_, len⟩
  simp only [List.sum_cons, List.sum_nil, add_zero, one_smul] at step
  exact step.trans (by norm_num)

#print axioms fixed_eighty_five
#print axioms qubit_family
#print axioms concrete_budget
#print axioms commuting_exact
#print axioms qubit_limit
#print axioms six_factors
#print axioms fourth_order_length
#print axioms middle_step
#print axioms order_and_cost
end QatlibQuantumSimulation.Verification.ProdForm25
