module

import QatlibQuantumSimulation.Papers.ProdForm25.SegmentBounds
import QatlibQuantumSimulation.Papers.ProdForm25.FiveBlock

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

#print axioms commuting_exact
#print axioms qubit_limit
#print axioms six_factors
#print axioms fourth_order_length
#print axioms middle_step
#print axioms order_and_cost
end QatlibQuantumSimulation.Verification.ProdForm25
