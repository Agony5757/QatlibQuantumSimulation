module

import QatlibQuantumSimulation.Papers.BanachSuzuki23.Limits

/-! Consumer checks on genuinely different parenthesizations and on finite matrix limits. -/

open Filter Matrix
open scoped Matrix.Norms.L2Operator Topology
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open QatlibQuantumSimulation.BanachSuzuki23

namespace QatlibQuantumSimulation.Verification.BanachSuzuki23

/-- Four factors, evaluated from left to right without reassociating Jordan products. -/
theorem four_terms {R : Type} [Ring R] [Algebra ℝ R] (A B C D : R) :
    join (join (join (init A) (init B)) (init C)) (init D) = init (A+(B+(C+D))) := by
  simpa using left_coefficients A [B,C,D]

/-- Two surrounding pairs with the first input remaining in the innermost position. -/
theorem five_terms {R : Type} [Ring R] [Algebra ℝ R] (A B C D E : R) :
    triple (init D) (triple (init B) (init A) (init C)) (init E) = init (A+((B+C)+(D+E))) := by
  simpa using odd_coefficients A [(B,C),(D,E)]

local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-- Equal limits for a binary expression and a triple with a zero outside generator. -/
theorem same_limit (A B : M) :
    Tendsto (fun n : ℕ =>
      ((1/2:ℝ) • (suzukiExponentialWord [A,B] (1/n) + suzukiExponentialWord [B,A] (1/n)))^n)
      atTop (𝓝 (NormedSpace.exp (A+B))) ∧
    Tendsto (fun n : ℕ =>
      ((1/2:ℝ) • (suzukiExponentialWord [A,B,0] (1/n) + suzukiExponentialWord [0,B,A] (1/n)))^n)
      atTop (𝓝 (NormedSpace.exp (A+B))) := by
  exact ⟨binary_limit A B, by simpa only [add_zero] using triple_limit A B 0⟩

/-- Four repetitions give the constant 1/48 for a fixed triple. -/
theorem four_steps (A B C : M) :
    let b := ‖A‖+‖B‖+‖C‖
    ‖((1/2:ℝ) • (suzukiExponentialWord [A,B,C] (1/4) + suzukiExponentialWord [C,B,A] (1/4)))^4 -
      NormedSpace.exp (A+B+C)‖ ≤ b^3 * Real.exp b / 48 := by
  have h := triple_power A B C (n := 4) (by decide)
  norm_num at h ⊢
  exact h

#print axioms four_terms
#print axioms five_terms
#print axioms same_limit
#print axioms four_steps
#print axioms binary_power
#print axioms triple_power
end QatlibQuantumSimulation.Verification.BanachSuzuki23
