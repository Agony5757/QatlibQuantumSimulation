module

public import QatlibQuantumSimulation.Papers.BanachSuzuki23.PowerError

/-! Corollaries 2.2 and 3.3 of arXiv:2306.13791v4 for two and three matrices. -/

@[expose] public section

open Filter Matrix
open scoped Topology Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.SuzukiFourth

namespace QatlibQuantumSimulation.BanachSuzuki23

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

private theorem squeeze (V : ℕ → M) (U : M) (b : ℝ)
    (step : ∀ n : ℕ, 0 < n → ‖V n - U‖ ≤ b^3 * Real.exp b / (3 * (n:ℝ)^2)) :
    Tendsto V atTop (𝓝 U) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h : Tendsto (fun n : ℕ => (b^3 * Real.exp b / 3) / (n:ℝ)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide)).comp tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · exact (eventually_gt_atTop 0).mono fun n hn => by
      simpa only [div_mul_eq_div_div] using step n hn

/-- The binary Jordan product reaches the exponential even for noncommuting inputs. -/
theorem binary_limit (A B : M) :
    Tendsto (fun n : ℕ =>
      ((1/2:ℝ) • (suzukiExponentialWord [A,B] (1/n) + suzukiExponentialWord [B,A] (1/n)))^n)
      atTop (𝓝 (NormedSpace.exp (A+B))) :=
  squeeze _ _ (‖A‖+‖B‖) fun _ hn => binary_power A B hn

/-- The two orders of a single Jordan triple give the three-generator limit. -/
theorem triple_limit (A B C : M) :
    Tendsto (fun n : ℕ =>
      ((1/2:ℝ) • (suzukiExponentialWord [A,B,C] (1/n) + suzukiExponentialWord [C,B,A] (1/n)))^n)
      atTop (𝓝 (NormedSpace.exp (A+B+C))) :=
  squeeze _ _ (‖A‖+‖B‖+‖C‖) fun _ hn => triple_power A B C hn

end QatlibQuantumSimulation.BanachSuzuki23
