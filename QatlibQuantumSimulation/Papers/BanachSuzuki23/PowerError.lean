module

public import QatlibQuantumSimulation.Papers.BanachSuzuki23.LocalError
public import Qatlib.Concepts.Dynamics.Products.TrotterFormula.GeneralOrder.TrotterCommutatorSegments
public import Qatlib.Concepts.Linear.Sketches.SpectralSketch.SpectrumPerturb.PolynomialPerturbation

/-!
# Finite repetition of a binary or triple Jordan step

Wang, arXiv:2306.13791v4, Theorems 2.1 and 3.1. The spectral norm
power inequality from polynomial perturbation applies without unitarity.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator
open Qatlib.Concepts.TrotterFormula.GeneralOrder
open Qatlib.Concepts.TrotterFormula.SuzukiFourth
open Qatlib.Concepts.SpectralSketch.SpectrumPerturb

namespace QatlibQuantumSimulation.BanachSuzuki23

variable {I : Type} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

/-- A pair of opposite words with the same mass bound gives the original
1/(3n²) constant if the local cubic error estimate is available. -/
theorem power_bound (xs ys : List M) (H : M) (b : ℝ) (n : ℕ) (hn : 0 < n)
    (hx : suzukiMass xs ≤ b) (hy : suzukiMass ys ≤ b) (hh : ‖H‖ ≤ b)
    (localErr : ∀ t : ℝ, ‖(1/2:ℝ) • (suzukiExponentialWord xs t + suzukiExponentialWord ys t) -
      NormedSpace.exp (t • H)‖ ≤ Real.exp (|t| * b) * (|t| * b)^3 / 3) :
    ‖((1/2:ℝ) • (suzukiExponentialWord xs (1/n) + suzukiExponentialWord ys (1/n)))^n -
      NormedSpace.exp H‖ ≤ b^3 * Real.exp b / (3 * (n : ℝ)^2) := by
  let t := 1/(n:ℝ)
  let E := Real.exp (|t| * b)
  let J := (1/2:ℝ) • (suzukiExponentialWord xs t + suzukiExponentialWord ys t)
  have hn' : 0 < (n:ℝ) := by positivity
  have word (w : List M) (h : suzukiMass w ≤ b) : ‖suzukiExponentialWord w t‖ ≤ E :=
    (pf_word_norm_le w t).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (abs_nonneg t)))
  have hj : ‖J‖ ≤ E := by
    unfold J
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith [(norm_add_le _ _).trans (add_le_add (word xs hx) (word ys hy))]
  have hH : ‖NormedSpace.exp (t • H)‖ ≤ E :=
    (pf_matrix_exp_norm_le H t).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh (abs_nonneg t)))
  have he : 0 ≤ E := (Real.exp_pos _).le
  have pow := matrix_norm_pow_sub_pow_le J _ he hj hH n
  have ideal : NormedSpace.exp (t • H) ^ n = NormedSpace.exp H := by
    simpa only [one_smul] using pf_segment_ideal_pow H 1 n hn
  rw [ideal] at pow
  have expN : E * E^(n-1) = Real.exp b := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
    unfold E t
    rw [← Real.exp_nat_mul, abs_of_pos (by positivity : (0:ℝ) < 1/n)]
    congr 1
    field_simp
  apply pow.trans
  calc
    _ ≤ (E * (|t| * b)^3 / 3) * (n:ℝ) * E^(n-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (localErr t) hn'.le) (pow_nonneg he _)
    _ = b^3 * (E * E^(n-1)) / (3 * (n:ℝ)^2) := by
      unfold t
      rw [abs_of_pos (by positivity : (0:ℝ) < 1/n)]
      field_simp
    _ = _ := by rw [expN]

/-- Theorem 2.1 for every positive repetition count and two arbitrary finite complex matrices. -/
theorem binary_power (A B : M) {n : ℕ} (hn : 0 < n) :
    let b := ‖A‖ + ‖B‖
    ‖((1/2:ℝ) • (suzukiExponentialWord [A,B] (1/n) + suzukiExponentialWord [B,A] (1/n)))^n -
      NormedSpace.exp (A+B)‖ ≤ b^3 * Real.exp b / (3 * (n:ℝ)^2) :=
  power_bound [A,B] [B,A] (A+B) (‖A‖+‖B‖) n hn (by simp [suzukiMass])
    (by simp [suzukiMass, add_comm]) (norm_add_le A B) (binary_error A B)

/-- Theorem 3.1 for one triple, with B in the centre and all n positive. -/
theorem triple_power (A B C : M) {n : ℕ} (hn : 0 < n) :
    let b := ‖A‖ + ‖B‖ + ‖C‖
    ‖((1/2:ℝ) • (suzukiExponentialWord [A,B,C] (1/n) + suzukiExponentialWord [C,B,A] (1/n)))^n -
      NormedSpace.exp (A+B+C)‖ ≤ b^3 * Real.exp b / (3 * (n:ℝ)^2) :=
  power_bound [A,B,C] [C,B,A] (A+B+C) (‖A‖+‖B‖+‖C‖) n hn (by simp [suzukiMass, add_assoc])
    (by simp [suzukiMass]; linarith)
    ((norm_add_le (A+B) C).trans (add_le_add_left (norm_add_le A B) _)) (triple_error A B C)

end QatlibQuantumSimulation.BanachSuzuki23
