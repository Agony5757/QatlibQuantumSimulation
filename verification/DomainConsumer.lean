module

import QatlibQuantumSimulation.Concepts.ProductError.TwoStage

open Qatlib.Foundations.OperatorErrors.UnitaryProducts
open QatlibQuantumSimulation.Concepts.ProductError

example (A B C : Fin 2 → ℂ →L[ℂ] ℂ)
    (hA : ∀ i, A i ∈ unitary (ℂ →L[ℂ] ℂ)) (hB : ∀ i, B i ∈ unitary (ℂ →L[ℂ] ℂ))
    (hC : ∀ i, C i ∈ unitary (ℂ →L[ℂ] ℂ)) {ε δ : ℝ}
    (hε : ∀ i, ‖A i - B i‖ ≤ ε) (hδ : ∀ i, ‖B i - C i‖ ≤ δ) :
    ‖chronologicalProduct A - chronologicalProduct C‖ ≤ (2 : ℝ) * (ε + δ) :=
  two_stage_product_error A B C hA hB hC hε hδ
