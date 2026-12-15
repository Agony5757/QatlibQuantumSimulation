module

public import Qatlib.Foundations.Operator.Norms.OperatorErrors.UnitaryProducts.OperatorProductBounds

/-!
# ProductError

A small consumer-facing lemma for product formulas, Hamiltonian simulation, and open-system approximation.
-/

@[expose] public section

namespace QatlibQuantumSimulation.Concepts.ProductError

open Qatlib.Foundations.OperatorErrors.UnitaryProducts

/-- Two successive uniform approximations of a unitary word add their tolerances. -/
theorem two_stage_product_error {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (A B C : Fin n → H →L[ℂ] H)
    (hA : ∀ i, A i ∈ unitary (H →L[ℂ] H)) (hB : ∀ i, B i ∈ unitary (H →L[ℂ] H))
    (hC : ∀ i, C i ∈ unitary (H →L[ℂ] H)) {ε δ : ℝ}
    (hε : ∀ i, ‖A i - B i‖ ≤ ε) (hδ : ∀ i, ‖B i - C i‖ ≤ δ) :
    ‖chronologicalProduct A - chronologicalProduct C‖ ≤ (n : ℝ) * (ε + δ) := by
  calc
    _ = ‖(chronologicalProduct A - chronologicalProduct B) +
          (chronologicalProduct B - chronologicalProduct C)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖chronologicalProduct A - chronologicalProduct B‖ +
          ‖chronologicalProduct B - chronologicalProduct C‖ := norm_add_le _ _
    _ ≤ (n : ℝ) * ε + (n : ℝ) * δ := add_le_add
          (norm_unitary_chronologicalProduct_sub_le_of_le A B hA hB hε)
          (norm_unitary_chronologicalProduct_sub_le_of_le B C hB hC hδ)
    _ = _ := (mul_add _ _ _).symm

end QatlibQuantumSimulation.Concepts.ProductError
