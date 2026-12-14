module

public import ResidueAtlas.Parity
public import Mathlib.FieldTheory.Finite.Basic

/-! # Exact conditional cardinality in the parity normal form -/
namespace ResidueAtlas
open Module
public section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {e b : ℕ}

/-- Fixing the other blocks gives a vector of partial sums u.
The free coordinates parametrize every compatible last functional exactly once. -/
noncomputable def lastChoices (B : Basis (Fin e ⊕ Fin b) F V) (u : Fin e → F) :
    {z : V →ₗ[F] F // ∀ j : Fin e, z (B (.inl j)) + u j = 0} ≃ (Fin b → F) where
  toFun z j := z.val (B (.inr j))
  invFun v := ⟨B.constr F (Sum.elim (fun j => -u j) v),fun j => by simp⟩
  left_inv z := by
    apply Subtype.ext
    apply B.ext
    rintro (j|j)
    · simpa only [Basis.constr_basis,Sum.elim_inl] using
        (eq_neg_of_add_eq_zero_left (z.property j)).symm
    simp
  right_inv v := by
    funext j
    simp

theorem last_card [Finite F] (B : Basis (Fin e ⊕ Fin b) F V) (u : Fin e → F) :
    Nat.card {z : V →ₗ[F] F // ∀ j : Fin e, z (B (.inl j)) + u j = 0} =
    Nat.card F ^ b := by
  rw [Nat.card_congr (lastChoices B u),Nat.card_fun,Nat.card_fin]

/-- Every choice of the preceding binary blocks leaves exactly b free bits. -/
theorem free_bits {X : Type} [AddCommGroup X] [Module (ZMod 2) X]
    (B : Basis (Fin e ⊕ Fin b) (ZMod 2) X) (u : Fin e → ZMod 2) :
    Nat.card {z : X →ₗ[ZMod 2] ZMod 2 // ∀ j : Fin e, z (B (.inl j)) + u j = 0} =
    2 ^ b := by
  simpa only [Nat.card_zmod] using last_card B u

end
end ResidueAtlas
