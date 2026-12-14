module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The eighteen propagation identities, the missing phase constraint and three continuations

The polynomial identities hold in arbitrary fields, including characteristics
in which some of the coefficients vanish. The proof makes no division.
-/
namespace ResidueAtlas
@[expose] public section
variable {F E : Type} [Field F] [Field E]

/-- A position in the quadratic algebraic window. -/
def shift (w : F) (j : ℕ) := w + j

/-- Root condition for the selected quadratic. -/
def Quadratic (w : F) := w^2 + 31*w + 216 = 0

/-- A character word with a specified constant prefix. -/
def Flat (χ : F →*₀ E) (w : F) (m : ℕ) (c : E) :=
  ∀ j : ℕ, j < m → χ (shift w j) = c

variable {w : F} {χ : F →*₀ E}

theorem even_character (hm : χ (-1) = 1) (x : F) : χ (-x) = χ x := by
  rw [← neg_one_mul,map_mul,hm,one_mul]

theorem identities (hw : Quadratic w) (hm : χ (-1) = 1) :
    χ (shift w 10) * χ (shift w 22) = χ (shift w 4) ∧
    χ (shift w 7) * χ (shift w 8) = χ 2 ^ 4 * χ (shift w 10) ∧
    χ (shift w 9) * χ (shift w 24) = χ 2 * χ (shift w 0) ∧
    χ (shift w 8) * χ (shift w 21) = χ 2 * χ (shift w 24) ∧
    χ (shift w 10) * χ (shift w 23) = χ 2 * χ (shift w 7) ∧
    χ (shift w 7) * χ (shift w 21) = χ 3 * χ (shift w 23) ∧
    χ (shift w 9) * χ (shift w 25) = χ 3 * χ (shift w 3) ∧
    χ (shift w 3) * χ (shift w 6) = χ 2 * χ 11 * χ (shift w 9) ∧
    χ (shift w 12) ^ 2 * χ (shift w 21) = χ 2 * χ (shift w 0) ∧
    χ (shift w 12) * χ (shift w 18) = χ (shift w 0) ∧
    χ (shift w 12) * χ (shift w 20) = χ (shift w 24) ∧
    χ (shift w 10) * χ (shift w 20) = χ (shift w 16) ∧
    χ (shift w 11) * χ (shift w 18) = χ 2 * χ (shift w 9) ∧
    χ (shift w 11) * χ (shift w 19) = χ (shift w 7) ∧
    χ (shift w 11) * χ (shift w 21) = χ (shift w 15) ∧
    χ (shift w 10) * χ (shift w 19) = χ 2 * χ (shift w 13) ∧
    χ (shift w 12) * χ (shift w 17) = χ 2 * χ (shift w 6) ∧
    χ (shift w 14) * χ (shift w 15) = χ 2 * χ (shift w 3) ∧
    χ (shift w 9) * χ (shift w 22) = χ 2 * χ 3 ^ 2 ∧
    χ (shift w 27) * χ (shift w 4) = χ 2 ^ 2 * χ 3 ^ 3 ∧
    χ (shift w 28) * χ (shift w 3) = χ 2 ^ 2 * χ 3 * χ 11 ∧
    χ (shift w 31) * χ (shift w 0) = χ 2 ^ 3 * χ 3 ^ 3 := by
  unfold Quadratic at hw
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h : shift w 10 * shift w 22 = shift w 4 := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul] using congrArg χ h
  · have h : shift w 7 * shift w 8 = -(2 ^ 4 * shift w 10) := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul,map_pow,even_character hm] using congrArg χ h
  · have h : shift w 9 * shift w 24 = 2 * shift w 0 := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul] using congrArg χ h
  · have h : shift w 8 * shift w 21 = -(2 * shift w 24) := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul,even_character hm] using congrArg χ h
  · have h : shift w 10 * shift w 23 = 2 * shift w 7 := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul] using congrArg χ h
  · have h : shift w 7 * shift w 21 = -(3 * shift w 23) := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul,even_character hm] using congrArg χ h
  · have h : shift w 9 * shift w 25 = 3 * shift w 3 := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul] using congrArg χ h
  · have h : shift w 3 * shift w 6 = -(2 * 11 * shift w 9) := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul,even_character hm] using congrArg χ h
  · have h : shift w 12 ^ 2 * shift w 21 = -(2 * shift w 0) := by
      unfold shift
      push_cast
      linear_combination (w+14) * hw
    simpa only [map_mul,map_pow,even_character hm] using congrArg χ h
  · have h : shift w 12 * shift w 18 = -(shift w 0) := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul,even_character hm] using congrArg χ h
  · have h : shift w 12 * shift w 20 = shift w 24 := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul] using congrArg χ h
  · have h : shift w 10 * shift w 20 = -(shift w 16) := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul,even_character hm] using congrArg χ h
  · have h : shift w 11 * shift w 18 = -(2 * shift w 9) := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul,even_character hm] using congrArg χ h
  · have h : shift w 11 * shift w 19 = -(shift w 7) := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul,even_character hm] using congrArg χ h
  · have h : shift w 11 * shift w 21 = shift w 15 := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul] using congrArg χ h
  · have h : shift w 10 * shift w 19 = -(2 * shift w 13) := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul,even_character hm] using congrArg χ h
  · have h : shift w 12 * shift w 17 = -(2 * shift w 6) := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul,even_character hm] using congrArg χ h
  · have h : shift w 14 * shift w 15 = -(2 * shift w 3) := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul,even_character hm] using congrArg χ h
  · have h : shift w 9 * shift w 22 = -(2 * 3 ^ 2) := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul,map_pow,even_character hm] using congrArg χ h
  · have h : shift w 27 * shift w 4 = -(2 ^ 2 * 3 ^ 3) := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul,map_pow,even_character hm] using congrArg χ h
  · have h : shift w 28 * shift w 3 = -(2 ^ 2 * 3 * 11) := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul,map_pow,even_character hm] using congrArg χ h
  · have h : shift w 31 * shift w 0 = -(2 ^ 3 * 3 ^ 3) := by
      unfold shift
      push_cast
      linear_combination hw
    simpa only [map_mul,map_pow,even_character hm] using congrArg χ h

end
end ResidueAtlas
