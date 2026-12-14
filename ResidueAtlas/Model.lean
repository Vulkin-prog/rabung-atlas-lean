module
-- Adapted from the Rabung certificates project (Apache-2.0). See NOTICE.

public import Mathlib.FieldTheory.Finite.Basic

/-!
# Rabung colourings

All ordinary intervals start at zero and the right endpoint is excluded.
A progression has positive common difference. The residue zero has no
assigned colour until the joker rule is chosen.
-/

namespace ResidueAtlas
@[expose] public section

variable {α : Type} {p : ℕ}

/-- An interval of N sites with no monochromatic progression of length k. -/
def Free (f : ℕ → α) (k N : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a + (k-1)*d < N → ∀ v, ¬∀ i : ℕ, i < k → f (a + i*d) = v

/-- The strict assertion W(r,k) > N, expressed by its finite colouring witness. -/
def Bound (r k N : ℕ) := ∃ f : ℕ → Fin r, Free f k N

/-- A cyclic colouring with no monochromatic progression of nonzero step. -/
def Cyclic (C : ZMod p → α) (k : ℕ) : Prop :=
  ∀ a d : ZMod p, d ≠ 0 → ∀ v, ¬∀ i : ℕ, i < k → C (a + i*d) = v

/-- Existence of a cyclic witness at this exact modulus. -/
def RingBound (r k p : ℕ) := ∃ C : ZMod p → Fin r, Cyclic C k

/-- Equality of colours on nonzero residues is preserved and reflected by dilation. -/
def Stable (C : ZMod p → α) : Prop :=
  ∀ x y d : ZMod p, x ≠ 0 → y ≠ 0 → d ≠ 0 →
    (C (x*d) = C (y*d) ↔ C x = C y)

/-- No ordinary run of k equal labels in the nonzero block. -/
def Ordinary (C : ZMod p → α) (k : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → a + (k-1) < p → ∀ v, ¬∀ i : ℕ, i < k → C ((a:ZMod p)+i) = v

/-- The operational boundary test. Index j specifies the missing position. -/
def Boundary (C : ZMod p → α) (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k → ∀ v, ¬∀ i : ℕ, i < k → i ≠ j → C ((i:ZMod p)-j) = v

/-- Both requirements for a valid Rabung certificate. -/
def Pass (C : ZMod p → α) (k : ℕ) := Ordinary C k ∧ Boundary C k

/-- No normalized window is constant on its nonzero positions. -/
def Window (C : ZMod p → α) (k : ℕ) : Prop :=
  ∀ t : ZMod p, ∀ v, ¬∀ i : ℕ, i < k → t+i ≠ 0 → C (t+i) = v

/-- Every cyclic progression already has two distinct colours away from zero. -/
def Punctured (C : ZMod p → α) (k : ℕ) : Prop :=
  ∀ x d : ZMod p, d ≠ 0 → ∀ v,
    ¬∀ i : ℕ, i < k → x+i*d ≠ 0 → C (x+i*d) = v

/-- Extension controlled by J on the successive multiples of p. -/
def extend (C : ZMod p → α) (J : ℕ → α) (x : ℕ) :=
  if (x : ZMod p) = 0 then J (x / p) else C x

/-- Every joker colour appears somewhere on a nonzero residue. -/
def Allowed (C : ZMod p → α) (J : ℕ → α) (k : ℕ) : Prop :=
  ∀ j, j < k → ∃ x : ZMod p, x ≠ 0 ∧ C x = J j

/-- The joker progression is not monochromatic. -/
def Varied (J : ℕ → α) (k : ℕ) := ∀ v, ¬∀ j, j < k → J j = v

/-- The first b nonzero labels all agree with the first. -/
def Prefix (C : ZMod p → α) (b : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ b → C i = C 1

/-- Number of positions to inspect in the initial interval. -/
def edgeSize [DecidableEq α] (C : ZMod p → α) (k : ℕ) :=
  if C (-1) = C 1 then k / 2 else k - 1

/-- Field label used to decide equality of power-residue colours. -/
def power (p r : ℕ) (x : ZMod p) := x ^ ((p-1)/r)

/-- The two inequalities tested at a candidate prime. -/
def Certificate (p r k : ℕ) :=
  p.Prime ∧ 2 ≤ r ∧ r ∣ p-1 ∧ 3 ≤ k ∧ k ≤ p ∧ Pass (power p r) k

end
end ResidueAtlas
