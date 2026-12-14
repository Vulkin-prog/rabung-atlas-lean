module

public import ResidueAtlas.Triples
public import ResidueAtlas.RootCode

/-! # The finite code in a marked arithmetic law -/

namespace ResidueAtlas
open Filter Finset
open scoped Topology
public section

variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]

/-- Proposition 9.1 after identifying the marked sign quotient with the cubic code.
The subgroup action, restriction map and class limit are arithmetic inputs. -/
theorem cubic_law {s : ℕ → G} (hl : ClassLimit s) {A B : I → Finset G}
    (hA : Covariant A) (hB : Covariant B) (hne : 0 < ∑ i, (A i).card)
    {H : Type} [Group H] (e : H ≃ CubicCode)
    (S : I → Subgroup G) (f : ∀ i, (S i) →* H)
    (hf : ∀ i, Function.Surjective (f i)) (z : CubicCode)
    (ha : ∀ i, (A i).card = Nat.card (S i))
    (hb : ∀ i, (B i).card = Nat.card {g : S i // f i g = e.symm z}) :
    Tendsto (empirical s (marked B) / empirical s (marked A)) atTop (𝓝 (1 / 2^41)) :=
  code_law hl hA hB hne ((Nat.card_congr e).trans code_size) S f hf (e.symm z) ha hb

/-- Ratio of the probabilities of constancy under the two uniform laws. -/
theorem amplification :
    ((Nat.card {x : CubicCode // ∀ j, x.val j = x.val 0} : ℚ) / Nat.card CubicCode) /
      (2 / 2^53) = 4096 := by
  rw [two_constants, code_size]
  norm_num

end
end ResidueAtlas
