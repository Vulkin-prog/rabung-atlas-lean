module

public import ResidueAtlas.Frobenius
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Stabilizer coefficients and marked population frequencies
-/

namespace ResidueAtlas
open Filter Finset MulAction
open scoped Topology
public section

variable {G I : Type} [Group G]

/-- Every sign vector has the same number of lifts under a surjective
restriction map from a marked stabilizer. -/
theorem equal_lifts {H : Type} [Group H] (f : G →* H) (hf : Function.Surjective f) (z : H) :
    Nat.card H * Nat.card {g : G // f g = z} = Nat.card G := by
  obtain ⟨g,rfl⟩ := hf z
  have he : Nat.card {x : G // f x = f g} = Nat.card f.ker := Nat.card_congr (f.fiberEquivKer g)
  rw [he,← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv,
    ← Subgroup.index_eq_card,Subgroup.index_mul_card]

/-- P denotes the pointwise stabilizer, while x is an unordered subset.
The distinction is precisely the ratio of the two stabilizer sizes. -/
theorem orbit_coefficient [Finite G] {X : Type} [MulAction G X] (x : X) (P : Subgroup G) :
    (Nat.card (orbit G x) : ℝ) / P.index =
      (Nat.card P : ℝ) / Nat.card (stabilizer G x) := by
  have he : Nat.card (orbit G x) = (stabilizer G x).index :=
    (Nat.card_congr (orbitEquivQuotientStabilizer G x)).trans
      (Subgroup.index_eq_card _).symm
  have hp : (P.index:ℝ) ≠ 0 := by
    rw [Subgroup.index_eq_card]
    exact Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hs : (Nat.card (stabilizer G x):ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [he,div_eq_div_iff hp hs]
  exact_mod_cast (Subgroup.index_mul_card (stabilizer G x)).trans P.card_mul_index.symm

variable [Fintype G] [DecidableEq G] [Fintype I]

/-- A ratio over prime/root pairs, allowing different numbers of rational
roots at different primes. The denominator counts all such pairs. -/
theorem marked_law {s : ℕ → G} (hl : ClassLimit s) {A B : I → Finset G}
    (hA : Covariant A) (hB : Covariant B)
    (hne : 0 < ∑ i, (A i).card) {K : ℕ} (hk : 0 < K)
    (hb : ∀ i, K * (B i).card = (A i).card) :
    Tendsto (empirical s (marked B) / empirical s (marked A)) atTop (𝓝 (1 / (K:ℝ))) := by
  have h₁ := hl _ (marked_central hA)
  have h₂ := hl _ (marked_central hB)
  rw [marked_mass] at h₁ h₂
  have hn : (∑ i, ((A i).card:ℝ)) ≠ 0 := by exact_mod_cast hne.ne'
  have hG : (Fintype.card G:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hmul : (K:ℝ) * (∑ i, ((B i).card:ℝ)) = ∑ i, ((A i).card:ℝ) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by exact_mod_cast hb i
  have hK : (K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hlim := h₂.div h₁ (div_ne_zero hn hG)
  rw [div_div_div_cancel_right₀ hG,div_eq_iff hn |>.mpr
    (show (∑ i, ((B i).card:ℝ)) = 1/(K:ℝ) * ∑ i, ((A i).card:ℝ) by
      rw [← hmul,← mul_assoc,div_mul_cancel₀ _ hK,one_mul])] at hlim
  exact hlim

/-- Proposition 9.1 conditional on equidistribution, the field action
and the sign-group size. The marked stabilizers need not have equal size. -/
theorem code_law {s : ℕ → G} (hl : ClassLimit s) {A B : I → Finset G}
    (hA : Covariant A) (hB : Covariant B) (hne : 0 < ∑ i, (A i).card)
    {H : Type} [Group H] (hsize : Nat.card H = 2^41)
    (S : I → Subgroup G) (f : ∀ i, (S i) →* H)
    (hf : ∀ i, Function.Surjective (f i)) (z : H)
    (ha : ∀ i, (A i).card = Nat.card (S i))
    (hb : ∀ i, (B i).card = Nat.card {g : S i // f i g = z}) :
    Tendsto (empirical s (marked B) / empirical s (marked A)) atTop (𝓝 (1 / 2^41)) := by
  have he : ∀ i, (2:ℕ)^41 * (B i).card = (A i).card := by
    intro i
    rw [ha,hb,← hsize]
    exact equal_lifts _ (hf i) z
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using marked_law hl hA hB hne (by decide) he

end
end ResidueAtlas
