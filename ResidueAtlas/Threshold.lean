module

public import ResidueAtlas.Bounds

/-!
# Exact construction threshold of a residue profile
-/

namespace ResidueAtlas
@[expose] public section

/-- M is the maximum ordinary run, L the length of the initial run. -/
def Profile (p r M L : ℕ) :=
  Ordinary (power p r) (M+1) ∧ ¬Ordinary (power p r) M ∧
  Prefix (power p r) L ∧ ¬Prefix (power p r) (L+1)

/-- The atlas threshold for a character with maxima M and L. -/
def level (p r M L : ℕ) :=
  if power p r (-1) = power p r 1 then max (M+1) (2*L+2)
  else max (M+1) (L+2)

variable {p r k M L : ℕ}

theorem ordinary_mono {α : Type} {C : ZMod p → α} {l : ℕ}
    (h : Ordinary C k) (hle : k ≤ l) : Ordinary C l := by
  intro a ha he v hc
  exact h a ha (by omega) v (fun i hi => hc i (by omega))

theorem prefix_cut {α : Type} {C : ZMod p → α}
    (hl : Prefix C L) (hne : ¬ Prefix C (L+1)) (b : ℕ) :
    ¬Prefix C b ↔ L < b := by
  exact ⟨fun h => lt_of_not_ge (fun he => h (prefix_mono he hl)),
    fun h hp => hne (prefix_mono h hp)⟩

theorem level_min (h : Profile p r M L) : 3 ≤ level p r M L := by
  have he : 1 ≤ L := by
    by_contra! h₀
    apply h.2.2.2
    intro i hi hl
    rw [show i = 1 by omega,Nat.cast_one]
  unfold level
  split <;> omega

/-- The two inequalities of an atlas entry characterize the full Rabung test. -/
theorem level_iff [Fact p.Prime] (h : Profile p r M L) (h₂ : 2 ≤ k) (hk : k ≤ p) :
    Pass (power p r) k ↔ level p r M L ≤ k := by
  have ho : Ordinary (power p r) k ↔ M < k :=
    ⟨fun he => lt_of_not_ge fun hl => h.2.1 (ordinary_mono he hl),
      fun hl => ordinary_mono h.1 hl⟩
  rw [Pass,ho,boundary_iff (power_stable r) h₂ hk,prefix_cut h.2.2.1 h.2.2.2]
  unfold edgeSize level
  split <;> omega

/-- Proposition 2.1, with the endpoint k = p also covered. -/
theorem atlas_bound (hp : p.Prime) (hd : r ∣ p-1)
    (h : Profile p r M L) (hl : level p r M L ≤ k) (hk : k ≤ p) :
    Bound r k ((k-1)*p+1) := by
  let : Fact p.Prime := ⟨hp⟩
  have h₃ := (level_min h).trans hl
  have hs := (level_iff h (by omega : 2 ≤ k) hk).mpr hl
  have hr : 2 ≤ r := by
    have hr₀ := Nat.pos_of_dvd_of_pos hd (by omega)
    by_contra! hh
    have he : r = 1 := by omega
    subst r
    apply hs.2 0 (by omega) 1
    intro i hi hne
    rw [Nat.cast_zero,sub_zero,power,Nat.div_one]
    exact ZMod.pow_card_sub_one_eq_one (cast_nonzero (by omega) (by omega))
  exact free_of_certificate ⟨hp,hr,hd,h₃,hk,hs⟩

/-- Lemma 6.1 for arbitrary finite presentations and separating images.
Surjectivity is the only compatibility needed for the size argument. -/
theorem sandwich {P H I : Type} [Finite P] (q : P → H) (f : H → I)
    (hq : Function.Surjective q) (hf : Function.Surjective f)
    {U : ℕ} (hP : Nat.card P ≤ U) (hI : Nat.card I = U) :
    Nat.card H = U ∧ Function.Bijective q ∧ Function.Bijective f := by
  let : Finite H := Finite.of_surjective q hq
  have h₁ := Nat.card_le_card_of_surjective q hq
  have h₂ := Nat.card_le_card_of_surjective f hf
  exact ⟨by omega,(Nat.bijective_iff_surjective_and_card q).mpr ⟨hq,by omega⟩,
    (Nat.bijective_iff_surjective_and_card f).mpr ⟨hf,by omega⟩⟩

end
end ResidueAtlas
