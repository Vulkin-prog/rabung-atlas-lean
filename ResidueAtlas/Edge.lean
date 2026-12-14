module
-- Adapted from the Rabung certificates project (Apache-2.0). See NOTICE.

public import ResidueAtlas.Lift
import Mathlib.Tactic.Ring

/-!
# Reduction to a single prefix

In the reflection-invariant case the smallest of the two-sided tests
has length ceil((k−1)/2) = floor(k/2). A singleton is monochromatic.
-/
namespace ResidueAtlas
public section
variable {α : Type} {p k : ℕ} {C : ZMod p → α}

theorem even_label [NeZero p] [Nontrivial (ZMod p)] (hs : Stable C) (he : C (-1) = C 1)
    {x : ZMod p} (hx : x ≠ 0) : C (-x) = C x := by
  simpa using (hs (-1) 1 x (by simp) one_ne_zero hx).mpr he

theorem right_prefix {j : ℕ} {v : α} (hj : j+1 < k)
    (h : ∀ i : ℕ, i < k → i ≠ j → C ((i:ZMod p)-j) = v) :
    Prefix C (k-1-j) := by
  have he (l : ℕ) (hl : 1 ≤ l) (hu : l ≤ k-1-j) : C l = v := by
    simpa using h (l+j) (by omega) (by omega)
  intro i hi hu
  simpa using (he i hi hu).trans (he 1 (by omega) (by omega)).symm

theorem left_prefix [NeZero p] [Nontrivial (ZMod p)] (hs : Stable C) (hk : k ≤ p)
    {j : ℕ} {v : α} (hj : j < k)
    (h : ∀ i : ℕ, i < k → i ≠ j → C ((i:ZMod p)-j) = v) :
    Prefix C j := by
  have he (l : ℕ) (hl : 1 ≤ l) (hu : l ≤ j) : C (-(l:ZMod p)) = v := by
    have hh := h (j-l) (by omega) (by omega)
    rw [Nat.cast_sub hu,sub_right_comm,sub_self,zero_sub] at hh
    exact hh
  intro i hi hu
  have ht := (he i hi hu).trans (he 1 (by omega) (by omega)).symm
  apply (hs _ _ (-1) (cast_nonzero hi (by omega)) one_ne_zero (by simp)).mp
  simpa using ht

theorem prefix_mono {l m : ℕ} (hm : l ≤ m) (h : Prefix C m) : Prefix C l :=
  fun i hl hu => h i hl (hu.trans hm)

theorem boundary_symmetric [NeZero p] [Nontrivial (ZMod p)] (hs : Stable C) (hk : k ≤ p)
    (h₂ : 2 ≤ k) (he : C (-1) = C 1) :
    Boundary C k ↔ ¬Prefix C (k/2) := by
  constructor
  · intro hb hl
    let j := k/2
    apply hb j (by unfold j;omega) (C 1)
    intro i hi hne
    rcases lt_or_gt_of_ne hne with hil|hil
    · have hp : 0 < j-i := by omega
      have hh := even_label hs he (cast_nonzero hp (by unfold j;omega : j-i < p))
      rw [← neg_sub,← Nat.cast_sub hil.le,hh]
      exact hl (j-i) hp (by unfold j;omega)
    rw [← Nat.cast_sub hil.le]
    exact hl (i-j) (by omega) (by unfold j;omega)
  intro h j hj v hm
  rcases le_or_gt (k/2) j with h₁|h₁
  · exact h (prefix_mono h₁ (left_prefix hs hk hj hm))
  exact h (prefix_mono (by omega : k / 2 ≤ k - 1 - j) (right_prefix (by omega) hm))

theorem boundary_asymmetric [NeZero p] [Nontrivial (ZMod p)] (hs : Stable C) (hk : k ≤ p)
    (h₂ : 2 ≤ k) (he : C (-1) ≠ C 1) :
    Boundary C k ↔ ¬Prefix C (k-1) := by
  constructor
  · intro hb hl
    apply hb 0 (by omega) (C 1)
    intro i hi hne
    simpa using hl i (by omega) (by omega)
  intro h j hj v hm
  by_cases h₀ : j = 0
  · subst j
    exact h (right_prefix (j:=0) (by omega) hm)
  by_cases h₁ : j = k-1
  · exact h (h₁ ▸ left_prefix hs hk hj hm)
  apply he
  have hl := hm (j-1) (by omega) (by omega)
  have hr := hm (1+j) (by omega) (by omega)
  rw [Nat.cast_sub (by omega),sub_right_comm,sub_self,zero_sub,Nat.cast_one] at hl
  simpa using hl.trans hr.symm

/-- Operational and one-interval versions of the boundary requirement. -/
theorem boundary_iff [NeZero p] [Nontrivial (ZMod p)] [DecidableEq α] (hs : Stable C)
    (h₂ : 2 ≤ k) (hk : k ≤ p) :
    Boundary C k ↔ ¬Prefix C (edgeSize C k) := by
  unfold edgeSize
  split
  · exact boundary_symmetric hs hk h₂ (by assumption)
  exact boundary_asymmetric hs hk h₂ (by assumption)

theorem pass_exists [Fact p.Prime] (hs : Stable C) (h₂ : 2 ≤ k) (hk : k ≤ p) :
    Pass C k ↔ ∃ J : ℕ → α, Allowed C J k ∧ Free (extend C J) k ((k-1)*p+1) := by
  classical
  constructor
  · intro h
    obtain ⟨i,hi,hne⟩ : ∃ i : ℕ, i < k ∧ i ≠ 0 ∧ C i ≠ C 1 := by
      by_contra! h'
      apply h.2 0 (by omega) (C 1)
      intro i hi hne
      simpa using h' i hi hne
    let J := fun j : ℕ => if j = 0 then C 1 else C i
    refine ⟨J,?_,pass_free hs h₂ hk h ?_⟩
    · intro j _
      unfold J
      split
      · exact ⟨1,one_ne_zero,rfl⟩
      exact ⟨i,cast_nonzero (by omega) (by omega),rfl⟩
    intro v hv
    have h₀ := hv 0 (by omega)
    have h₁ := hv 1 (by omega)
    simp only [J,ite_true,one_ne_zero,ite_false] at h₀ h₁
    exact hne.2 (h₁.trans h₀.symm)
  rintro ⟨J,ha,hf⟩
  exact ((rabung_iff hs h₂ hk ha).mp hf).1

end
end ResidueAtlas
