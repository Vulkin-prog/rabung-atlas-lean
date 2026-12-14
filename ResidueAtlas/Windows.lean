module
-- Adapted from the Rabung certificates project (Apache-2.0). See NOTICE.

public import ResidueAtlas.Model
import Mathlib.Tactic.Ring

/-!
# Ordinary and punctured windows
-/
namespace ResidueAtlas
public section
variable {α : Type} {p k l : ℕ} {C : ZMod p → α}

theorem cast_nonzero {x : ℕ} (h : 0 < x) (h' : x < p) : (x : ZMod p) ≠ 0 := by
  intro he
  exact Nat.not_dvd_of_pos_of_lt h h' ((ZMod.natCast_eq_zero_iff ..).mp he)

theorem shift_nonzero {i j : ℕ} (hi : i < p) (hj : j < p) (hne : i ≠ j) :
    (i:ZMod p) - j ≠ 0 := by
  intro hz
  have he := congrArg ZMod.val (sub_eq_zero.mp hz)
  rw [ZMod.val_natCast_of_lt hi,ZMod.val_natCast_of_lt hj] at he
  exact hne he

/-- Wrap-around forces the unique missing position. No primality is needed. -/
theorem window_iff [NeZero p] (hpos : 0 < k) (hk : k ≤ p) : Window C k ↔ Pass C k := by
  constructor
  · intro h
    constructor
    · intro a _ _ v hm
      exact h (a:ZMod p) v fun i hi _ => hm i hi
    intro j hj v hm
    apply h (-(j:ZMod p)) v
    intro i hi hz
    have hne : i ≠ j := by
      intro he
      simp [he] at hz
    simpa [sub_eq_add_neg,add_comm] using hm i hi hne
  rintro ⟨ho,hb⟩ t v hm
  by_cases h : ∃ j : ℕ, j < k ∧ t+j = 0
  · obtain ⟨j,hj,hz⟩ := h
    have he : t = -(j : ZMod p) := eq_neg_of_add_eq_zero_left hz
    apply hb j hj v
    intro i hi hne
    have hz' : t+i ≠ 0 := by
      rw [he,add_comm,← sub_eq_add_neg]
      exact shift_nonzero (hi.trans_le hk) (hj.trans_le hk) hne
    simpa [he,sub_eq_add_neg,add_comm] using hm i hi hz'
  have hn : ∀ i : ℕ, i < k → t+i ≠ 0 := fun i hi he => h ⟨i,hi,he⟩
  have ht := t.val_lt
  have hp : 0 < t.val := by
    exact Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (by simpa using hn 0 (by omega)))
  have he : t.val + (k-1) < p := by
    by_contra hv
    apply hn (p-t.val) (by omega)
    rw [← ZMod.natCast_zmod_val t, ← Nat.cast_add]
    simp [Nat.add_sub_of_le ht.le]
  exact ho t.val hp he v fun i hi => by simpa using hm i hi (hn i hi)

/-- Scaling by an invertible step transfers a window condition to every step. -/
theorem punctured_iff [Fact p.Prime] (hs : Stable C) :
    Punctured C k ↔ Window C k := by
  constructor
  · intro h t v hm
    apply h t 1 one_ne_zero v
    simpa using hm
  intro h x d hd v hm
  let t := x / d
  have he (i : ℕ) : x + i*d = (t + i)*d := by
    rw [add_mul,show t*d = x from div_mul_cancel₀ _ hd]
  have hw (i : ℕ) (hi : i < k) (hz : t+i ≠ 0) : C ((t+i)*d) = v := by
    rw [← he]
    exact hm i hi (by rw [he]; exact mul_ne_zero hz hd)
  by_cases hex : ∃ j : ℕ, j < k ∧ t+j ≠ 0
  · obtain ⟨j,hj,hz⟩ := hex
    exact h t (C (t+j)) fun i hi hi' =>
      (hs _ _ d hi' hz hd).mp ((hw i hi hi').trans (hw j hj hz).symm)
  exact h t v fun i hi hz => (hex ⟨i,hi,hz⟩).elim

theorem pass_punctured [Fact p.Prime] (hpos : 0 < k) (hs : Stable C) (hk : k ≤ p) :
    Pass C k ↔ Punctured C k :=
  ((punctured_iff hs).trans (window_iff hpos hk)).symm

/-- Length monotonicity at fixed modulus follows by restricting a normalized
window to its initial k entries. This works even for a composite modulus. -/
theorem pass_mono [NeZero p] (hpos : 0 < k) (h : Pass C k) (hl : k ≤ l) (hp : l ≤ p) :
    Pass C l := by
  have hh := (window_iff hpos (hl.trans hp)).mpr h
  exact (window_iff (hpos.trans_le hl) hp).mp fun t v hm => hh t v fun i hi => hm i (hi.trans_le hl)

theorem cyclic_from_pass [Fact p.Prime] (hpos : 0 < k) (hs : Stable C) (hk : k ≤ p) (h : Pass C k) :
    Cyclic C k :=
  fun x d hd v hm => (pass_punctured hpos hs hk).mp h x d hd v fun i hi _ => hm i hi

end
end ResidueAtlas
