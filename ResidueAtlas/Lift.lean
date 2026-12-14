module
-- Adapted from the Rabung certificates project (Apache-2.0). See NOTICE.

public import ResidueAtlas.Windows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lifting a punctured progression through a specified joker

The joker at j*p can be given any colour in the image on nonzero residues.
The direction causing a failure depends on that colour.
-/
namespace ResidueAtlas
public section
variable {α : Type} {p k : ℕ} {C : ZMod p → α} {J : ℕ → α}

theorem extend_mul [NeZero p] (C : ZMod p → α) (J : ℕ → α) (j : ℕ) :
    extend C J (j*p) = J j := by
  simp [extend,Nat.mul_div_cancel _ (NeZero.pos p)]

theorem extend_nonzero {x : ℕ} (C : ZMod p → α) (J : ℕ → α) (h : (x:ZMod p) ≠ 0) :
    extend C J x = C x := by simp [extend,h]

theorem free_varied [NeZero p] (hf : Free (extend C J) k ((k-1)*p+1)) :
    Varied J k := by
  intro v hm
  refine hf 0 p (NeZero.pos p) (by simp) v ?_
  intro i hi
  rw [zero_add,extend_mul,hm i hi]

theorem free_ordinary (hp : 0 < k) (hk : k ≤ p)
    (hf : Free (extend C J) k ((k-1)*p+1)) : Ordinary C k := by
  intro a ha he v hm
  by_cases hk' : k = 1
  · subst k
    exact hf 0 1 (by decide) (by simp) (extend C J 0) fun i hi => by
      rw [show i = 0 by omega]
  have hh : p ≤ (k-1)*p := Nat.le_mul_of_pos_left p (by omega)
  apply hf a 1 (by decide) (by rw [mul_one];omega) v
  intro i hi
  rw [mul_one,extend_nonzero C J (cast_nonzero (by omega) (by omega)),Nat.cast_add,hm i hi]

/-- Punctured colourings admit arbitrary varying joker assignments. -/
theorem punctured_free [NeZero p]
    (h₂ : 2 ≤ k) (h : Punctured C k) (hj : Varied J k) :
    Free (extend C J) k ((k-1)*p+1) := by
  intro a d hd hi v hm
  have hd' : d ≤ p :=
    Nat.le_of_mul_le_mul_left (by omega : (k-1)*d ≤ (k-1)*p) (by omega)
  rcases hd'.eq_or_lt with he|hl
  · subst d
    have h₀ : a = 0 := by omega
    subst a
    apply hj v
    intro i hi'
    simpa [extend_mul] using hm i hi'
  apply h a d (cast_nonzero hd hl) v
  intro i hi' hn
  have hj' : ((a+i*d:ℕ):ZMod p) ≠ 0 := by push_cast;exact hn
  simpa only [extend_nonzero C J hj',Nat.cast_add,Nat.cast_mul] using hm i hi'

theorem pass_free [Fact p.Prime] (hs : Stable C) (h₂ : 2 ≤ k) (hk : k ≤ p)
    (h : Pass C k) (hj : Varied J k) :
    Free (extend C J) k ((k-1)*p+1) :=
  punctured_free h₂ ((pass_punctured (by omega) hs hk).mp h) hj

theorem lift_identity {d : ℕ} (hd : d ≤ p) (i j : ℕ) :
    ((j*(p-d)+i*d:ℕ):ZMod p) = (i-j : ZMod p) * d := by
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hd,ZMod.natCast_self,Nat.cast_mul]
  ring

theorem free_boundary [Fact p.Prime] (hs : Stable C) (h₂ : 2 ≤ k) (hk : k ≤ p)
    (ha : Allowed C J k) (hf : Free (extend C J) k ((k-1)*p+1)) :
    Boundary C k := by
  intro j hj v hm
  obtain ⟨u,hu,hu'⟩ := ha j hj
  obtain ⟨l,hl,hne⟩ : ∃ l : ℕ, l < k ∧ l ≠ j := by
    by_cases hj' : j = 0
    · exact ⟨1,by omega,by omega⟩
    exact ⟨0,by omega,Ne.symm hj'⟩
  let z : ZMod p := l-j
  have hz : z ≠ 0 := shift_nonzero (hl.trans_le hk) (hj.trans_le hk) hne
  let d := (u/z).val
  have hd : 0 < d := Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr (div_ne_zero hu hz))
  have hd' : d < p := ZMod.val_lt _
  have hd₀ := cast_nonzero hd hd'
  have hd₁ : z * (d:ZMod p) = u := by
    rw [show (d:ZMod p) = u/z from ZMod.natCast_zmod_val _,mul_div_cancel₀ _ hz]
  have hbound : j*(p-d)+(k-1)*d < (k-1)*p+1 := by
    have hh := Nat.mul_le_mul_right (p-d) (by omega : j ≤ k-1)
    rw [Nat.mul_sub (k-1)] at hh
    have := Nat.mul_le_mul_left (k-1) hd'.le
    omega
  apply hf (j*(p-d)) d hd hbound (J j)
  intro i hi
  by_cases he : i = j
  · subst i
    rw [← Nat.mul_add, Nat.sub_add_cancel hd'.le,extend_mul]
  have hd₂ := shift_nonzero (hi.trans_le hk) (hj.trans_le hk) he
  rw [extend_nonzero C J (by rw [lift_identity hd'.le]; exact mul_ne_zero hd₂ hd₀),
    lift_identity hd'.le,← hu',← hd₁]
  exact (hs _ _ _ hd₂ hz hd₀).mpr ((hm i hi he).trans (hm l hl hne).symm)

/-- Proposition 4.3 for each particular admissible joker assignment. -/
theorem rabung_iff [Fact p.Prime] (hs : Stable C) (h₂ : 2 ≤ k) (hk : k ≤ p)
    (ha : Allowed C J k) :
    Free (extend C J) k ((k-1)*p+1) ↔ Pass C k ∧ Varied J k := by
  exact ⟨fun hf => ⟨⟨free_ordinary (by omega) hk hf,free_boundary hs h₂ hk ha hf⟩,
    free_varied hf⟩,fun h => pass_free hs h₂ hk h.1 h.2⟩

end
end ResidueAtlas
