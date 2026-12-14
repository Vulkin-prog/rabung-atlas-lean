module
-- Adapted from the Rabung certificates project (Apache-2.0). See NOTICE.

public import ResidueAtlas.Edge
import Mathlib.Tactic.Ring

/-!
# Power labels and strict van der Waerden lower bounds

The construction uses any injection of the r-th roots of unity into
Fin r. It does not depend on a primitive root supplied by a checker.
-/
namespace ResidueAtlas
open Polynomial
public section
variable {p r k l : ℕ}

theorem power_stable [Fact p.Prime] (r : ℕ) : Stable (power p r) := by
  intro x y d _ _ hd
  unfold power
  rw [mul_pow,mul_pow,mul_left_inj' (pow_ne_zero _ hd)]

theorem palette [Fact p.Prime] (hr : 0 < r) (hd : r ∣ p-1) :
    ∃ C : ZMod p → Fin r, ∀ x y, x ≠ 0 → y ≠ 0 →
      (C x = C y ↔ power p r x = power p r y) := by
  let S := nthRootsFinset r (1:ZMod p)
  have hc : Fintype.card S ≤ Fintype.card (Fin r) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact (@Multiset.toFinset_card_le _ (Classical.decEq _) _).trans (card_nthRoots _ _)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have he (x : ZMod p) (h : x ≠ 0) : power p r x ∈ S := by
    apply (mem_nthRootsFinset hr _).mpr
    rw [power,← pow_mul,Nat.div_mul_cancel hd,ZMod.pow_card_sub_one_eq_one h]
  let C := fun x : ZMod p => if h : x ≠ 0 then e ⟨power p r x,he x h⟩ else (⟨0,hr⟩ : Fin r)
  refine ⟨C,fun x y hx hy => ?_⟩
  simp [C,hx,hy]

theorem punctured_relabel {α β : Type} {C : ZMod p → α} {D : ZMod p → β}
    (hc : Punctured C k) (he : ∀ x y, x ≠ 0 → y ≠ 0 → (D x = D y ↔ C x = C y)) :
    Punctured D k := by
  intro x d hd v hm
  by_cases h : ∃ j : ℕ, j < k ∧ x+j*d ≠ 0
  · obtain ⟨j,hj,hz⟩ := h
    exact hc x d hd (C (x+j*d)) fun i hi hi' =>
      (he _ _ hi' hz).mp ((hm i hi hi').trans (hm j hj hz).symm)
  exact hc x d hd (C x) fun i hi hz => (h ⟨i,hi,hz⟩).elim

theorem certificate_palette (h : Certificate p r k) :
    ∃ C : ZMod p → Fin r, Punctured C k := by
  obtain ⟨hp,hr,hd,hk,hkp,hs⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨C,hC⟩ := palette (by omega : 0 < r) hd
  exact ⟨C,punctured_relabel
    ((pass_punctured (by omega) (power_stable r) hkp).mp hs) hC⟩

/-- A valid field certificate implies a witness at its actual cyclic modulus. -/
theorem ring_of_certificate (h : Certificate p r k) : RingBound r k p := by
  obtain ⟨C,hc⟩ := certificate_palette h
  exact ⟨C, fun x d hd v hm => hc x d hd v fun i hi _ => hm i hi⟩

theorem free_of_certificate (h : Certificate p r k) : Bound r k ((k-1)*p+1) := by
  obtain ⟨C,hc⟩ := certificate_palette h
  obtain ⟨hp,hr,_,hk,_,_⟩ := h
  let : NeZero p := ⟨hp.ne_zero⟩
  let J := fun i : ℕ => if i = 0 then (⟨0,by omega⟩ : Fin r) else ⟨1,by omega⟩
  refine ⟨extend C J,punctured_free (by omega) hc ?_⟩
  intro v hv
  have hl := (hv 0 (by omega)).trans (hv 1 (by omega)).symm
  have he := congrArg Fin.val hl
  simp [J] at he

theorem certificate_mono (h : Certificate p r k) (hl : k ≤ l) (hlp : l ≤ p) :
    Certificate p r l := by
  obtain ⟨hp,hr,hd,hk,_,hs⟩ := h
  let : NeZero p := ⟨hp.ne_zero⟩
  exact ⟨hp,hr,hd,hk.trans hl,hlp,pass_mono (by omega) hs hl hlp⟩

/-- Lemma 4.2, including the endpoint where the new length equals p. -/
theorem growing_bound (h : Certificate p r k) (hl : k ≤ l) (hlp : l ≤ p) :
    Certificate p r l ∧ Bound r l ((l-1)*p+1) ∧ RingBound r l p := by
  have h' := certificate_mono h hl hlp
  exact ⟨h',free_of_certificate h',ring_of_certificate h'⟩

end
end ResidueAtlas
