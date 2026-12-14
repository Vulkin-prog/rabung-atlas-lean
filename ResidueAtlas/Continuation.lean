module

public import ResidueAtlas.Propagation

/-!
# Odd exponents, a ten-site test and reflection

The ten-site neutral test works for every odd exponent prime to five.
No search for discrete logarithms enters the proof.
-/

namespace ResidueAtlas
@[expose] public section
variable {F E : Type} [Field F] [Field E] {χ : F →*₀ E} {r : ℕ} {w : F} {c : E}

/-- The character has exponent dividing r on nonzero arguments. -/
def Exponent (χ : F →*₀ E) (r : ℕ) := ∀ x : F, x ≠ 0 → χ x ^ r = 1

/-- Neutrality on the ten selected sites below eleven. -/
def Ten (χ : F →*₀ E) (w : F) :=
  ∀ j : ℕ, j < 11 → j ≠ 8 → χ (shift w j) = 1

theorem odd_square {t : E} (hr : Odd r) (ht : t^2 = 1) (he : t^r = 1) : t = 1 := by
  obtain ⟨n,rfl⟩ := hr
  rwa [pow_succ,pow_mul,ht,one_pow,one_mul] at he

theorem even_of_odd (hr : Odd r) (he : Exponent χ r) : χ (-1) = 1 :=
  odd_square hr (by rw [← map_pow,neg_one_sq,map_one]) (he _ (neg_ne_zero.mpr one_ne_zero))

theorem odd_propagate (hw : Quadratic w) (hr : Odd r) (he : Exponent χ r)
    (h : Flat χ w 11 c) : Flat χ w 26 1 := by
  obtain ⟨_,_,_,_,t,ht,hu⟩ := propagate hw (even_of_odd hr he) h
  have hn : χ (shift w 12) = t := by simpa using hu 12 (by decide)
  have ht' : t ≠ 0 := by intro hz;simp [hz] at ht
  have hp := he (shift w 12) ((map_ne_zero χ).mp (hn.symm ▸ ht'))
  rw [hn] at hp
  have h₁ := odd_square hr ht hp
  intro j hj
  simpa [h₁] using hu j hj

theorem ten_fifth (hw : Quadratic w) (hm : χ (-1) = 1) (h : Ten χ w) :
    χ 2 ^ 5 = 1 ∧ χ (shift w 8) = χ 2 ^ 4 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_,_,_,_,_,_,_,_,_,_,_,_,h₁₉,_⟩ := identities hw hm
  simp only [h 0 (by decide) (by decide),h 4 (by decide) (by decide),
    h 7 (by decide) (by decide),h 9 (by decide) (by decide),h 10 (by decide) (by decide),
    mul_one,one_mul] at h₁ h₂ h₃ h₄ h₅ h₆ h₁₉
  rw [h₁] at h₁₉
  rw [h₂,h₆,h₃,h₅] at h₄
  have ha : χ 2 ≠ 0 := by intro hz;simp [hz] at h₁₉
  have hab : χ 2 ^ 3 * χ 3 = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero ha ha)
    calc
      _ = χ 2 ^ 4 * (χ 3 * χ 2) := by ring
      _ = _ := by rw [h₄,one_mul]
  refine ⟨?_,h₂⟩
  calc χ 2 ^ 5 = χ 2 ^ 5 * (χ 2 * χ 3 ^ 2) := by rw [← h₁₉,mul_one]
       _ = (χ 2 ^ 3 * χ 3)^2 := by ring
       _ = 1 := by rw [hab,one_pow]

/-- Ten individual tests suffice for every odd exponent coprime to five. -/
theorem ten_propagate (hw : Quadratic w) (hr : Odd r) (h5 : r.Coprime 5)
    (he : Exponent χ r) (h : Ten χ w) : Flat χ w 26 1 := by
  obtain ⟨ha,hb⟩ := ten_fifth hw (even_of_odd hr he) h
  have hn : χ 2 ≠ 0 := by intro hz;simp [hz] at ha
  have hp := he 2 ((map_ne_zero χ).mp hn)
  have hd := Nat.dvd_gcd (orderOf_dvd_iff_pow_eq_one.mpr hp)
    (orderOf_dvd_iff_pow_eq_one.mpr ha)
  rw [h5.gcd_eq_one,Nat.dvd_one,orderOf_eq_one_iff] at hd
  apply odd_propagate hw hr he (c := 1)
  intro j hj
  by_cases hj' : j = 8
  · rw [hj',hb,hd,one_pow]
  exact h _ hj hj'

theorem forced_tail (hw : Quadratic w) (hm : χ (-1) = 1) (h : Flat χ w 11 c) :
    χ (shift w 27) = 1 ∧ χ (shift w 28) = 1 ∧ χ (shift w 31) = 1 := by
  obtain ⟨hc,ha,hb,he⟩ := force_phase hw hm h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h₂₇,h₂₈,h₃₁⟩ := identities hw hm
  simp only [h 0 (by decide),h 3 (by decide),h 4 (by decide),hc,ha,hb,he,one_pow,mul_one]
    at h₂₇ h₂₈ h₃₁
  exact ⟨h₂₇,h₂₈,h₃₁⟩

theorem skip_stops (hw : Quadratic w) (hr : Odd r) (he : Exponent χ r)
    (h : Flat χ w 11 c) (h₂₆ : χ (shift w 26) = 1) : Flat χ w 29 1 := by
  obtain ⟨h₂₇,h₂₈,_⟩ := forced_tail hw (even_of_odd hr he) h
  intro j hj
  by_cases h' : j < 26
  · exact odd_propagate hw hr he h j h'
  rcases (by omega : j = 26 ∨ j = 27 ∨ j = 28) with rfl|rfl|rfl <;> assumption

theorem mirror (hm : χ (-1) = 1) {j : ℕ} (hj : j ≤ 31) :
    χ (shift (-31-w) j) = χ (shift w (31-j)) := by
  rw [show shift (-31-w) j = -(shift w (31-j)) by
    unfold shift
    rw [Nat.cast_sub hj]
    push_cast
    ring]
  exact even_character hm _

/-- Overlap of the two conjugate windows at the same prime. -/
theorem both_roots (hm : χ (-1) = 1) :
    Flat χ w 26 1 ∧ Flat χ (-31-w) 26 1 ↔ Flat χ w 32 1 := by
  constructor
  · rintro ⟨h,h'⟩ j hj
    by_cases h₀ : j < 26
    · exact h j h₀
    have hu := h' (31-j) (by omega)
    rw [mirror hm (by omega),show 31-(31-j)=j by omega] at hu
    exact hu
  intro h
  refine ⟨fun i hi => h i (by omega),fun i hi => ?_⟩
  rw [mirror hm (by omega)]
  exact h _ (by omega)

end
end ResidueAtlas
