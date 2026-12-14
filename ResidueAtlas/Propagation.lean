module

public import ResidueAtlas.Identities
import Mathlib.Tactic.IntervalCases

/-!
# Propagation without a lower bound on the characteristic

Only a flat eleven-site prefix and evenness of the character are
needed. The root condition prevents no divisions by itself. Instead
the common value is nonzero because the first two arguments differ.
-/
namespace ResidueAtlas
public section
variable {F E : Type} [Field F] [Field E] {χ : F →*₀ E} {w : F} {c : E}

theorem flat_ne_zero (h : Flat χ w 11 c) : c ≠ 0 := by
  intro hc
  have h₀ := (map_eq_zero χ).mp ((h 0 (by decide)).trans hc)
  have h₁ := (map_eq_zero χ).mp ((h 1 (by decide)).trans hc)
  simp [shift] at h₀
  simp [shift,h₀] at h₁

theorem force_phase (hw : Quadratic w) (hm : χ (-1) = 1) (h : Flat χ w 11 c) :
    c = 1 ∧ χ 2 = 1 ∧ χ 3 = 1 ∧ χ 11 = 1 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_,h₈,_,_,_,_,_,_,_,_,_,_,h₁₉,_⟩ := identities hw hm
  have hc := flat_ne_zero h
  have u₂₂ : χ (shift w 22) = 1 := by
    rw [h 10 (by decide),h 4 (by decide)] at h₁
    exact (mul_eq_left₀ hc).mp h₁
  have c₄ : c = χ 2 ^ 4 := by
    rw [h 7 (by decide),h 8 (by decide),h 10 (by decide)] at h₂
    exact mul_right_cancel₀ hc h₂
  have ha : χ 2 ≠ 0 := by
    intro he
    simp [he] at c₄
    exact hc c₄
  have u₂₄ : χ (shift w 24) = χ 2 := by
    rw [h 9 (by decide),h 0 (by decide),mul_comm (χ 2)] at h₃
    exact mul_left_cancel₀ hc h₃
  have u₂₃ : χ (shift w 23) = χ 2 := by
    rw [h 10 (by decide),h 7 (by decide),mul_comm (χ 2)] at h₅
    exact mul_left_cancel₀ hc h₅
  have hba : χ 3 = χ 2 := by
    rw [h 8 (by decide),u₂₄] at h₄
    rw [h 7 (by decide),u₂₃] at h₆
    exact mul_right_cancel₀ ha (h₆.symm.trans h₄)
  have a₁ : χ 2 = 1 := by
    rw [h 9 (by decide),u₂₂,mul_one,hba,c₄] at h₁₉
    have hc' : χ 2 ^ 3 * χ 2 = χ 2 ^ 3 * 1 := by
      rw [← pow_succ,h₁₉,mul_one,← pow_succ']
    exact mul_left_cancel₀ (pow_ne_zero _ ha) hc'
  rw [a₁,one_pow] at c₄
  refine ⟨c₄,a₁,hba.trans a₁,?_⟩
  rw [h 3 (by decide),h 6 (by decide),h 9 (by decide),c₄,a₁] at h₈
  simpa using h₈.symm

theorem partner {t u : E} (ht : t^2 = 1) (he : t*u = 1) : u = t := by
  calc u = t^2*u := by rw [ht,one_mul]
       _ = t := by rw [sq,mul_assoc,he,mul_one]

/-- Theorem 8.1 over any pair of fields for a zero-extended even character. -/
theorem propagate (hw : Quadratic w) (hm : χ (-1) = 1) (h : Flat χ w 11 c) :
    c = 1 ∧ χ 2 = 1 ∧ χ 3 = 1 ∧ χ 11 = 1 ∧
    ∃ t : E, t^2 = 1 ∧ ∀ j : ℕ, j < 26 →
      χ (shift w j) = if 11 ≤ j ∧ j ≤ 20 then t else 1 := by
  obtain ⟨hc,ha,hb,he⟩ := force_phase hw hm h
  refine ⟨hc,ha,hb,he,?_⟩
  obtain ⟨h₁,_,h₃,h₄,h₅,_,h₇,_,h₉,h₁₀,h₁₁,h₁₂,h₁₃,h₁₄,h₁₅,h₁₆,h₁₇,h₁₈,_⟩ :=
    identities hw hm
  have u (j : ℕ) (hj : j < 11) := (h j hj).trans hc
  simp only [u 0 (by decide),u 3 (by decide),u 4 (by decide),u 6 (by decide),
    u 7 (by decide),u 8 (by decide),u 9 (by decide),u 10 (by decide),
    ha,hb,one_mul,mul_one] at h₁ h₃ h₄ h₅ h₇ h₉ h₁₀ h₁₂ h₁₃ h₁₄ h₁₆ h₁₇ h₁₈
  rw [h₃] at h₄ h₁₁
  rw [h₄,mul_one] at h₉ h₁₅
  have u₁₈ := partner h₉ h₁₀
  have u₂₀ := partner h₉ h₁₁
  rw [u₁₈,mul_comm] at h₁₃
  have u₁₁ := partner h₉ h₁₃
  rw [u₁₁] at h₁₄ h₁₅
  have u₁₉ := partner h₉ h₁₄
  have u₁₇ := partner h₉ h₁₇
  rw [← h₁₅,mul_comm] at h₁₈
  have u₁₄ := partner h₉ h₁₈
  refine ⟨_,h₉,fun j hj => ?_⟩
  by_cases hh : j < 11
  · rw [u j hh,ite_eq_right (by omega)]
  interval_cases j <;> simp [h₁,h₃,h₄,h₅,h₇,← h₁₂,← h₁₅,← h₁₆,
    u₁₁,u₁₄,u₁₇,u₁₈,u₁₉,u₂₀]

end
end ResidueAtlas
