module

public import ResidueAtlas.Continuation
public import ResidueAtlas.Bounds
import Mathlib.Tactic.NormNum.Prime

/-!
# Ordinary intervals for the quadratic and the exact exceptional cutoff
-/

namespace ResidueAtlas
public section

theorem shift_nonvanishing {p : ℕ} [Fact p.Prime] (hp : 79 < p)
    {w : ZMod p} (hw : Quadratic w) {j : ℕ} (hj : j ≤ 31) : shift w j ≠ 0 := by
  intro hz
  have hq : w = -(j:ZMod p) := eq_neg_of_add_eq_zero_left hz
  unfold Quadratic at hw
  rw [hq] at hw
  have hD : ∀ i : Fin 32, ((-(i.val:ℤ))^2 + 31*(-(i.val:ℤ)) + 216) ∣
      2^5 * 3^3 * 11 * 31 * 43 * 79 := by decide +kernel
  have hu := Int.cast_dvd_cast (α := ZMod p) _ _ (hD ⟨j,by omega⟩)
  push_cast at hu
  rw [hw,zero_dvd_iff] at hu
  have hne (n : ℕ) (hl : 0 < n) (hr : n ≤ 79) : (n:ZMod p) ≠ 0 :=
    cast_nonzero hl (by omega)
  have hh : (2:ZMod p)^5 * 3^3 * 11 * 31 * 43 * 79 ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_
    · exact pow_ne_zero _ (by simpa using hne 2 (by omega) (by omega))
    · exact pow_ne_zero _ (by simpa using hne 3 (by omega) (by omega))
    · simpa using hne 11 (by omega) (by omega)
    · simpa using hne 31 (by omega) (by omega)
    · simpa using hne 43 (by omega) (by omega)
    · simpa using hne 79 (by omega) (by omega)
  exact hh (by convert hu using 1;norm_num)

/-- All 32 sites lie in the ordinary word at every root above 79. -/
theorem inside_word {p : ℕ} [Fact p.Prime] (hp : 79 < p)
    {w : ZMod p} (hw : Quadratic w) : 0 < w.val ∧ w.val+31 < p := by
  have hw' := ZMod.val_lt w
  constructor
  · have hn := shift_nonvanishing hp hw (j := 0) (by decide)
    simp only [shift,Nat.cast_zero,add_zero] at hn
    exact Nat.pos_of_ne_zero ((ZMod.val_ne_zero _).mpr hn)
  by_contra! h
  apply shift_nonvanishing hp hw (j := p-w.val) (by omega)
  rw [shift,Nat.cast_sub hw'.le,ZMod.natCast_self,ZMod.natCast_zmod_val]
  ring

/-- Sharpness of the uniform cutoff for the no-wrap assertion alone. -/
theorem endpoint_79 : Nat.Prime 79 ∧ (50 : ZMod 79)^2 + 31*50 + 216 = 0 ∧
    (50 : ZMod 79) + 29 = 0 := by
  refine ⟨by norm_num,?_⟩
  decide +kernel

end
end ResidueAtlas
