module

public import ResidueAtlas.Triples

/-! # The missing length in the cubic run spectrum -/

namespace ResidueAtlas
public section

/-- Either constant segment of length 52 forces its missing endpoint. -/
theorem finish_run (x : CubicCode) (c : ZMod 2)
    (h : (∀ i : Fin 53, i ≠ 0 → x.val i = c) ∨ (∀ i : Fin 53, i ≠ 52 → x.val i = c)) :
    ∀ i : Fin 53, x.val i = c := by
  rcases h with h | h
  · intro i
    by_cases e : i = 0
    · subst i
      have u : x.val 0 + x.val 2 + x.val 17 + x.val 30 + x.val 33 + x.val 45 = 0 :=
        congrFun x.property 10
      rw [h 2 (by decide),h 17 (by decide),h 30 (by decide),h 33 (by decide),h 45 (by decide)] at u
      exact (by decide : ∀ a b : ZMod 2, a+b+b+b+b+b=0 → a=b) _ _ u
    exact h i e
  · intro i
    by_cases e : i = 52
    · subst i
      have u : x.val 36 + x.val 37 + x.val 46 + x.val 52 = 0 := congrFun x.property 1
      rw [h 36 (by decide),h 37 (by decide),h 46 (by decide)] at u
      exact (by decide : ∀ a b : ZMod 2, b+b+b+a=0 → a=b) _ _ u
    exact h i e

end
end ResidueAtlas
