module
-- Adapted from the Rabung certificates project (Apache-2.0). See NOTICE.

public import Mathlib.NumberTheory.LucasPrimality

/-!
# Small proof terms for large modular powers

The recursion is structural in the number of bits. No VM result is
imported as an equality. The Lucas test below is a theorem of Mathlib.
-/

namespace ResidueAtlas
@[expose] public section

/-- Binary exponentiation with an explicit bit budget. -/
def mpow (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % p
  | n+1, a, m =>
    ((if m % 2 = 1 then a else 1) * mpow p n (a*a % p) (m / 2)) % p

variable {p n m a : ℕ}

theorem mpow_cast (p a : ℕ) (h : m < 2 ^ n) :
    (mpow p n a m : ZMod p) = (a:ZMod p) ^ m := by
  induction n generalizing a m with
  | zero =>
    simp only [pow_zero] at h
    rw [show m = 0 by omega,mpow,ZMod.natCast_mod,Nat.cast_one,pow_zero]
  | succ n ih =>
    rw [pow_succ'] at h
    rw [mpow,ZMod.natCast_mod,Nat.cast_mul,ih _ (Nat.div_lt_of_lt_mul h),
        ZMod.natCast_mod,Nat.cast_mul,← sq,← pow_mul]
    have he : ((if m % 2 = 1 then a else 1 : ℕ) : ZMod p) = (a:ZMod p) ^ (m%2) := by
      by_cases ho : m % 2 = 1
      · simp [ho]
      simp [show m % 2 = 0 by omega]
    rw [he,← pow_add,Nat.mod_add_div]

theorem mpow_val (p a : ℕ) (h : m < 2^n) :
    ((a:ZMod p) ^ m).val = mpow p n a m := by
  rw [← mpow_cast p a h, ZMod.val_natCast]
  cases n <;> simp [mpow]

theorem power_one_test (hp : 1 < p) (h : m < 2^n) :
    (a:ZMod p) ^ m = 1 ↔ mpow p n a m = 1 := by
  constructor
  · intro he
    rw [← mpow_val p a h,he,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hp]
  · intro he
    rw [← mpow_cast p a h,he,Nat.cast_one]

/-- A Lucas proof checking a factored list with repetitions. -/
theorem lucas_list (hp : 1 < p) (hs : p ≤ 2^n) (a : ℕ)
    (qs : List ℕ) (hf : qs.prod = p-1)
    (hq : ∀ q ∈ qs, Nat.Prime q)
    (ha : mpow p n a (p-1) = 1)
    (ht : qs.all (fun q => mpow p n a ((p-1)/q) != 1) = true) : p.Prime := by
  apply lucas_primality p (a:ZMod p) ((power_one_test hp (by omega : p-1 < 2^n)).mpr ha)
  intro q hq' hd he
  rw [← hf] at hd
  have hm : q ∈ qs := by
    clear ht hf
    induction qs with
    | nil => exact False.elim (hq'.not_dvd_one hd)
    | cons b bs ih =>
      rw [List.prod_cons,hq'.dvd_mul] at hd
      rcases hd with hd|hd
      · exact List.mem_cons.mpr (.inl ((Nat.prime_dvd_prime_iff_eq hq' (hq b (by simp))).mp hd))
      · exact List.mem_cons_of_mem _ (ih (fun c hc => hq c (List.mem_cons_of_mem _ hc)) hd)
  have he' := (power_one_test hp ((Nat.div_le_self (p-1) q).trans_lt
    (by omega : p-1 < 2^n))).mp he
  simpa [he'] using List.all_eq_true.mp ht q hm

end
end ResidueAtlas
