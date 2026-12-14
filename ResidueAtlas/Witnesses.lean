module

public import ResidueAtlas.Primes
public import ResidueAtlas.Ordinary

/-! # Exact witnesses for the order-two obstruction and the order-nine window -/
namespace ResidueAtlas
public section

theorem finite_exponent {p r : ℕ} [Fact p.Prime] (hd : r ∣ p-1)
    (hn : (p-1)/r ≠ 0) : Exponent (powMonoidWithZeroHom (M₀ := ZMod p) hn) r := by
  intro x hx
  rw [powMonoidWithZeroHom_apply,←pow_mul,Nat.div_mul_cancel hd,ZMod.pow_card_sub_one_eq_one hx]

theorem obstruction_98641 :
    Nat.Prime 98641 ∧ (28104:ZMod 98641)^2 + 31*28104 + 216 = 0 ∧
    (-1:ZMod 98641)^49320 = 1 ∧
    ∀ j : ℕ, j < 26 → (28104 + (j:ZMod 98641))^49320 =
      if 11 ≤ j ∧ j ≤ 20 then -1 else 1 := by
  refine ⟨prime_98641,by decide +kernel,by rw [show 49320 = 2*24660 by decide,
    pow_mul,neg_one_sq,one_pow],?_⟩
  have he : ∀ i : Fin 26, mpow 98641 16 (28104+i.val) 49320 =
      if 11 ≤ i.val ∧ i.val ≤ 20 then 98640 else 1 := by decide +kernel
  intro j hj
  rw [show (28104 : ZMod 98641) + j = ((28104+j : ℕ):ZMod 98641) by simp,
    ←mpow_cast _ _ (by decide : 49320 < 2^16),he ⟨j,hj⟩]
  change ((if 11 ≤ j ∧ j ≤ 20 then 98640 else 1 : ℕ) : ZMod 98641) = _
  split <;> decide +kernel

theorem ninth_569704789 :
    Nat.Prime 569704789 ∧ (77806457:ZMod 569704789)^2 + 31*77806457 + 216 = 0 ∧
    ∀ j : ℕ, j < 32 → ((77806457+(j:ZMod 569704789)) ^ ((569704789-1)/9:ℕ) = 1 ↔
      j ≠ 26 ∧ j ≠ 29 ∧ j ≠ 30) := by
  refine ⟨prime_569704789,by decide +kernel,?_⟩
  have he : ∀ i : Fin 32, mpow 569704789 26 (77806457+i.val) 63300532 = 1 ↔
      i.val ≠ 26 ∧ i.val ≠ 29 ∧ i.val ≠ 30 := by decide +kernel
  intro j hj
  rw [show (77806457:ZMod 569704789)+j = ((77806457+j:ℕ):ZMod 569704789) by simp,
    show (569704789-1)/9 = (63300532:ℕ) by decide,
    power_one_test (by decide) (by decide : 63300532 < 2^26)]
  exact he ⟨j,hj⟩

end
end ResidueAtlas
