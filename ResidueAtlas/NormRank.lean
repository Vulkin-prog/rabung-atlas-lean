module

public import ResidueAtlas.Diagonal

/-!
# Certifying the norm-rank upper bound by small integer squares

C is the map from nonzero integers to the ambient square-class space
modulo the common rational classes. Its value at zero is unused.
-/
namespace ResidueAtlas
open Module LinearMap Submodule
@[expose] public section

variable {W : Type} [AddCommGroup W]

/-- Images of rational integers in an additive quotient of square classes. -/
def RationalClasses (C : ℤ → W) (L : List ℤ) :=
  (∀ a b : ℤ, a ≠ 0 → b ≠ 0 → C (a*b) = C a + C b) ∧
  (∀ a : ℤ, a ≠ 0 → C (a^2) = 0) ∧ ∀ x ∈ L, C x = 0

/-- An explicit nonzero square identity using factors from a fixed list. -/
def Explains (L : List ℤ) (x : ℤ) :=
  ∃ (l : List ℤ) (t : ℤ), x ≠ 0 ∧ t ≠ 0 ∧ 0 ∉ l ∧
    (∀ y ∈ l, y ∈ L) ∧ x*l.prod = t^2

/-- Signed value of the cubic shifted norm. -/
def norm₃ (j : ℕ) : ℤ := (j:ℤ)^3 + 197*j^2 - 9264*j + 90252

/-- Signed value of the quartic shifted norm. -/
def norm₄ (j : ℕ) : ℤ := (j:ℤ)^4 - 100*j^3 + 3258*j^2 - 34844*j + 26309

variable {F V : Type} [Field F] [Module F W] [AddCommGroup V] [Module F V]
  {C : ℤ → W} {L A : List ℤ}

theorem product_class (hC : RationalClasses C L) (S : Submodule F W) (l : List ℤ)
    (hn : 0 ∉ l) (h : ∀ a ∈ l, C a ∈ S) : C l.prod ∈ S := by
  induction l with
  | nil =>
    have h₁ : C 1 = 0 := by simpa using hC.2.1 1 one_ne_zero
    rw [List.prod_nil,h₁]
    exact S.zero_mem
  | cons a l ih =>
    have he : a ≠ 0 := fun he => hn (by simp [he])
    have hn' : 0 ∉ l := fun hz => hn (List.mem_cons_of_mem _ hz)
    rw [List.prod_cons,hC.1 a l.prod he (List.prod_ne_zero hn')]
    exact S.add_mem (h a (by simp)) (ih hn' fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem square_in_span (F : Type) [Field F] [Module F W]
    (hC : RationalClasses C L) {x : ℤ} (he : Explains (L++A) x) :
    C x ∈ span F (C '' (↑A.toFinset : Set ℤ)) := by
  let S := span F (C '' (↑A.toFinset : Set ℤ))
  obtain ⟨l,t,hx,ht,hn,hs,hq⟩ := he
  have hc : C x = - C l.prod := by
    apply eq_neg_of_add_eq_zero_left
    rw [← hC.1 _ _ hx (List.prod_ne_zero hn),hq,hC.2.1 _ ht]
  rw [hc]
  apply S.neg_mem
  apply product_class hC S l hn
  intro y hy
  rcases List.mem_append.mp (hs _ hy) with hL|hA
  · rw [hC.2.2 y hL]
    exact S.zero_mem
  exact subset_span ⟨y,List.mem_toFinset.mpr hA,rfl⟩

theorem norm_rank {m : ℕ} (u : V →ₗ[F] W) (v : Fin m → V)
    (hv : span F (Set.range v) = ⊤) (N : ℕ → ℤ)
    (hC : RationalClasses C L) (hu : ∀ i, u (v i) = C (N i.val))
    (hA : ∀ i, i < m → Explains (L++A) (N i)) :
    finrank F u.range ≤ A.length := by
  classical
  let S := A.toFinset.image C
  have hle : u.range ≤ span F (↑S : Set W) := by
    rw [LinearMap.range_le_iff_comap,eq_top_iff,← hv,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change u (v i) ∈ span F (↑(A.toFinset.image C) : Set W)
    rw [hu,Finset.coe_image]
    exact square_in_span F hC (hA _ i.isLt)
  apply (Submodule.finrank_mono hle).trans
  apply (finrank_span_le_card _).trans
  rw [show (↑S : Set W).toFinset = S by ext;simp]
  exact (Finset.card_image_le (f := C)).trans A.toFinset_card_le

/-- Even the dimension of a single block can be supplied as an upper bound. -/
theorem one_sided [FiniteDimensional F V] {n d b : ℕ} (hn : 2 ≤ n)
    (T : (Fin n → V) →ₗ[F] W) (hd : finrank F V ≤ d)
    (hT : n*d + b ≤ finrank F (LinearMap.range T) + d)
    (hN : finrank F (LinearMap.range (T.comp (diagonal F V n))) ≤ b) :
    finrank F V = d ∧ NormGeneration T (d-b) := by
  let : NeZero n := ⟨by omega⟩
  have hle := Nat.mul_le_mul_left (n-1) hd
  rw [Nat.sub_mul,one_mul,Nat.sub_mul,one_mul] at hle
  have hv := Nat.le_mul_of_pos_left (finrank F V) (by omega : 0 < n)
  have he := Nat.le_mul_of_pos_left d (by omega : 0 < n)
  have hh := norm_test T rfl (b := b) (by omega) hN
  have heq : finrank F V = d := by
    have := hh.2.1
    have he' := Nat.mul_le_mul_left (n-2) hd
    rw [Nat.sub_mul,Nat.sub_mul] at he'
    have h₁ := Nat.mul_le_mul_right d hn
    have h₂ := Nat.mul_le_mul_right (finrank F V) hn
    omega
  exact ⟨heq,by rw [← heq];exact hh.1⟩

end
end ResidueAtlas
