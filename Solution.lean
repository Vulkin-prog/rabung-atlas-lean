module

public import ResidueAtlas

/-! # Proofs of the advertised statements -/

open Module LinearMap Submodule Finset Filter MulAction
open scoped Topology
noncomputable section
namespace ResidueAtlas
@[expose] public section
variable {α F E V W G I : Type} {p r k M L : ℕ}
variable [Field F] [Field E] {χ : F →*₀ E} {w : F} {c : E}
variable [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] {n d b e : ℕ}
variable {X : Fin n → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module F (X i)]
  [∀ i, FiniteDimensional F (X i)]
variable [Group G] [Fintype G] [DecidableEq G] [Fintype I]

/-- Necessity and sufficiency of the profile threshold. -/
theorem Results.level_iff [Fact p.Prime] (h : Profile p r M L) (h₂ : 2 ≤ k) (hk : k ≤ p) :
    Pass (power p r) k ↔ level p r M L ≤ k :=
  ResidueAtlas.level_iff h h₂ hk

/-- Proposition 2.1, including the endpoint k = p. -/
theorem Results.atlas_bound (hp : p.Prime) (hd : r ∣ p-1)
    (h : Profile p r M L) (hl : level p r M L ≤ k) (hk : k ≤ p) :
    Bound r k ((k-1)*p+1) :=
  ResidueAtlas.atlas_bound hp hd h hl hk

/-- Lemma 6.1 as a statement about finite presentations and images. -/
theorem Results.sandwich {P H I : Type} [Finite P] (q : P → H) (f : H → I)
    (hq : Function.Surjective q) (hf : Function.Surjective f)
    {U : ℕ} (hP : Nat.card P ≤ U) (hI : Nat.card I = U) :
    Nat.card H = U ∧ Function.Bijective q ∧ Function.Bijective f :=
  ResidueAtlas.sandwich q f hq hf hP hI

/-- Proposition 7.1 under class equidistribution and intersection index data. -/
theorem Results.orbit_law {s : ℕ → G} (hl : ClassLimit s) {A : I → Finset G}
    (hA : Covariant A) (D H : Finset I → ℕ)
    (hi : ∀ t : Finset I, ∀ ht : t.Nonempty,
      (t.inf' ht A).card * (D t * H t) = Fintype.card G) :
    Tendsto (empirical s (occurs A)) atTop
      (𝓝 (∑ t : (univ : Finset I).powerset.filter (·.Nonempty),
        (-1 : ℝ)^(t.val.card+1) / ((D t.val : ℝ) * H t.val))) :=
  ResidueAtlas.orbit_law hl hA D H hi

/-- The stabilizer factor in the orbit sum. -/
theorem Results.orbit_coefficient {G : Type} [Group G] [Finite G] {X : Type} [MulAction G X] (x : X) (P : Subgroup G) :
    (Nat.card (orbit G x) : ℝ) / P.index =
      (Nat.card P : ℝ) / Nat.card (stabilizer G x) :=
  ResidueAtlas.orbit_coefficient x P

/-- Theorem 8.1 without a size restriction in the field. -/
theorem Results.propagate (hw : Quadratic w) (hm : χ (-1) = 1) (h : Flat χ w 11 c) :
    c = 1 ∧ χ 2 = 1 ∧ χ 3 = 1 ∧ χ 11 = 1 ∧
    ∃ t : E, t^2 = 1 ∧ ∀ j : ℕ, j < 26 →
      χ (shift w j) = if 11 ≤ j ∧ j ≤ 20 then t else 1 :=
  ResidueAtlas.propagate hw hm h

/-- Odd exponents rule out the nontrivial middle phase. -/
theorem Results.odd_propagate (hw : Quadratic w) (hr : Odd r) (he : Exponent χ r)
    (h : Flat χ w 11 c) : Flat χ w 26 1 :=
  ResidueAtlas.odd_propagate hw hr he h

/-- An odd exponent coprime to five needs only ten prescribed neutral sites. -/
theorem Results.ten_propagate (hw : Quadratic w) (hr : Odd r) (h5 : r.Coprime 5)
    (he : Exponent χ r) (h : Ten χ w) : Flat χ w 26 1 :=
  ResidueAtlas.ten_propagate hw hr h5 he h

/-- The two 26-site windows overlap in one 32-site window. -/
theorem Results.both_roots (hm : χ (-1) = 1) :
    Flat χ w 26 1 ∧ Flat χ (-31-w) 26 1 ↔ Flat χ w 32 1 :=
  ResidueAtlas.both_roots hm

/-- An ordinary window needs only p > 79 to avoid wrapping. -/
theorem Results.inside_word {p : ℕ} [Fact p.Prime] (hp : 79 < p)
    {w : ZMod p} (hw : Quadratic w) : 0 < w.val ∧ w.val+31 < p :=
  ResidueAtlas.inside_word hp hw

/-- Sharpness at the endpoint for arbitrary roots. -/
theorem Results.endpoint_79 : Nat.Prime 79 ∧ (50 : ZMod 79)^2 + 31*50 + 216 = 0 ∧
    (50 : ZMod 79) + 29 = 0 :=
  ResidueAtlas.endpoint_79

/-- A prime with the nontrivial phase in the middle. -/
theorem Results.obstruction_98641 :
    Nat.Prime 98641 ∧ (28104:ZMod 98641)^2 + 31*28104 + 216 = 0 ∧
    (-1:ZMod 98641)^49320 = 1 ∧
    ∀ j : ℕ, j < 26 → (28104 + (j:ZMod 98641))^49320 =
      if 11 ≤ j ∧ j ≤ 20 then -1 else 1 :=
  ResidueAtlas.obstruction_98641

/-- The ninth-power witness with all 32 sites decided. -/
theorem Results.ninth_569704789 :
    Nat.Prime 569704789 ∧ (77806457:ZMod 569704789)^2 + 31*77806457 + 216 = 0 ∧
    ∀ j : ℕ, j < 32 → ((77806457+(j:ZMod 569704789)) ^ ((569704789-1)/9:ℕ) = 1 ↔
      j ≠ 26 ∧ j ≠ 29 ∧ j ≠ 30) :=
  ResidueAtlas.ninth_569704789

/-- Every good specialization satisfies all twelve parity equations. -/
theorem Results.root_syndrome {F : Type} [Field F] (s : F → ZMod 2) (hs : BinarySign s)
    (w : F) (hw : w^3+163*w^2+8010*w+121176 = 0)
    (h₃ : (3:F) ≠ 0) (h₅ : (5:F) ≠ 0) (hn : ∀ j : ℕ, j < 53 → w+j ≠ 0) :
    syndrome (fun i => s (w+i.val)) = 0 :=
  ResidueAtlas.root_syndrome s hs w hw h₃ h₅ hn

/-- The length-53 code has exactly two to the forty-first power words. -/
theorem Results.code_size : Nat.card CubicCode = 2^41 :=
  ResidueAtlas.code_size

/-- Every triple of distinct sites is uniform. -/
theorem Results.uniform_triples (i j k : Fin 53) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : ZMod 2) :
    Nat.card {x : CubicCode // (x.val i,x.val j,x.val k) = (a,b,c)} = 2^38 :=
  ResidueAtlas.uniform_triples i j k hij hik hjk a b c

/-- A specific four-site parity equation holds on the entire code. -/
theorem Results.fourth_obstruction (x : CubicCode) :
    x.val 22 + x.val 30 + x.val 33 + x.val 37 = 0 :=
  ResidueAtlas.fourth_obstruction x

/-- Either constant segment of length 52 forces its missing endpoint. -/
theorem Results.finish_run (x : CubicCode) (c : ZMod 2)
    (h : (∀ i : Fin 53, i ≠ 0 → x.val i = c) ∨ (∀ i : Fin 53, i ≠ 52 → x.val i = c)) :
    ∀ i : Fin 53, x.val i = c :=
  ResidueAtlas.finish_run x c h

/-- Exactly two constant words are compatible. -/
theorem Results.two_constants :
    Nat.card {x : CubicCode // ∀ j, x.val j = x.val 0} = 2 :=
  ResidueAtlas.two_constants

/-- Ratio of the probabilities of constancy under the two uniform laws. -/
theorem Results.amplification :
    ((Nat.card {x : CubicCode // ∀ j, x.val j = x.val 0} : ℚ) / Nat.card CubicCode) /
      (2 / 2^53) = 4096 :=
  ResidueAtlas.amplification

/-- Proposition 9.1 after identifying the marked sign quotient with the cubic code.
The subgroup action, restriction map and class limit are arithmetic inputs. -/
theorem Results.cubic_law {s : ℕ → G} (hl : ClassLimit s) {A B : I → Finset G}
    (hA : Covariant A) (hB : Covariant B) (hne : 0 < ∑ i, (A i).card)
    {H : Type} [Group H] (e : H ≃ CubicCode)
    (S : I → Subgroup G) (f : ∀ i, (S i) →* H)
    (hf : ∀ i, Function.Surjective (f i)) (z : CubicCode)
    (ha : ∀ i, (A i).card = Nat.card (S i))
    (hb : ∀ i, (B i).card = Nat.card {g : S i // f i g = e.symm z}) :
    Tendsto (empirical s (marked B) / empirical s (marked A)) atTop (𝓝 (1 / 2^41)) :=
  ResidueAtlas.cubic_law hl hA hB hne e S f hf z ha hb

/-- The reduced kernel is the relation quotient, given compatible maps. -/
theorem Results.remove_common {U A : Type} [AddCommGroup U] [Module F U] [AddCommGroup A] [Module F A] (R : U →ₗ[F] A) (π : U →ₗ[F] V) (C : A →ₗ[F] W) (T : V →ₗ[F] W)
    (hs : Function.Surjective π) (hc : ∀ x, C (R x) = T (π x))
    (hl : C.ker ≤ π.ker.map R) :
    ∃ f : R.ker →ₗ[F] T.ker, (∀ x, (f x).val = π x.val) ∧
      (∀ x, x ∈ f.ker ↔ π x.val = 0) ∧ Nonempty ((R.ker ⧸ f.ker) ≃ₗ[F] T.ker) :=
  ResidueAtlas.remove_common R π C T hs hc hl

/-- The cubic part of Theorem 10.1 reduced to field and rank inputs. -/
theorem Results.cubic_generation [FiniteDimensional F V] (T : (Fin 3 → V) →ₗ[F] W) (v : Fin 53 → V)
    (hv : span F (Set.range v) = ⊤)
    (C : ℤ → W) (hC : RationalClasses C cubicCommon)
    (hu : ∀ i, T (diagonal F V 3 (v i)) = C (norm₃ i.val))
    (hd : finrank F V ≤ 43) (hT : 113 ≤ finrank F T.range) :
    finrank F V = 43 ∧ NormGeneration T 16 :=
  ResidueAtlas.cubic_generation T v hv C hC hu hd hT

/-- The quartic part of Theorem 10.1 under analogous inputs. -/
theorem Results.quartic_generation [FiniteDimensional F V] (T : (Fin 4 → V) →ₗ[F] W) (v : Fin 52 → V)
    (hv : span F (Set.range v) = ⊤)
    (C : ℤ → W) (hC : RationalClasses C quarticCommon)
    (hu : ∀ i, T (diagonal F V 4 (v i)) = C (norm₄ i.val))
    (hd : finrank F V ≤ 41) (hT : 156 ≤ finrank F T.range) :
    finrank F V = 41 ∧ NormGeneration T 8 :=
  ResidueAtlas.quartic_generation T v hv C hC hu hd hT

/-- Lemma 10.2. The first e axes in every block are paired by exactly e equations.
The argument applies over an arbitrary field. -/
theorem Results.parity_form (T : (∀ i, X i) →ₗ[F] W) (hd : ∀ i, finrank F (X i) = d)
    (he : finrank F (LinearMap.range T) + e = n*d)
    (hi : ∀ i : Fin n, ∀ x : (∀ j, X j), T x = 0 → x i = 0 → x = 0) :
    ∃ B : ∀ i, Basis (Fin e ⊕ Fin (d-e)) F (X i), ∀ z : ∀ i, X i →ₗ[F] F,
      (∃ h : W →ₗ[F] F, ∀ x, h (T x) = ∑ i, z i (x i)) ↔
      ∀ j : Fin e, ∑ i, z i (B i (.inl j)) = 0 :=
  ResidueAtlas.parity_form T hd he hi

/-- The last block has exactly the asserted number of completions. -/
theorem Results.free_bits {X : Type} [AddCommGroup X] [Module (ZMod 2) X]
    (B : Basis (Fin e ⊕ Fin b) (ZMod 2) X) (u : Fin e → ZMod 2) :
    Nat.card {z : X →ₗ[ZMod 2] ZMod 2 // ∀ j : Fin e, z (B (.inl j)) + u j = 0} =
    2 ^ b :=
  ResidueAtlas.free_bits B u

end
end ResidueAtlas
end
