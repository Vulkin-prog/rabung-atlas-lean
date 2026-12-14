module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.Field

/-!
# Power-residue profiles, local codes and conditional density laws

The independent statement file uses Mathlib only.
-/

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

/-- An interval of N sites with no monochromatic progression of length k. -/
def Free (f : ℕ → α) (k N : ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → a + (k-1)*d < N → ∀ v, ¬∀ i : ℕ, i < k → f (a + i*d) = v

/-- The strict assertion W(r,k) > N, expressed by its finite colouring witness. -/
def Bound (r k N : ℕ) := ∃ f : ℕ → Fin r, Free f k N

/-- No ordinary run of k equal labels in the nonzero block. -/
def Ordinary (C : ZMod p → α) (k : ℕ) : Prop :=
  ∀ a : ℕ, 0 < a → a + (k-1) < p → ∀ v, ¬∀ i : ℕ, i < k → C ((a:ZMod p)+i) = v

/-- The operational boundary test. Index j specifies the missing position. -/
def Boundary (C : ZMod p → α) (k : ℕ) : Prop :=
  ∀ j : ℕ, j < k → ∀ v, ¬∀ i : ℕ, i < k → i ≠ j → C ((i:ZMod p)-j) = v

/-- Both requirements for a valid Rabung certificate. -/
def Pass (C : ZMod p → α) (k : ℕ) := Ordinary C k ∧ Boundary C k

/-- The first b nonzero labels all agree with the first. -/
def Prefix (C : ZMod p → α) (b : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ b → C i = C 1

/-- Field label used to decide equality of power-residue colours. -/
def power (p r : ℕ) (x : ZMod p) := x ^ ((p-1)/r)

/-- M is the maximum ordinary run, L the length of the initial run. -/
def Profile (p r M L : ℕ) :=
  Ordinary (power p r) (M+1) ∧ ¬Ordinary (power p r) M ∧
  Prefix (power p r) L ∧ ¬Prefix (power p r) (L+1)

/-- The atlas threshold for a character with maxima M and L. -/
def level (p r M L : ℕ) :=
  if power p r (-1) = power p r 1 then max (M+1) (2*L+2)
  else max (M+1) (L+2)

/-- Initial average on the sequence of admissible primes, enumerated in order. -/
def empirical (s : ℕ → G) (f : G → ℝ) (N : ℕ) :=
  (∑ i ∈ Finset.range N, f (s i)) / (N:ℝ)

/-- The class-function equidistribution input from Chebotarev. -/
def ClassLimit (s : ℕ → G) :=
  ∀ f : G → ℝ, (∀ a g, f (a*g*a⁻¹) = f g) →
    Tendsto (empirical s f) atTop (𝓝 ((∑ g, f g) / (Fintype.card G:ℝ)))

/-- Conjugation permutes the root events. Individual events need not be central. -/
def Covariant (A : I → Finset G) :=
  ∀ a : G, ∃ e : Equiv.Perm I, ∀ i g, a*g*a⁻¹ ∈ A (e i) ↔ g ∈ A i

/-- Count a prime once if at least one root works. -/
def occurs (A : I → Finset G) (g : G) : ℝ :=
  if g ∈ univ.biUnion A then 1 else 0

/-- Count one pair for each marked root which works. -/
def marked (A : I → Finset G) (g : G) : ℝ :=
  ∑ i, if g ∈ A i then 1 else 0

/-- A position in the quadratic algebraic window. -/
def shift (w : F) (j : ℕ) := w + j

/-- Root condition for the selected quadratic. -/
def Quadratic (w : F) := w^2 + 31*w + 216 = 0

/-- A character word with a specified constant prefix. -/
def Flat (χ : F →*₀ E) (w : F) (m : ℕ) (c : E) :=
  ∀ j : ℕ, j < m → χ (shift w j) = c

/-- The character has exponent dividing r on nonzero arguments. -/
def Exponent (χ : F →*₀ E) (r : ℕ) := ∀ x : F, x ≠ 0 → χ x ^ r = 1

/-- Neutrality on the ten selected sites below eleven. -/
def Ten (χ : F →*₀ E) (w : F) :=
  ∀ j : ℕ, j < 11 → j ≠ 8 → χ (shift w j) = 1

/-- Twelve parity checks in the order of the square identities. -/
def syndrome (x : Fin 53 → ZMod 2) : Fin 12 → ZMod 2 :=
  ![x 22 + x 30 + x 33 + x 37, x 36 + x 37 + x 46 + x 52, x 2 + x 30 + x 38 + x 42, x 2 + x 24 + x 33 + x 44,
    x 27 + x 28 + x 36 + x 45 + x 46 + x 47,
    x 17 + x 24 + x 34 + x 36 + x 37 + x 42,
    x 24 + x 25 + x 34 + x 42 + x 48 + x 51,
    x 9 + x 24 + x 27 + x 28 + x 42 + x 45,
    x 12 + x 25 + x 36 + x 38 + x 48 + x 49,
    x 10 + x 24 + x 36 + x 39 + x 46 + x 49,
    x 0 + x 2 + x 17 + x 30 + x 33 + x 45,
    x 2 + x 27 + x 37 + x 45 + x 46 + x 49]

/-- The actual code of length 53 as a type. -/
abbrev CubicCode := {x : Fin 53 → ZMod 2 // syndrome x = 0}

/-- Additive binary sign on nonzero elements, extended by zero at zero. -/
def BinarySign {F : Type} [Field F] (s : F → ZMod 2) :=
  (∀ a b : F, a ≠ 0 → b ≠ 0 → s (a*b) = s a + s b) ∧ (∀ t, s (t^2) = 0)

/-- Repeat identical coordinates in all conjugate blocks. -/
def diagonal (F V : Type) [Field F] [AddCommGroup V] [Module F V] (n : ℕ) :
    V →ₗ[F] (Fin n → V) := LinearMap.pi fun _ => LinearMap.id

/-- All reduced relations come from diagonal norm relations.
The last clause spells out triviality of the action by permuting blocks. -/
def NormGeneration (T : (Fin n → V) →ₗ[F] W) (e : ℕ) :=
  finrank F T.ker = e ∧
  T.ker = (T.comp (diagonal F V n)).ker.map (diagonal F V n) ∧
  ∀ x : Fin n → V, T x = 0 → ∀ σ : Equiv.Perm (Fin n), x ∘ σ = x

/-- Images of rational integers in an additive quotient of square classes. -/
def RationalClasses (C : ℤ → W) (L : List ℤ) :=
  (∀ a b : ℤ, a ≠ 0 → b ≠ 0 → C (a*b) = C a + C b) ∧
  (∀ a : ℤ, a ≠ 0 → C (a^2) = 0) ∧ ∀ x ∈ L, C x = 0

/-- Signed value of the cubic shifted norm. -/
def norm₃ (j : ℕ) : ℤ := (j:ℤ)^3 + 197*j^2 - 9264*j + 90252

/-- Signed value of the quartic shifted norm. -/
def norm₄ (j : ℕ) : ℤ := (j:ℤ)^4 - 100*j^3 + 3258*j^2 - 34844*j + 26309

/-- The cubic common rational classes. -/
def cubicCommon : List ℤ := [2, 3, 5, 11, 17, 19, 59, 763]

/-- The quartic common rational classes. -/
def quarticCommon : List ℤ := [2, 3, 14]

/-- Necessity and sufficiency of the profile threshold. -/
theorem Results.level_iff [Fact p.Prime] (h : Profile p r M L) (h₂ : 2 ≤ k) (hk : k ≤ p) :
    Pass (power p r) k ↔ level p r M L ≤ k := by sorry

/-- Proposition 2.1, including the endpoint k = p. -/
theorem Results.atlas_bound (hp : p.Prime) (hd : r ∣ p-1)
    (h : Profile p r M L) (hl : level p r M L ≤ k) (hk : k ≤ p) :
    Bound r k ((k-1)*p+1) := by sorry

/-- Lemma 6.1 as a statement about finite presentations and images. -/
theorem Results.sandwich {P H I : Type} [Finite P] (q : P → H) (f : H → I)
    (hq : Function.Surjective q) (hf : Function.Surjective f)
    {U : ℕ} (hP : Nat.card P ≤ U) (hI : Nat.card I = U) :
    Nat.card H = U ∧ Function.Bijective q ∧ Function.Bijective f := by sorry

/-- Proposition 7.1 under class equidistribution and intersection index data. -/
theorem Results.orbit_law {s : ℕ → G} (hl : ClassLimit s) {A : I → Finset G}
    (hA : Covariant A) (D H : Finset I → ℕ)
    (hi : ∀ t : Finset I, ∀ ht : t.Nonempty,
      (t.inf' ht A).card * (D t * H t) = Fintype.card G) :
    Tendsto (empirical s (occurs A)) atTop
      (𝓝 (∑ t : (univ : Finset I).powerset.filter (·.Nonempty),
        (-1 : ℝ)^(t.val.card+1) / ((D t.val : ℝ) * H t.val))) := by sorry

/-- The stabilizer factor in the orbit sum. -/
theorem Results.orbit_coefficient {G : Type} [Group G] [Finite G] {X : Type} [MulAction G X] (x : X) (P : Subgroup G) :
    (Nat.card (orbit G x) : ℝ) / P.index =
      (Nat.card P : ℝ) / Nat.card (stabilizer G x) := by sorry

/-- Theorem 8.1 without a size restriction in the field. -/
theorem Results.propagate (hw : Quadratic w) (hm : χ (-1) = 1) (h : Flat χ w 11 c) :
    c = 1 ∧ χ 2 = 1 ∧ χ 3 = 1 ∧ χ 11 = 1 ∧
    ∃ t : E, t^2 = 1 ∧ ∀ j : ℕ, j < 26 →
      χ (shift w j) = if 11 ≤ j ∧ j ≤ 20 then t else 1 := by sorry

/-- Odd exponents rule out the nontrivial middle phase. -/
theorem Results.odd_propagate (hw : Quadratic w) (hr : Odd r) (he : Exponent χ r)
    (h : Flat χ w 11 c) : Flat χ w 26 1 := by sorry

/-- An odd exponent coprime to five needs only ten prescribed neutral sites. -/
theorem Results.ten_propagate (hw : Quadratic w) (hr : Odd r) (h5 : r.Coprime 5)
    (he : Exponent χ r) (h : Ten χ w) : Flat χ w 26 1 := by sorry

/-- The two 26-site windows overlap in one 32-site window. -/
theorem Results.both_roots (hm : χ (-1) = 1) :
    Flat χ w 26 1 ∧ Flat χ (-31-w) 26 1 ↔ Flat χ w 32 1 := by sorry

/-- An ordinary window needs only p > 79 to avoid wrapping. -/
theorem Results.inside_word {p : ℕ} [Fact p.Prime] (hp : 79 < p)
    {w : ZMod p} (hw : Quadratic w) : 0 < w.val ∧ w.val+31 < p := by sorry

/-- Sharpness at the endpoint for arbitrary roots. -/
theorem Results.endpoint_79 : Nat.Prime 79 ∧ (50 : ZMod 79)^2 + 31*50 + 216 = 0 ∧
    (50 : ZMod 79) + 29 = 0 := by sorry

/-- A prime with the nontrivial phase in the middle. -/
theorem Results.obstruction_98641 :
    Nat.Prime 98641 ∧ (28104:ZMod 98641)^2 + 31*28104 + 216 = 0 ∧
    (-1:ZMod 98641)^49320 = 1 ∧
    ∀ j : ℕ, j < 26 → (28104 + (j:ZMod 98641))^49320 =
      if 11 ≤ j ∧ j ≤ 20 then -1 else 1 := by sorry

/-- The ninth-power witness with all 32 sites decided. -/
theorem Results.ninth_569704789 :
    Nat.Prime 569704789 ∧ (77806457:ZMod 569704789)^2 + 31*77806457 + 216 = 0 ∧
    ∀ j : ℕ, j < 32 → ((77806457+(j:ZMod 569704789)) ^ ((569704789-1)/9:ℕ) = 1 ↔
      j ≠ 26 ∧ j ≠ 29 ∧ j ≠ 30) := by sorry

/-- Every good specialization satisfies all twelve parity equations. -/
theorem Results.root_syndrome {F : Type} [Field F] (s : F → ZMod 2) (hs : BinarySign s)
    (w : F) (hw : w^3+163*w^2+8010*w+121176 = 0)
    (h₃ : (3:F) ≠ 0) (h₅ : (5:F) ≠ 0) (hn : ∀ j : ℕ, j < 53 → w+j ≠ 0) :
    syndrome (fun i => s (w+i.val)) = 0 := by sorry

/-- The length-53 code has exactly two to the forty-first power words. -/
theorem Results.code_size : Nat.card CubicCode = 2^41 := by sorry

/-- Every triple of distinct sites is uniform. -/
theorem Results.uniform_triples (i j k : Fin 53) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : ZMod 2) :
    Nat.card {x : CubicCode // (x.val i,x.val j,x.val k) = (a,b,c)} = 2^38 := by sorry

/-- A specific four-site parity equation holds on the entire code. -/
theorem Results.fourth_obstruction (x : CubicCode) :
    x.val 22 + x.val 30 + x.val 33 + x.val 37 = 0 := by sorry

/-- Either constant segment of length 52 forces its missing endpoint. -/
theorem Results.finish_run (x : CubicCode) (c : ZMod 2)
    (h : (∀ i : Fin 53, i ≠ 0 → x.val i = c) ∨ (∀ i : Fin 53, i ≠ 52 → x.val i = c)) :
    ∀ i : Fin 53, x.val i = c := by sorry

/-- Exactly two constant words are compatible. -/
theorem Results.two_constants :
    Nat.card {x : CubicCode // ∀ j, x.val j = x.val 0} = 2 := by sorry

/-- Ratio of the probabilities of constancy under the two uniform laws. -/
theorem Results.amplification :
    ((Nat.card {x : CubicCode // ∀ j, x.val j = x.val 0} : ℚ) / Nat.card CubicCode) /
      (2 / 2^53) = 4096 := by sorry

/-- Proposition 9.1 after identifying the marked sign quotient with the cubic code.
The subgroup action, restriction map and class limit are arithmetic inputs. -/
theorem Results.cubic_law {s : ℕ → G} (hl : ClassLimit s) {A B : I → Finset G}
    (hA : Covariant A) (hB : Covariant B) (hne : 0 < ∑ i, (A i).card)
    {H : Type} [Group H] (e : H ≃ CubicCode)
    (S : I → Subgroup G) (f : ∀ i, (S i) →* H)
    (hf : ∀ i, Function.Surjective (f i)) (z : CubicCode)
    (ha : ∀ i, (A i).card = Nat.card (S i))
    (hb : ∀ i, (B i).card = Nat.card {g : S i // f i g = e.symm z}) :
    Tendsto (empirical s (marked B) / empirical s (marked A)) atTop (𝓝 (1 / 2^41)) := by sorry

/-- The reduced kernel is the relation quotient, given compatible maps. -/
theorem Results.remove_common {U A : Type} [AddCommGroup U] [Module F U] [AddCommGroup A] [Module F A] (R : U →ₗ[F] A) (π : U →ₗ[F] V) (C : A →ₗ[F] W) (T : V →ₗ[F] W)
    (hs : Function.Surjective π) (hc : ∀ x, C (R x) = T (π x))
    (hl : C.ker ≤ π.ker.map R) :
    ∃ f : R.ker →ₗ[F] T.ker, (∀ x, (f x).val = π x.val) ∧
      (∀ x, x ∈ f.ker ↔ π x.val = 0) ∧ Nonempty ((R.ker ⧸ f.ker) ≃ₗ[F] T.ker) := by sorry

/-- The cubic part of Theorem 10.1 reduced to field and rank inputs. -/
theorem Results.cubic_generation [FiniteDimensional F V] (T : (Fin 3 → V) →ₗ[F] W) (v : Fin 53 → V)
    (hv : span F (Set.range v) = ⊤)
    (C : ℤ → W) (hC : RationalClasses C cubicCommon)
    (hu : ∀ i, T (diagonal F V 3 (v i)) = C (norm₃ i.val))
    (hd : finrank F V ≤ 43) (hT : 113 ≤ finrank F T.range) :
    finrank F V = 43 ∧ NormGeneration T 16 := by sorry

/-- The quartic part of Theorem 10.1 under analogous inputs. -/
theorem Results.quartic_generation [FiniteDimensional F V] (T : (Fin 4 → V) →ₗ[F] W) (v : Fin 52 → V)
    (hv : span F (Set.range v) = ⊤)
    (C : ℤ → W) (hC : RationalClasses C quarticCommon)
    (hu : ∀ i, T (diagonal F V 4 (v i)) = C (norm₄ i.val))
    (hd : finrank F V ≤ 41) (hT : 156 ≤ finrank F T.range) :
    finrank F V = 41 ∧ NormGeneration T 8 := by sorry

/-- Lemma 10.2. The first e axes in every block are paired by exactly e equations.
The argument applies over an arbitrary field. -/
theorem Results.parity_form (T : (∀ i, X i) →ₗ[F] W) (hd : ∀ i, finrank F (X i) = d)
    (he : finrank F (LinearMap.range T) + e = n*d)
    (hi : ∀ i : Fin n, ∀ x : (∀ j, X j), T x = 0 → x i = 0 → x = 0) :
    ∃ B : ∀ i, Basis (Fin e ⊕ Fin (d-e)) F (X i), ∀ z : ∀ i, X i →ₗ[F] F,
      (∃ h : W →ₗ[F] F, ∀ x, h (T x) = ∑ i, z i (x i)) ↔
      ∀ j : Fin e, ∑ i, z i (B i (.inl j)) = 0 := by sorry

/-- The last block has exactly the asserted number of completions. -/
theorem Results.free_bits {X : Type} [AddCommGroup X] [Module (ZMod 2) X]
    (B : Basis (Fin e ⊕ Fin b) (ZMod 2) X) (u : Fin e → ZMod 2) :
    Nat.card {z : X →ₗ[ZMod 2] ZMod 2 // ∀ j : Fin e, z (B (.inl j)) + u j = 0} =
    2 ^ b := by sorry

end
end ResidueAtlas
end
