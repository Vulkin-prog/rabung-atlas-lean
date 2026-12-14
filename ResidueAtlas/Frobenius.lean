module

public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Field
import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The finite-group and limiting steps in the prime-density argument

The Frobenius equidistribution theorem and the Kummer degree inputs are
explicit premises. Only conjugation-invariant functions are averaged.
-/
namespace ResidueAtlas
open Filter Finset
open scoped Topology
noncomputable section
@[expose] public section

variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I]

/-- Initial average on the sequence of admissible primes, enumerated in order. -/
def empirical (s : ℕ → G) (f : G → ℝ) (N : ℕ) :=
  (∑ i ∈ range N, f (s i)) / (N:ℝ)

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

omit [Fintype G] in
theorem occurs_central {A : I → Finset G} (h : Covariant A) (a g : G) :
    occurs A (a*g*a⁻¹) = occurs A g := by
  obtain ⟨e,he⟩ := h a
  have hh : a*g*a⁻¹ ∈ univ.biUnion A ↔ g ∈ univ.biUnion A := by
    simp only [mem_biUnion,mem_univ,true_and]
    exact ⟨fun ⟨i,hi⟩ => ⟨e.symm i,(he _ _).mp (by simpa using hi)⟩,
      fun ⟨i,hi⟩ => ⟨e i,(he _ _).mpr hi⟩⟩
  simp only [occurs,hh]

omit [Fintype G] in
theorem marked_central {A : I → Finset G} (h : Covariant A) (a g : G) :
    marked A (a*g*a⁻¹) = marked A g := by
  obtain ⟨e,he⟩ := h a
  unfold marked
  rw [← Equiv.sum_comp e (fun i => if a*g*a⁻¹ ∈ A i then (1:ℝ) else 0)]
  simp only [he]

omit [Group G] in
theorem event_mass (A : Finset G) :
    (∑ g, if g ∈ A then (1:ℝ) else 0) = A.card := by
  rw [sum_boole]
  congr 2
  ext
  simp

omit [Group G] in
theorem marked_mass (A : I → Finset G) : (∑ g, marked A g) = ∑ i, ((A i).card:ℝ) := by
  unfold marked
  rw [sum_comm]
  exact sum_congr rfl fun i _ => event_mass (A i)

/-- The root-orbit formula for one realization per prime.
Here D denotes the marked root-field degree and H the radical degree. -/
theorem orbit_law {s : ℕ → G} (hl : ClassLimit s) {A : I → Finset G}
    (hA : Covariant A) (D H : Finset I → ℕ)
    (hi : ∀ t : Finset I, ∀ ht : t.Nonempty,
      (t.inf' ht A).card * (D t * H t) = Fintype.card G) :
    Tendsto (empirical s (occurs A)) atTop
      (𝓝 (∑ t : (univ : Finset I).powerset.filter (·.Nonempty),
        (-1 : ℝ)^(t.val.card+1) / ((D t.val : ℝ) * H t.val))) := by
  have h := hl _ (occurs_central hA)
  have he : (∑ g, occurs A g) = ((univ.biUnion A).card:ℝ) := event_mass _
  rw [he] at h
  have hu := congrArg (Int.cast : ℤ → ℝ) (inclusion_exclusion_card_biUnion univ A)
  push_cast at hu
  rw [hu,Finset.sum_div] at h
  convert h using 2
  apply sum_congr rfl
  intro t _
  have hx := hi t.val (mem_filter.mp t.property).2
  have hx' : ((t.val.inf' (mem_filter.mp t.property).2 A).card:ℝ) *
      ((D t.val:ℝ) * H t.val) = Fintype.card G := by exact_mod_cast hx
  have hp : (Fintype.card G:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hn : (D t.val:ℝ) * H t.val ≠ 0 :=
    right_ne_zero_of_mul (ne_of_eq_of_ne hx' hp)
  apply (div_eq_div_iff hn hp).mpr
  rw [mul_assoc,hx']

end
end
end ResidueAtlas
