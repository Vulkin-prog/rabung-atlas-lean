module

public import ResidueAtlas.FreeBits

/-!
# A one-sided dimension test for norm generation

Apply this after quotienting each block by the common classes and
identifying the blocks by conjugation. T is the map to the combined
class space. Its restriction to the diagonal gives the norm classes.
-/

namespace ResidueAtlas
open Module LinearMap
@[expose] public section

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] {n d b : ℕ}

/-- Repeat identical coordinates in all conjugate blocks. -/
def diagonal (F V : Type) [Field F] [AddCommGroup V] [Module F V] (n : ℕ) :
    V →ₗ[F] (Fin n → V) := LinearMap.pi fun _ => LinearMap.id

/-- All reduced relations come from diagonal norm relations.
The last clause spells out triviality of the action by permuting blocks. -/
def NormGeneration (T : (Fin n → V) →ₗ[F] W) (e : ℕ) :=
  finrank F T.ker = e ∧
  T.ker = (T.comp (diagonal F V n)).ker.map (diagonal F V n) ∧
  ∀ x : Fin n → V, T x = 0 → ∀ σ : Equiv.Perm (Fin n), x ∘ σ = x

variable [FiniteDimensional F V]

/-- Only a lower bound for the total rank and an upper bound for the
norm rank are needed. Both then become exact. -/
theorem norm_test [NeZero n] (T : (Fin n → V) →ₗ[F] W)
    (hd : finrank F V = d)
    (hT : n*d + b ≤ finrank F (range T) + d)
    (hN : finrank F (range (T.comp (diagonal F V n))) ≤ b) :
    NormGeneration T (d-b) ∧ finrank F (range T) + d = n*d + b ∧
    finrank F (range (T.comp (diagonal F V n))) = b := by
  let D := diagonal F V n
  let K := (T.comp D).ker
  have hD : Function.Injective D :=
    fun _ _ he => congrFun he 0
  have hle : K.map D ≤ T.ker := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hx
    exact hv
  have hdim : finrank F (K.map D) = finrank F K := by
    have hu : Function.Injective (D.comp K.subtype) := hD.comp Subtype.val_injective
    rw [← finrank_range_of_inj hu,range_comp,Submodule.range_subtype]
  have h₀ := Submodule.finrank_mono hle
  have h₁ := T.finrank_range_add_finrank_ker
  rw [Module.finrank_pi_fintype] at h₁
  simp only [hd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h₁
  have h₂ : finrank F (range (T.comp D)) + finrank F K = d :=
    (T.comp D).finrank_range_add_finrank_ker.trans hd
  change finrank F (range (T.comp D)) ≤ b at hN
  have hke : K.map D = T.ker := Submodule.eq_of_le_of_finrank_eq hle (by omega)
  refine ⟨⟨by omega,hke.symm,?_⟩,by omega,by change finrank F (range (T.comp D)) = b;omega⟩
  intro x hx σ
  have hm : x ∈ T.ker := hx
  rw [← hke] at hm
  obtain ⟨v,_,rfl⟩ := Submodule.mem_map.mp hm
  rfl

theorem cubic_reduction (T : (Fin 3 → V) →ₗ[F] W) (hd : finrank F V = 43)
    (hT : 113 ≤ finrank F T.range)
    (hN : finrank F (T.comp (diagonal F V 3)).range ≤ 27) :
    NormGeneration T 16 :=
  (norm_test T hd (b := 27) (by omega) hN).1

theorem quartic_reduction (T : (Fin 4 → V) →ₗ[F] W) (hd : finrank F V = 41)
    (hT : 156 ≤ finrank F T.range)
    (hN : finrank F (T.comp (diagonal F V 4)).range ≤ 33) :
    NormGeneration T 8 :=
  (norm_test T hd (b := 33) (by omega) hN).1

end
end ResidueAtlas
