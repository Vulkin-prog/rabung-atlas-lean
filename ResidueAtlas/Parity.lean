module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.ZMod.Basic

/-!
# Parity normal form

Here T is the sum of the inclusions of the individual blocks.
The hypothesis on a kernel vector with a zero component says that
each family obtained by omitting one block is independent.
-/

namespace ResidueAtlas
open Module LinearMap
public section

variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- A functional factors through a linear map exactly when it kills its kernel. -/
theorem dual_factor (T : V →ₗ[F] W) (f : V →ₗ[F] F) :
    (∃ h : W →ₗ[F] F, h.comp T = f) ↔ ker T ≤ ker f := by
  constructor
  · rintro ⟨h,rfl⟩ x hx
    rw [mem_ker,comp_apply,mem_ker.mp hx,map_zero]
  intro hl
  let g := (T.ker.liftQ f hl).comp T.quotKerEquivRange.symm.toLinearMap
  obtain ⟨h,hh⟩ := g.exists_extend
  refine ⟨h, LinearMap.ext fun x => ?_⟩
  have he := DFunLike.congr_fun hh ⟨T x,mem_range_self T x⟩
  simpa only [g,comp_apply,Submodule.subtype_apply,LinearEquiv.coe_toLinearMap,
    T.quotKerEquivRange_symm_apply_image,Submodule.mkQ_apply,Submodule.liftQ_apply] using he

/-- Complete a given basis of an embedded e-space by exactly d−e vectors. -/
theorem extend_basis [FiniteDimensional F W] {e d : ℕ} (b : Basis (Fin e) F V)
    (f : V →ₗ[F] W) (hf : Function.Injective f) (hw : finrank F W = d) :
    ∃ B : Basis (Fin e ⊕ Fin (d-e)) F W, ∀ j, B (.inl j) = f (b j) := by
  let e' := LinearEquiv.ofInjective f hf
  obtain ⟨Q,hQ⟩ := Submodule.exists_isCompl (range f)
  have he : finrank F (range f) = e := by
    rw [finrank_eq_card_basis (b.map e'),Fintype.card_fin]
  have hq : finrank F Q = d-e := by
    have := Submodule.finrank_add_eq_of_isCompl hQ
    omega
  let b' := finBasisOfFinrankEq F Q hq
  refine ⟨((b.map e').prod b').map (Submodule.prodEquivOfIsCompl _ _ hQ), fun j => ?_⟩
  simp only [Basis.map_apply,Submodule.coe_prodEquivOfIsCompl',Basis.prod_apply_inl_fst,
    Basis.prod_apply_inl_snd,Submodule.coe_zero,add_zero]
  rfl

theorem dual_axes {e : ℕ} (T : V →ₗ[F] W) (b : Basis (Fin e) F T.ker)
    (f : V →ₗ[F] F) :
    (∃ h : W →ₗ[F] F, h.comp T = f) ↔ ∀ j, f (b j) = 0 := by
  rw [dual_factor]
  constructor
  · exact fun hl j => mem_ker.mp (hl (b j).property)
  intro hj
  have hz : f.comp (ker T).subtype = 0 := b.ext fun j => hj j
  intro x hx
  exact mem_ker.mpr (DFunLike.congr_fun hz ⟨x,hx⟩)

variable {n d e : ℕ} {X : Fin n → Type} [∀ i, AddCommGroup (X i)]
  [∀ i, Module F (X i)] [∀ i, FiniteDimensional F (X i)]

/-- Lemma 10.2. The first e axes in every block are paired by exactly e equations.
The argument applies over an arbitrary field. -/
theorem parity_form (T : (∀ i, X i) →ₗ[F] W) (hd : ∀ i, finrank F (X i) = d)
    (he : finrank F (range T) + e = n*d)
    (hi : ∀ i : Fin n, ∀ x : (∀ j, X j), T x = 0 → x i = 0 → x = 0) :
    ∃ B : ∀ i, Basis (Fin e ⊕ Fin (d-e)) F (X i), ∀ z : ∀ i, X i →ₗ[F] F,
      (∃ h : W →ₗ[F] F, ∀ x, h (T x) = ∑ i, z i (x i)) ↔
      ∀ j : Fin e, ∑ i, z i (B i (.inl j)) = 0 := by
  have hk : finrank F T.ker = e := by
    have h := T.finrank_range_add_finrank_ker
    rw [Module.finrank_pi_fintype] at h
    simp only [hd,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at h
    omega
  let b := finBasisOfFinrankEq F T.ker hk
  let p := fun i : Fin n => (LinearMap.proj i : (∀ j, X j) →ₗ[F] X i).comp T.ker.subtype
  have hinj (i : Fin n) : Function.Injective (p i) := by
    intro x y heq
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hi i
    · rw [map_sub,mem_ker.mp x.property,mem_ker.mp y.property,sub_self]
    change x.val i - y.val i = 0
    exact sub_eq_zero.mpr heq
  choose B hB using fun i => extend_basis b (p i) (hinj i) (hd i)
  refine ⟨B,fun z => ?_⟩
  let f : (∀ j, X j) →ₗ[F] F := ∑ i, (z i).comp (LinearMap.proj i)
  have hf (x : ∀ j, X j) : f x = ∑ i, z i (x i) := by
    simp [f,LinearMap.sum_apply]
  simp only [hB,show ∀ i j, p i (b j) = (b j).val i from fun _ _ => rfl,← hf]
  rw [← dual_axes T b f]
  exact ⟨fun ⟨h,hh⟩ => ⟨h,LinearMap.ext hh⟩,
         fun ⟨h,hh⟩ => ⟨h,fun x => DFunLike.congr_fun hh x⟩⟩

end
end ResidueAtlas
