module

public import ResidueAtlas.Diagonal

/-! # The relation quotient before and after removing common classes

Let R send a vector of formal exponents to its total class. The map π
projects every block separately modulo its internal relations and the
common classes. The map C removes common classes from the target.
-/
namespace ResidueAtlas
open LinearMap
public section

variable {F U V A W : Type} [Field F] [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V] [AddCommGroup A] [Module F A]
  [AddCommGroup W] [Module F W]

/-- Every reduced relation lifts, and two lifts differ exactly by a
relation individually trivial modulo the common classes in all blocks.
The hypothesis on ker C only asks for lifts in ker π. One block suffices. -/
theorem remove_common (R : U →ₗ[F] A) (π : U →ₗ[F] V) (C : A →ₗ[F] W) (T : V →ₗ[F] W)
    (hs : Function.Surjective π) (hc : ∀ x, C (R x) = T (π x))
    (hl : C.ker ≤ π.ker.map R) :
    ∃ f : R.ker →ₗ[F] T.ker, (∀ x, (f x).val = π x.val) ∧
      (∀ x, x ∈ f.ker ↔ π x.val = 0) ∧ Nonempty ((R.ker ⧸ f.ker) ≃ₗ[F] T.ker) := by
  let f : R.ker →ₗ[F] T.ker := π.restrict fun x hx =>
    mem_ker.mpr (by rw [← hc,mem_ker.mp hx,map_zero])
  have hf : Function.Surjective f := by
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := hs y
    have hu : R x ∈ C.ker := mem_ker.mpr ((hc x).trans (mem_ker.mp hy))
    obtain ⟨z,hz,hzx⟩ := hl hu
    refine ⟨⟨x-z,mem_ker.mpr (by rw [map_sub,hzx,sub_self])⟩,Subtype.ext ?_⟩
    change π (x-z) = π x
    rw [map_sub,mem_ker.mp hz,sub_zero]
  exact ⟨f,fun _ => rfl,fun _ => mem_ker.trans Subtype.ext_iff,⟨f.quotKerEquivOfSurjective hf⟩⟩

end
end ResidueAtlas
