module

public import ResidueAtlas.Binary
public import ResidueAtlas.Marked

/-!
# Three-wise independence by separating probes

For binary linear codes containing both constant words, pair separation
is enough. Two probes separating a given coordinate from the other two
produce the three-bit vector 100 after an affine binary combination.
-/
namespace ResidueAtlas
public section

theorem affine_bits : ∀ a b c d e f : ZMod 2, a ≠ b → d ≠ f →
    ∃ m n u : ZMod 2, m*a+n*d+u = 1 ∧ m*b+n*e+u = 0 ∧ m*c+n*f+u = 0 := by
  decide +kernel

theorem constant_code (u : ZMod 2) : (fun _ => u) ∈ parityMap.ker := by
  change syndrome (fun _ => u) = 0
  funext j
  fin_cases j <;> simp [syndrome] <;> grind

/-- Pair separation and constants suffice in any binary subspace. -/
theorem isolate {I : Type} (C : Submodule (ZMod 2) (I → ZMod 2))
    (hc : ∀ u, (fun _ => u) ∈ C)
    (hs : ∀ i j : I, i ≠ j → ∃ x ∈ C, x i ≠ x j)
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) :
    ∃ z ∈ C, z i = 1 ∧ z j = 0 ∧ z k = 0 := by
  obtain ⟨x,hx,hx'⟩ := hs i j hij
  obtain ⟨y,hy,hy'⟩ := hs i k hik
  obtain ⟨m,n,u,hu⟩ := affine_bits (x i) (x j) (x k) (y i) (y j) (y k) hx' hy'
  exact ⟨m • x + n • y + (fun _ => u),C.add_mem (C.add_mem (C.smul_mem m hx)
    (C.smul_mem n hy)) (hc u),hu⟩

theorem separator (i j k : Fin 53) (hij : i ≠ j) (hik : i ≠ k) :
    ∃ z ∈ parityMap.ker, z i = 1 ∧ z j = 0 ∧ z k = 0 := by
  refine isolate _ constant_code ?_ _ _ _ hij hik
  intro a b hab
  obtain ⟨t,ht⟩ := probe_separates a b hab
  exact ⟨probeWord t,probe_valid t,ht⟩

theorem triple_surjective (i j k : Fin 53) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Surjective fun z : parityMap.ker => (z.val i, z.val j, z.val k) := by
  obtain ⟨x,hx,hxi,hxj,hxk⟩ := separator i j k hij hik
  obtain ⟨y,hy,hyj,hyi,hyk⟩ := separator j i k hij.symm hjk
  obtain ⟨z,hz,hzk,hzi,hzj⟩ := separator k i j hik.symm hjk.symm
  rintro ⟨a,b,c⟩
  let C := parityMap.ker
  refine ⟨⟨a • x + b • y + c • z, C.add_mem (C.add_mem (C.smul_mem a hx) (C.smul_mem b hy))
    (C.smul_mem c hz)⟩,?_⟩
  simp [hxi,hxj,hxk,hyi,hyj,hyk,hzi,hzj,hzk]

theorem additive_fibres {G H : Type} [AddGroup G] [AddGroup H] (f : G →+ H)
    (hf : Function.Surjective f) (z : H) :
    Nat.card H * Nat.card {g : G // f g = z} = Nat.card G := by
  obtain ⟨g,rfl⟩ := hf z
  have he : Nat.card {x : G // f x = f g} = Nat.card f.ker := Nat.card_congr (f.fiberEquivKer g)
  rw [he,← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv,
    ← AddSubgroup.index_eq_card,AddSubgroup.index_mul_card]

/-- Every prescribed triple of signs occurs in exactly 2^38 codewords. -/
theorem uniform_triples (i j k : Fin 53) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (a b c : ZMod 2) :
    Nat.card {x : CubicCode // (x.val i,x.val j,x.val k) = (a,b,c)} = 2^38 := by
  let f : parityMap.ker →+ ZMod 2 × ZMod 2 × ZMod 2 :=
    { toFun := fun x => (x.val i,x.val j,x.val k)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hh := additive_fibres f (triple_surjective i j k hij hik hjk) (a,b,c)
  have he : Nat.card parityMap.ker = 2^41 := code_size
  rw [he,Nat.card_prod,Nat.card_prod,Nat.card_zmod] at hh
  change Nat.card {x : parityMap.ker // f x = (a,b,c)} = 2^38
  omega

/-- An exhibited weight-four relation excludes independence of these four sites. -/
theorem fourth_obstruction (x : CubicCode) :
    x.val 22 + x.val 30 + x.val 33 + x.val 37 = 0 :=
  congrFun x.property 0

/-- Exactly two constant words are compatible. -/
theorem two_constants :
    Nat.card {x : CubicCode // ∀ j, x.val j = x.val 0} = 2 := by
  let e : ZMod 2 ≃ {x : CubicCode // ∀ j, x.val j = x.val 0} :=
    { toFun := fun u => ⟨⟨fun _ => u,constant_code u⟩,fun _ => rfl⟩
      invFun := fun x => x.val.val 0
      left_inv := fun _ => rfl
      right_inv := fun x => Subtype.ext (Subtype.ext (funext fun j => (x.property j).symm)) }
  exact (Nat.card_congr e).symm.trans (Nat.card_zmod 2)

end
end ResidueAtlas
