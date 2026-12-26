import Kpz.YangianCorrected.LevelModule

/-!
# The doublet series on an irreducible module

An operator commuting with an irreducible module is a number, so the
construction of the doublet applies in any basis. The first two coefficients
of the resulting series generate the spin and the level-one vector. Hence no
proper subspace is invariant under all the coefficients, and the highest
weight has multiplicity one.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix Module
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The relations restrict to a submodule. -/
theorem Level.pull {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {S J : Triple (Module.End ℂ V)} {S' J' : Triple (Module.End ℂ W)} (h : Level S J)
    {f : W →ₗ[ℂ] V} (hf : Function.Injective f) (hs : ∀ i x, f (S' i x) = S i (f x))
    (hj : ∀ i x, f (J' i x) = J i (f x)) : Level S' J' := by
  have hc {q j k : Triple (Module.End ℂ V)} {q' j' k' : Triple (Module.End ℂ W)}
      (h : Coefficients q j k) (h₁ : ∀ i x, f (q' i x) = q i (f x)) (h₂ : ∀ i x, f (j' i x) = j i (f x))
      (h₃ : ∀ i x, f (k' i x) = k i (f x)) : Coefficients q' j' k' := by
    have hx {X Y : Module.End ℂ V} (he : X = Y) (x : W) : X (f x) = Y (f x) := by rw [he]
    constructor <;> refine LinearMap.ext fun x => hf ?_
    · simpa [Ring.lie_def,h₁,h₂,h₃] using hx h.ee x
    · simpa [Ring.lie_def,h₁,h₂,h₃] using hx h.ef x
    · simpa [Ring.lie_def,h₁,h₂,h₃,two_mul] using hx h.eh x
    · simpa [Ring.lie_def,h₁,h₂,h₃] using hx h.fe x
    · simpa [Ring.lie_def,h₁,h₂,h₃] using hx h.ff x
    · simpa [Ring.lie_def,h₁,h₂,h₃,two_mul] using hx h.fh x
    · simpa [Ring.lie_def,h₁,h₂,h₃,two_mul] using hx h.he x
    · simpa [Ring.lie_def,h₁,h₂,h₃,two_mul] using hx h.hf x
    · simpa [Ring.lie_def,h₁,h₂,h₃] using hx h.hh x
  refine ⟨hc h.spin hs hs hs,hc h.vector hs hj hj,LinearMap.ext fun x => hf ?_⟩
  have := congrArg (fun X : Module.End ℂ V => X (f x)) h.serre
  have h4 (Y : Module.End ℂ V) : (4:Module.End ℂ V)*Y = Y+Y+Y+Y := by noncomm_ring
  have h4' (Y : Module.End ℂ W) : (4:Module.End ℂ W)*Y = Y+Y+Y+Y := by noncomm_ring
  simpa [residual,Ring.lie_def,h4,h4',hs,hj] using this

namespace LevelModule
variable (E : LevelModule)

/-- Subspaces preserved by the spin and by the level-one vector. -/
structure Stable (W : Submodule ℂ E.V) : Prop where
  spin : ∀ i, ∀ x ∈ W, E.S i x ∈ W
  level : ∀ i, ∀ x ∈ W, E.J i x ∈ W

variable {E} in
/-- A stable subspace as a module. -/
def sub {W : Submodule ℂ E.V} (h : E.Stable W) : LevelModule where
  V := W
  S i := (E.S i).restrict (h.spin i)
  J i := (E.J i).restrict (h.level i)
  level := E.level.pull (f:=W.subtype) W.injective_subtype (fun _ _ => rfl) (fun _ _ => rfl)

variable {E} in
def inclusion {W : Submodule ℂ E.V} (h : E.Stable W) : Hom (sub h) E where
  map := W.subtype
  spin _ _ := rfl
  level _ _ := rfl

/-- A nonzero module without proper stable subspaces. -/
structure Irreducible : Prop where
  nontrivial : Nontrivial E.V
  only : ∀ W, E.Stable W → W = ⊥ ∨ W = ⊤

variable {E}

theorem Hom.stable_range {F : LevelModule} (f : Hom F E) : E.Stable (LinearMap.range f.map) where
  spin i := by rintro _ ⟨x,rfl⟩; exact ⟨F.S i x,f.spin i x⟩
  level i := by rintro _ ⟨x,rfl⟩; exact ⟨F.J i x,f.level i x⟩

/-- A nonzero homomorphism onto an irreducible module is surjective. -/
theorem Irreducible.surjective {F : LevelModule} (hE : E.Irreducible) (f : Hom F E) (hf : f.map ≠ 0) :
    Function.Surjective f.map :=
  LinearMap.range_eq_top.mp ((hE.only _ f.stable_range).resolve_left
    fun h => hf (LinearMap.range_eq_bot.mp h))

/-- Every nonzero stable subspace contains an irreducible submodule. -/
theorem exists_irreducible {W : Submodule ℂ E.V} (hW : E.Stable W) (h₀ : W ≠ ⊥) :
    ∃ U, ∃ hU : E.Stable U, U ≤ W ∧ (sub hU).Irreducible := by
  obtain ⟨U,⟨hU,hs,hl⟩,hm⟩ := WellFounded.has_min (wellFounded_lt (α:=Submodule ℂ E.V))
    {U | U ≠ ⊥ ∧ E.Stable U ∧ U ≤ W} ⟨W,h₀,hW,le_rfl⟩
  refine ⟨U,hs,hl,Submodule.nontrivial_iff_ne_bot.mpr hU,fun Y hY => ?_⟩
  by_cases hb : Submodule.map U.subtype Y = ⊥
  · left
    exact Submodule.map_injective_of_injective U.injective_subtype (hb.trans (Submodule.map_bot _).symm)
  · right
    have hle : Submodule.map U.subtype Y ≤ U := Submodule.map_subtype_le U Y
    have ht : E.Stable (Submodule.map U.subtype Y) :=
      ⟨fun i => by rintro _ ⟨y,hy,rfl⟩; exact ⟨_,hY.spin i y hy,rfl⟩,
        fun i => by rintro _ ⟨y,hy,rfl⟩; exact ⟨_,hY.level i y hy,rfl⟩⟩
    have he := (hle.lt_or_eq).resolve_left (hm _ ⟨hb,ht,hle.trans hl⟩)
    exact Submodule.map_injective_of_injective U.injective_subtype
      (he.trans (Submodule.map_subtype_top U).symm)

/-- An operator commuting with an irreducible module is a number. -/
theorem Irreducible.scalar (hE : E.Irreducible) {d : Module.End ℂ E.V} (hs : ∀ i, ⁅E.S i,d⁆ = 0)
    (hj : ∀ i, ⁅E.J i,d⁆ = 0) : ∃ a : ℂ, d = a • 1 := by
  have := hE.nontrivial
  obtain ⟨a,ha⟩ := Module.End.exists_eigenvalue d
  have hc {X : Module.End ℂ E.V} (h : ⁅X,d⁆ = 0) {x} (hx : x ∈ d.eigenspace a) :
      X x ∈ d.eigenspace a := by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have := congrArg (fun Y : Module.End ℂ E.V => Y x) (sub_eq_zero.mp h : X*d=d*X)
    simp only [mul_apply_eq_comp,hx,map_smul] at this
    exact this.symm
  have ht := (hE.only (d.eigenspace a) ⟨fun i x => hc (hs i),fun i x => hc (hj i)⟩).resolve_left ha
  refine ⟨a,LinearMap.ext fun x => ?_⟩
  have hx : x ∈ d.eigenspace a := ht ▸ Submodule.mem_top
  simpa using Module.End.mem_eigenspace_iff.mp hx

/-- The doublet series of an irreducible module. -/
theorem Irreducible.exists_series (hE : E.Irreducible) : ∃ M, Solution E.S E.J M := by
  classical
  let b := Module.finBasis ℂ E.V
  let φ : Module.End ℂ E.V ≃ₐ[ℂ] Matrix _ _ ℂ := LinearMap.toMatrixAlgEquiv b
  have hl := E.level.map φ.toAlgHom
  have hc : Closed (φ.toAlgHom ∘ E.S) (φ.toAlgHom ∘ E.J) := by
    intro d hs hj
    have hp {X : Module.End ℂ E.V} (h : ⁅φ X,d⁆ = 0) : ⁅X,φ.symm d⁆ = 0 := by
      apply φ.injective
      rw [Ring.lie_def] at h ⊢
      simpa using h
    obtain ⟨a,ha⟩ := hE.scalar (fun i => hp (hs i)) (fun i => hp (hj i))
    have hd : d = a • 1 := by
      have := congrArg φ ha
      simpa using this
    rw [hd]
    constructor <;> intro i <;> simp [Ring.lie_def]
  have hm := (solution hl.spin hl.vector hc hl.serre).map φ.symm.toAlgHom
  have he (q : Triple (Module.End ℂ E.V)) : φ.symm.toAlgHom ∘ (φ.toAlgHom ∘ q) = q := by
    funext i
    simp
  rw [he,he] at hm
  exact ⟨_,hm⟩

end LevelModule

section Generate
variable {A : Type*} [Ring A] [Algebra ℂ A] {S J : Triple A} {M : ℕ → Block A}

private theorem halve {x y : A} (h : x+x = y+y) : x = y := by
  have := congrArg (fun z => (2:ℂ)⁻¹ • z) h
  simpa only [← two_smul ℂ,smul_smul,inv_mul_cancel₀ (two_ne_zero (α:=ℂ)),one_smul] using this

/-- The first coefficient contains the spin. -/
theorem Solution.first_coefficient (hm : Solution S J M) :
    M 1 0 1 = -(S f+S f) ∧ M 1 1 0 = -(S e+S e) ∧ M 1 1 1 - M 1 0 0 = S h+S h := by
  have he (i) := congrFun (hm.intertwines 1) i
  simp only [error,solved,applyPair,lag,hm.base,Pi.add_apply,Pi.zero_apply,mul_one,one_mul] at he
  have h₁ := congrFun (congrFun (he h) 0) 1
  have h₂ := congrFun (congrFun (he h) 1) 0
  have h₃ := congrFun (congrFun (he e) 0) 1
  simp [T,plus,minus,twist,lift,scalar,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,two_mul] at h₁ h₂ h₃
  refine ⟨halve ?_,halve ?_,?_⟩
  · linear_combination (norm := noncomm_ring) h₁
  · linear_combination (norm := noncomm_ring) -h₂
  · linear_combination (norm := noncomm_ring) h₃

/-- The second coefficient contains the level-one vector. -/
theorem Solution.second_coefficient (hj : Covariant S J) (hm : Solution S J M) :
    J f+J f = -(M 2 0 1 + S f*M 1 1 1 + M 1 0 0*S f) ∧
      J e+J e = -(M 2 1 0 + S e*M 1 0 0 + M 1 1 1*S e) := by
  obtain ⟨hf,he',_⟩ := hm.first_coefficient
  have he (i) := congrFun (hm.intertwines 2) i
  simp only [error,solved,applyPair,lag,Pi.add_apply,Pi.zero_apply] at he
  have h₁ := congrFun (congrFun (he h) 0) 1
  have h₂ := congrFun (congrFun (he h) 1) 0
  simp [T,plus,minus,twist,lift,scalar,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,two_mul,hf,he'] at h₁ h₂
  have k₁ := hj.fh
  have k₂ := hj.eh
  rw [Ring.lie_def,two_mul] at k₁ k₂
  constructor
  · refine halve ?_
    linear_combination (norm := noncomm_ring) h₁ - 2*k₁
  · refine halve ?_
    linear_combination (norm := noncomm_ring) -h₂ + 2*k₂

end Generate

namespace LevelModule
variable {E : LevelModule} {M : ℕ → Block (Module.End ℂ E.V)}

private theorem half_mem {W : Submodule ℂ E.V} {x : E.V} (h : x+x ∈ W) : x ∈ W := by
  have := W.smul_mem (2:ℂ)⁻¹ h
  rwa [← two_smul ℂ,smul_smul,inv_mul_cancel₀ (two_ne_zero (α:=ℂ)),one_smul] at this

/-- The coefficients of an irreducible module have no invariant subspace. -/
theorem Irreducible.simple (hE : E.Irreducible) (hm : Solution E.S E.J M) : Simple M := by
  intro W hW
  obtain ⟨h₁,h₂,h₃⟩ := hm.first_coefficient
  obtain ⟨k₁,k₂⟩ := hm.second_coefficient E.level.vector
  have hp {X Y : Module.End ℂ E.V} (h : X = Y) (x : E.V) : X x = Y x := by rw [h]
  have hf (x) (hx : x ∈ W) : E.S f x ∈ W := by
    refine half_mem ?_
    have := hp h₁ x
    simp only [LinearMap.neg_apply,LinearMap.add_apply] at this
    rw [← neg_eq_iff_eq_neg.mpr this]
    exact W.neg_mem (hW _ _ _ x hx)
  have he (x) (hx : x ∈ W) : E.S e x ∈ W := by
    refine half_mem ?_
    have := hp h₂ x
    simp only [LinearMap.neg_apply,LinearMap.add_apply] at this
    rw [← neg_eq_iff_eq_neg.mpr this]
    exact W.neg_mem (hW _ _ _ x hx)
  have hh (x) (hx : x ∈ W) : E.S h x ∈ W := by
    refine half_mem ?_
    have := hp h₃ x
    simp only [LinearMap.sub_apply,LinearMap.add_apply] at this
    rw [← this]
    exact W.sub_mem (hW _ _ _ x hx) (hW _ _ _ x hx)
  have jf (x) (hx : x ∈ W) : E.J f x ∈ W := by
    refine half_mem ?_
    have := hp k₁ x
    simp only [LinearMap.neg_apply,LinearMap.add_apply,mul_apply_eq_comp] at this
    rw [this]
    exact W.neg_mem (W.add_mem (W.add_mem (hW _ _ _ x hx) (hf _ (hW _ _ _ x hx))) (hW _ _ _ _ (hf x hx)))
  have je (x) (hx : x ∈ W) : E.J e x ∈ W := by
    refine half_mem ?_
    have := hp k₂ x
    simp only [LinearMap.neg_apply,LinearMap.add_apply,mul_apply_eq_comp] at this
    rw [this]
    exact W.neg_mem (W.add_mem (W.add_mem (hW _ _ _ x hx) (he _ (hW _ _ _ x hx))) (hW _ _ _ _ (he x hx)))
  have jh (x) (hx : x ∈ W) : E.J h x ∈ W := by
    have := hp E.level.vector.ef x
    simp only [Ring.lie_def,LinearMap.sub_apply,mul_apply_eq_comp] at this
    rw [← this]
    exact W.sub_mem (he _ (jf x hx)) (jf _ (he x hx))
  refine hE.only W ⟨fun i x hx => ?_,fun i x hx => ?_⟩
  · cases i
    exacts [he x hx,hf x hx,hh x hx]
  · cases i
    exacts [je x hx,jf x hx,jh x hx]

/-- The weights shift by two under the off-diagonal coefficients. -/
theorem weighted (hm : Solution E.S E.J M) : Weighted (E.S h) M := by
  have hi (n) := hm.invariant n h
  have hk (n) (i j) : ((T h * M n - M n * T h : Block (Module.End ℂ E.V)) i j) + (E.S h * M n i j - M n i j * E.S h) = 0 := by
    have := congrFun (congrFun (hi n) i) j
    simp only [Ring.lie_def,total,Pi.add_apply,add_mul,mul_add,lift] at this
    simp only [Matrix.sub_apply,Matrix.add_apply,scalar_mul,mul_scalar,Matrix.zero_apply] at this ⊢
    rw [← this]
    abel
  have hp {X : Module.End ℂ E.V} (h : X = 0) (x : E.V) : X x = 0 := by rw [h]; rfl
  constructor <;> intro n x
  · have := hp (hk n 0 1) x
    simp [T,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at this
    rw [two_smul,← sub_eq_zero,← this]
    abel
  · have := hp (hk n 1 0) x
    simp [T,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at this
    rw [two_smul,← sub_eq_zero,← this]
    abel
  · have := hp (hk n 0 0) x
    simp [T,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at this
    exact sub_eq_zero.mp this
  · have := hp (hk n 1 1) x
    simp [T,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at this
    exact sub_eq_zero.mp this

end LevelModule
end Fundamental
end Kpz.Yangian.Corrected
