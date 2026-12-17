import Kpz.Yangian.TorusNodes
import Kpz.ThermalRegister.CanonicalAdjoint

/-!
# Adjoint cyclicity of a highest root line

Commutator stability of a complex subspace gives an invariant
right ideal in the adjoint representation. Simplicity makes
a nonzero such ideal the entire matrix algebra. In particular,
lowering a highest root vector spans the Lie image.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}


open Kpz.ThermalRegister.Casimir Kpz.ThermalCurrent.Reduction

theorem ideal_full (M : Submodule ℂ (One d))
    (h : ∀ T ∈ lieImage V, ∀ X ∈ M, adM T X ∈ M)
    {X : One d} (hx : X ∈ lieImage V) (hm : X ∈ M) (hn : X ≠ 0) : lieImage V ≤ M := by
  let U : Submodule ℂ (One N) :=
    { carrier := {A | ∀ z : Fin N → ℂ, V.lc (A *ᵥ z) ∈ M}
      zero_mem' := fun z => by rw [zero_mulVec,map_zero]; exact M.zero_mem
      add_mem' := fun {A B} ha hb z => by
        rw [add_mulVec,map_add]; exact M.add_mem (ha z) (hb z)
      smul_mem' := fun t A ha z => by
        rw [smul_mulVec,map_smul]; exact M.smul_mem _ (ha z) }
  have hs : Stable (adjointT G) U := by
    constructor
    · intro b A ha z
      rw [← mulVec_mulVec,adjointT_lc]
      exact h (V.T b) (spin_mem V b) _ (ha z)
    intro A B hb z
    rw [← mulVec_mulVec]
    exact hb _
  have hu : U ≠ ⊥ := by
    obtain ⟨x,rfl⟩ := hx
    let A : One N := Matrix.of fun i _ => x i
    have ha : A ∈ U := by
      intro z
      have he : A *ᵥ z = (∑ i, z i) • x := by
        funext i
        simp only [A,mulVec,dotProduct,of_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [he,map_smul]
      exact M.smul_mem _ hm
    intro e
    rw [e,Submodule.mem_bot] at ha
    have hx' : x = 0 := funext fun i => congrFun (congrFun ha i) i
    exact hn (by rw [hx',map_zero])
  obtain ⟨P,hp,hP⟩ := hs.summand (fun _ => adH_herm _ _) hu
  obtain ⟨z,hz⟩ := adjointT_irred G P fun b => (hP.inv b).eq
  have hne : z ≠ 0 := fun e => hP.nonzero (by rw [hz,e,zero_smul])
  rintro Y ⟨y,rfl⟩
  have hy := hp y
  rw [hz,smul_mulVec,one_mulVec,map_smul] at hy
  exact (M.smul_mem_iff hne).mp hy

namespace Torus.Chamber.Seeds

variable {C : Torus V r} {D : C.Chamber} (B : Seeds D) (θ : D.Positive)

inductive Descendant : One d → Prop where
  | top : Descendant (B.E θ)
  | lower (i : D.Positive) {X : One d} : Descendant X → Descendant (adM (B.E i)ᴴ X)

def below := Submodule.span ℂ {X | B.Descendant θ X}

variable {B θ}

lemma Descendant.below_mem {X : One d} (h : B.Descendant θ X) : X ∈ B.below θ :=
  Submodule.subset_span h

lemma below_lower (i : D.Positive) {X : One d} (h : X ∈ B.below θ) :
    adM (B.E i)ᴴ X ∈ B.below θ := by
  unfold below at h
  induction h using Submodule.span_induction with
  | mem X hx => exact (Descendant.lower i hx (B:=B) (θ:=θ)).below_mem
  | zero => rw [map_zero]; exact (B.below θ).zero_mem
  | add _ _ _ _ hx hy => rw [map_add]; exact (B.below θ).add_mem hx hy
  | smul _ _ _ hx => rw [map_smul]; exact (B.below θ).smul_mem _ hx

def Highest (B : Seeds D) (θ : D.Positive) : Prop := ∀ i, adM (B.E i) (B.E θ) = 0

lemma Highest.first (h : B.Highest θ) {T : One d} (ht : T ∈ lieImage V) :
    adM T (B.E θ) ∈ B.below θ := by
  have hc := Complex.ofReal_ne_zero.mpr D.cpos.ne'
  have hm : B.E θ ∈ B.below θ := Descendant.top.below_mem
  rw [← inv_smul_smul₀ hc (adM T (B.E θ)), ← ad_smul_left, B.reconstruction ht]
  apply (B.below θ).smul_mem
  rw [ad_skew,map_add,neg_add,← ad_skew,← ad_skew,projection,ad_sum_left,ad_sum_left]
  refine (B.below θ).add_mem ((B.below θ).sum_mem fun a _ => ?_)
    ((B.below θ).sum_mem fun i _ => ?_)
  · rw [ad_smul_left,(B.unit θ).eq]
    exact (B.below θ).smul_mem _ ((B.below θ).smul_mem _ hm)
  rw [ad_skew,map_add,neg_add,← ad_skew,← ad_skew,ad_smul_left,ad_smul_left,
    h,smul_zero,zero_add]
  exact (B.below θ).smul_mem _ (below_lower i hm)

lemma Highest.stable (h : B.Highest θ) (T : One d) (ht : T ∈ lieImage V)
    (X : One d) (hx : X ∈ B.below θ) : adM T X ∈ B.below θ := by
  unfold below at hx
  induction hx using Submodule.span_induction with
  | mem X hx =>
    change B.Descendant θ X at hx
    induction hx generalizing T with
    | top => exact h.first ht
    | @lower i X _ ih =>
      rw [← sub_add_cancel (adM T (adM (B.E i)ᴴ X))
        (adM (B.E i)ᴴ (adM T X)),← ad_bracket]
      exact (B.below θ).add_mem (ih _ (lieImage_ad ht (B.unit i).toEigen.adj.mem))
        (below_lower _ (ih T ht))
  | zero => rw [map_zero]; exact (B.below θ).zero_mem
  | add _ _ _ _ hx hy => rw [map_add]; exact (B.below θ).add_mem hx hy
  | smul _ _ _ hx => rw [map_smul]; exact (B.below θ).smul_mem _ hx

theorem Highest.full (h : B.Highest θ) : lieImage V ≤ B.below θ :=
  ideal_full _ h.stable (B.unit θ).mem Descendant.top.below_mem ((B.unit θ).ne_zero D.cpos.ne')

lemma Descendant.weight {X : One d} (h : B.Descendant θ X) :
    ∃ m : D.Node → ℕ, C.Eigen (θ.val - combine m) X := by
  induction h with
  | top =>
    refine ⟨0,?_⟩
    simpa [combine] using (B.unit θ).toEigen
  | lower i hx ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨coeff i + m,?_⟩
    rw [combine_add,coeff_eq,show θ.val - (i.val + combine m) =
      -i.val + (θ.val - combine m) by abel]
    exact (B.unit i).toEigen.adj.bracket hm

theorem Highest.dominates (h : B.Highest θ) (j : D.Positive) : coeff j ≤ coeff θ := by
  by_contra hn
  have hzero (X : One d) (hx : X ∈ B.below θ) : ntr ((B.E j)ᴴ * X) = 0 := by
    unfold below at hx
    induction hx using Submodule.span_induction with
    | mem X hx =>
      obtain ⟨m,hm⟩ := Descendant.weight (show B.Descendant θ X from hx)
      apply (B.unit j).toEigen.orth hm
      intro he
      have hs : coeff θ = coeff j + m := by
        apply D.combine_injective
        rw [combine_add,coeff_eq,coeff_eq,he,sub_add_cancel]
      exact hn (by rw [hs]; exact fun i => Nat.le_add_right _ _)
    | zero => rw [mul_zero,ntr_eq_zero_of_trace _ (trace_zero _ _)]
    | add _ _ _ _ hx hy => rw [mul_add,ntr_add,hx,hy,zero_add]
    | smul _ _ _ hx => rw [mul_smul_comm,ntr_smul,hx,mul_zero]
  have he := hzero _ (h.full (B.unit j).mem)
  rw [(B.unit j).unit] at he
  exact D.cpos.ne' (Complex.ofReal_eq_zero.mp he)

lemma Highest.full_support (h : B.Highest θ) (a : D.Node) : 0 < coeff θ a :=
  lt_of_lt_of_le (by rw [coeff_self]; exact Nat.zero_lt_one) (h.dominates a.val a)

lemma Highest.priority (h : B.Highest θ) (j : D.Positive) (hj : j ≠ θ) :
    D.u ⬝ᵥ j.val < D.u ⬝ᵥ θ.val := by
  have hd := h.dominates j
  obtain ⟨b,hb⟩ : ∃ b, coeff j b < coeff θ b := by
    by_contra! hn
    have he := le_antisymm hd hn
    exact hj (Subtype.ext (by rw [← coeff_eq j, ← coeff_eq θ,he]))
  rw [← coeff_eq j,← coeff_eq θ,combine,combine,dotProduct_sum,dotProduct_sum]
  refine Finset.sum_lt_sum (fun a _ => ?_) ⟨b,mem_univ _,?_⟩
  · rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd a) a.val.prop.2.le
  rw [dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hb) b.val.prop.2

lemma nonempty [NeZero N] (B : Seeds D) : Nonempty D.Positive := by
  by_contra! he
  have hc (X : One d) (hx : X ∈ lieImage V) : C.Eigen 0 X := by
    have hf := B.reconstruction hx
    rw [Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hf
    have hs : C.Eigen 0 (C.projection X) := by
      refine eigen_zero_iff.mpr ⟨C.projection_mem X,fun a => ?_⟩
      simp only [projection,map_sum,map_smul,C.abelian,smul_zero,Finset.sum_const_zero]
    rw [← hf] at hs
    simpa only [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr D.cpos.ne')] using
      hs.scale (V.cT:ℂ)⁻¹
  obtain ⟨z,hz⟩ := V.irred (V.T 0) (fun b => by
    have hb := projection_eq D.cpos.ne' (hc _ (spin_mem V b))
    have hh := (eigen_zero_iff.mp (hc _ (spin_mem V 0))).2
    apply sub_eq_zero.mp
    rw [← ad_apply,ad_skew,← inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr D.cpos.ne')
      (adM (V.T b) (V.T 0)),← ad_smul_left,← hb]
    simp only [projection,ad_sum_left,ad_smul_left,hh,smul_zero,Finset.sum_const_zero,neg_zero])
  have ht := V.trace_orth 0 0
  simp only [↓reduceIte] at ht
  conv_lhs at ht => arg 1; lhs; rw [hz]
  rw [smul_mul_assoc,one_mul,ntr_smul,ntr_eq_zero_of_trace _ (V.trace_T 0),mul_zero] at ht
  exact D.cpos.ne' (Complex.ofReal_eq_zero.mp ht.symm)

theorem highest [NeZero N] (B : Seeds D) : ∃ θ, B.Highest θ := by
  have := B.nonempty
  obtain ⟨θ,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun i : D.Positive => D.u ⬝ᵥ i.val) Finset.univ_nonempty
  refine ⟨θ,fun i => ?_⟩
  by_contra hn
  have he := (B.unit i).toEigen.bracket (B.unit θ).toEigen
  have hp : 0 < D.u ⬝ᵥ (i.val + θ.val) := by
    rw [dotProduct_add]
    exact add_pos i.prop.2 θ.prop.2
  let j : D.Positive := ⟨_,⟨_,he,hn⟩,hp⟩
  have hf : D.u ⬝ᵥ (i.val + θ.val) ≤ D.u ⬝ᵥ θ.val := hm j (mem_univ j)
  rw [dotProduct_add] at hf
  exact (lt_add_of_pos_left _ i.prop.2).not_ge hf

end Torus.Chamber.Seeds

end Kpz.Yangian.RootConstruction

