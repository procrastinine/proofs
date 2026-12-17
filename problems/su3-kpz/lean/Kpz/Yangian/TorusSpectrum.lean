import Kpz.Yangian.MaximalTorus
import Kpz.ThermalCurrent.VertexRootBlocks

/-!
# Joint adjoint spectrum of a maximal commuting family

The complexified on-site Lie algebra is a sum of joint eigenspaces.
We work with weights as actual vectors so that coincident eigenvalues
of the joint family give one label.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.RootConstruction

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

namespace Torus

variable {C : Torus V r} {w v : Fin r → ℝ} {X Y : One d}

structure Eigen (C : Torus V r) (w : Fin r → ℝ) (X : One d) : Prop where
  mem : X ∈ lieImage V
  eq : ∀ a, adM (C.H a) X = (w a : ℂ) • X

def HasWeight (C : Torus V r) (w : Fin r → ℝ) : Prop := ∃ X, C.Eigen w X ∧ X ≠ 0

lemma eigen_zero_iff : C.Eigen 0 X ↔ X ∈ lieImage V ∧ ∀ a, adM (C.H a) X = 0 := by
  constructor
  · intro h
    exact ⟨h.mem,fun a => by simp [h.eq]⟩
  rintro ⟨hm,hc⟩
  exact ⟨hm,fun a => by simp [hc]⟩

lemma eigen_H (C : Torus V r) (a : Fin r) : C.Eigen 0 (C.H a) :=
  eigen_zero_iff.mpr ⟨C.cartan a,fun i => C.abelian i a⟩

namespace Eigen

lemma adj (h : C.Eigen w X) : C.Eigen (-w) Xᴴ := by
  constructor
  · obtain ⟨v,hv⟩ := h.mem
    exact ⟨_,(V.lc_conjTranspose v).symm.trans (congrArg Matrix.conjTranspose hv)⟩
  intro a
  have he := congrArg Matrix.conjTranspose (h.eq a)
  rw [ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,C.herm,
    conjTranspose_smul,Complex.star_def,Complex.conj_ofReal] at he
  rw [ad_apply,Pi.neg_apply,Complex.ofReal_neg,neg_smul,← he,neg_sub]

lemma scale (h : C.Eigen w X) (z : ℂ) : C.Eigen w (z • X) :=
  ⟨(lieImage V).smul_mem _ h.mem,fun a => by rw [map_smul,h.eq,smul_comm]⟩

lemma sub (h : C.Eigen w X) (k : C.Eigen w Y) : C.Eigen w (X-Y) :=
  ⟨(lieImage V).sub_mem h.mem k.mem,fun a => by rw [map_sub,h.eq,k.eq,smul_sub]⟩

lemma bracket (h : C.Eigen w X) (k : C.Eigen v Y) : C.Eigen (w+v) (adM X Y) := by
  refine ⟨lieImage_ad h.mem k.mem,fun a => ?_⟩
  rw [← sub_add_cancel (adM (C.H a) (adM X Y)) (adM X (adM (C.H a) Y)),
    ← ad_bracket, h.eq, k.eq, ad_smul_left, map_smul, Pi.add_apply,
    Complex.ofReal_add, add_smul]

lemma orth (h : C.Eigen w X) (k : C.Eigen v Y) (hn : w ≠ v) : ntr (Xᴴ * Y) = 0 := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  have he := ntr_ad (C.H a) Xᴴ Y
  rw [h.adj.eq,k.eq,smul_mul_assoc,mul_smul_comm,ntr_smul,ntr_smul,Pi.neg_apply,
    Complex.ofReal_neg,neg_mul,neg_inj] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left (by exact_mod_cast ha)

lemma unique (h : C.Eigen w X) (k : C.Eigen v X) (hx : X ≠ 0) : w = v := by
  funext a
  exact Complex.ofReal_injective (smul_left_injective ℂ hx ((h.eq a).symm.trans (k.eq a)))

end Eigen

lemma decomposition (C : Torus V r) (hV : V.cT ≠ 0) :
    ∃ (J : Type) (_ : Fintype J) (ω : J → Fin r → ℝ),
      ∀ X ∈ lieImage V, ∃ Z : J → One d, (∀ j, C.Eigen (ω j) (Z j)) ∧ X = ∑ j, Z j := by
  let T := fun a => adH G (C.u a)
  have ht (a : Fin r) : (T a)ᴴ = T a := adH_herm _ _
  have hc (a b : Fin r) : Commute (T a) (T b) := by
    apply Matrix.ext_iff_mulVec.mpr
    intro z
    apply V.lc_injective hV
    rw [← mulVec_mulVec,← mulVec_mulVec]
    unfold T
    rw [← V.comm_act_lc,← V.comm_act_lc,← V.comm_act_lc,← V.comm_act_lc]
    exact ad_comm (sub_eq_zero.mp (C.abelian a b)) _
  obtain ⟨J,_,P,hp,_,hs⟩ := Kpz.ThermalCurrent.Reduction.decompose T ht
  have eigen (j : J) (a : Fin r) : ∃ z : ℝ, T a * P j = (z:ℂ) • P j := by
    obtain ⟨z,hz⟩ := (hp j).scalar (T a * P j)
      (by rw [← Matrix.mul_assoc,((hp j).inv a).eq,Matrix.mul_assoc,(hp j).idem])
      (by rw [Matrix.mul_assoc,(hp j).idem])
      (fun b => (hc a b).mul_left ((hp j).inv b))
    have he := congrArg Matrix.conjTranspose hz
    rw [conjTranspose_mul,(hp j).herm,ht,((hp j).inv a).eq,hz,
      conjTranspose_smul,(hp j).herm] at he
    have hh := smul_left_injective ℂ (hp j).nonzero he
    refine ⟨z.re,hz.trans ?_⟩
    rw [Complex.re_eq_add_conj,← Complex.star_def,← hh]
    congr 1
    ring
  choose ω hω using eigen
  refine ⟨J,inferInstance,ω,?_⟩
  rintro _ ⟨z,rfl⟩
  refine ⟨fun j => V.lc (P j *ᵥ z),fun j => ⟨⟨_,rfl⟩,fun a => ?_⟩,?_⟩
  · rw [ad_apply,H,V.comm_act_lc,mulVec_mulVec,show adH G (C.u a) * P j = _ from hω j a,smul_mulVec,map_smul]
  rw [← map_sum, ← sum_mulVec, hs, one_mulVec]

lemma finite (C : Torus V r) (hV : V.cT ≠ 0) : Set.Finite {w | C.HasWeight w} := by
  obtain ⟨J,_,ω,hω⟩ := C.decomposition hV
  refine (Set.finite_range ω).subset ?_
  rintro w ⟨X,hx,hn⟩
  obtain ⟨Z,hz,he⟩ := hω X hx.mem
  by_contra hm
  have h : ntr (Xᴴ * X) = 0 := by
    calc
      _ = ntr (Xᴴ * ∑ j, Z j) := congrArg (fun Y => ntr (Xᴴ * Y)) he
      _ = _ := by
        rw [Finset.mul_sum,ntr_sum]
        exact Finset.sum_eq_zero fun j _ => hx.orth (hz j) fun e => hm ⟨j,e.symm⟩
  exact hn (eq_zero_of_re_ntr_conjTranspose_mul_self _ (by rw [h]; rfl))

structure Chamber (C : Torus V r) where
  cpos : 0 < V.cT
  u : Fin r → ℝ
  regular : ∀ w, C.HasWeight w → w ≠ 0 → u ⬝ᵥ w ≠ 0

lemma chamber (C : Torus V r) (hV : 0 < V.cT) : Nonempty C.Chamber := by
  let S := {w | C.HasWeight w ∧ w ≠ 0}
  have hf : S.Finite := (C.finite hV.ne').subset (fun _ h => h.1)
  let := hf.fintype
  let F : S → Module.Dual ℝ (Fin r → ℝ) := fun w =>
    { toFun := fun u => u ⬝ᵥ w.val
      map_add' := fun x y => add_dotProduct x y _
      map_smul' := fun t x => smul_dotProduct t x _ }
  obtain ⟨u,hu⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists F
    (fun w => ⟨w.val,mt (dotProduct_self_eq_zero (v:=w.val)).mp w.prop.2⟩)
  exact ⟨⟨hV,u,fun w hw hn => hu ⟨w,hw,hn⟩⟩⟩

namespace Chamber

variable (D : C.Chamber)

def Positive := {w : Fin r → ℝ // C.HasWeight w ∧ 0 < D.u ⬝ᵥ w}

instance : Fintype D.Positive :=
  ((C.finite D.cpos.ne').subset (show {w | C.HasWeight w ∧ 0 < D.u ⬝ᵥ w} ⊆ _
    from fun _ h => h.1)).fintype

lemma nonzero (i : D.Positive) : i.val ≠ 0 := by
  have h := i.prop.2
  intro e
  rw [e,dotProduct_zero] at h
  exact lt_irrefl _ h

lemma negWeight (hw : C.HasWeight w) : C.HasWeight (-w) := by
  obtain ⟨X,hx,hn⟩ := hw
  exact ⟨Xᴴ,hx.adj,by simpa⟩

lemma signs (hw : C.HasWeight w) (hn : w ≠ 0) :
    (∃ i : D.Positive, w = i.val) ∨ (∃ i : D.Positive, w = -i.val) := by
  rcases (D.regular w hw hn).lt_or_gt with h|h
  · right
    exact ⟨⟨-w,negWeight hw,by rwa [dotProduct_neg,neg_pos]⟩,(neg_neg _).symm⟩
  exact Or.inl ⟨⟨w,hw,h⟩,rfl⟩

end Chamber

end Torus
end Kpz.Yangian.RootConstruction

