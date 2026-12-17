import Kpz.YangianRange.Maximal
import Kpz.LaxFamily.SuBasis
import Kpz.LaxFamily.Group

/-!
# Real subspaces of Hermitian generators

For a compact matrix algebra use the real bracket given by the
commutator divided by i. The normalized trace inner product is
invariant under this bracket. This gives an orthogonal splitting
along any real subspace, as well as an adapted basis.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range.Compact

open Kpz.Setting Block

variable {N d m n L r o : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

abbrev Space (d : ℕ) := Submodule ℝ (One d)

def rot (X : One d) : Module.End ℂ (One d) := (-Complex.I) • adM X

variable {X Y Z : One d} {K J : Space d}

lemma rot_apply (X Y : One d) : rot X Y = (-Complex.I) • adM X Y := rfl

lemma rot_herm (hx : Xᴴ = X) (hy : Yᴴ = Y) : (rot X Y)ᴴ = rot X Y := by
  rw [rot_apply,conjTranspose_smul,star_neg,Complex.star_def,Complex.conj_I,
    ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,hx,hy,
    ← neg_sub,smul_neg,neg_neg,neg_smul]

lemma rot_skew (X Y : One d) : rot X Y = -rot Y X := by
  rw [rot_apply,rot_apply,ad_skew,smul_neg]

lemma rot_trace (X Y Z : One d) : ntr (rot X Y * Z) = -ntr (Y * rot X Z) := by
  rw [rot_apply,rot_apply,smul_mul_assoc,mul_smul_comm,ntr_smul,ntr_smul,ntr_ad,mul_neg]

lemma rot_cyclic (X Y Z : One d) : ntr (rot X Y * Z) = ntr (rot Y Z * X) := by
  rw [rot_skew X Y,neg_mul,← ntrL_apply,map_neg,ntrL_apply,rot_trace,neg_neg,ntr_mul_comm]

lemma rot_mul (X Y Z : One d) : rot X (Y*Z) = rot X Y * Z + Y * rot X Z := by
  rw [rot_apply,rot_apply,rot_apply,ad_mul,smul_add,smul_mul_assoc,mul_smul_comm]

lemma rot_jacobi (X Y Z : One d) :
    rot X (rot Y Z) = rot (rot X Y) Z + rot Y (rot X Z) := by
  simp only [rot_apply,ad_smul_left,map_smul]
  rw [ad_derivation X Y Z,smul_add,smul_add]

lemma rot_zero (X Y : One d) : rot X Y = 0 ↔ Commute X Y := by
  rw [rot_apply,smul_eq_zero_iff_right (neg_ne_zero.mpr Complex.I_ne_zero),ad_apply,
    sub_eq_zero]
  rfl

lemma rot_add (X Y Z : One d) : rot (X+Y) Z = rot X Z + rot Y Z := by
  rw [rot_skew,map_add,neg_add,rot_skew Z X,rot_skew Z Y,neg_neg,neg_neg]

lemma rot_sub (X Y Z : One d) : rot (X-Y) Z = rot X Z - rot Y Z := by
  rw [rot_skew,map_sub,neg_sub,rot_skew Z Y,rot_skew Z X,neg_sub_neg]

lemma rot_T (V : Rep G (Fin d)) (a b : Fin N) :
    rot (V.T a) (V.T b) = ∑ i, G.f a b i • V.T i := by
  rw [rot_apply,ad_apply,V.comm,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  simp only [Complex.coe_smul]

structure Algebra (K : Space d) : Prop where
  herm : ∀ X ∈ K, Xᴴ = X
  trace : ∀ X ∈ K, ntr X = 0
  bracket : ∀ X ∈ K, ∀ Y ∈ K, rot X Y ∈ K

def orth (K J : Space d) : Space d where
  carrier := {Y | Y ∈ K ∧ ∀ X ∈ J, ntr (X * Y) = 0}
  zero_mem' := ⟨K.zero_mem,fun _ _ => by rw [mul_zero,ntr_zero]⟩
  add_mem' := fun ⟨hx,ht⟩ ⟨hy,hs⟩ => ⟨K.add_mem hx hy,fun Z hz => by
    rw [mul_add,ntr_add,ht Z hz,hs Z hz,add_zero]⟩
  smul_mem' := fun c _ ⟨hx,ht⟩ => ⟨K.smul_mem c hx,fun Z hz => by
    rw [← Complex.coe_smul,mul_smul_comm,ntr_smul,ht Z hz,mul_zero]⟩

lemma orth_iff : Y ∈ orth K J ↔ Y ∈ K ∧ ∀ X ∈ J, ntr (X * Y) = 0 := Iff.rfl

lemma Algebra.separate [NeZero d] (hk : Algebra K) (hx : X ∈ K) (hj : X ∈ J)
    (ho : X ∈ orth K J) : X = 0 := by
  apply eq_zero_of_re_ntr_conjTranspose_mul_self
  rw [hk.herm _ hx,ho.2 _ hj]
  rfl

lemma Algebra.split (hk : Algebra K) (hj : J ≤ K) (hx : X ∈ K) :
    ∃ Y ∈ J, ∃ Z ∈ orth K J, Y + Z = X := by
  let U := J.comap hermL
  have hh : hermCoord X ∈ U ⊔ Uᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
    exact Submodule.mem_top
  obtain ⟨u,hu,z,hz,h⟩ := Submodule.mem_sup.mp hh
  have he : hermL u + hermL z = X := by
    rw [← map_add,h,hermL_apply,hermOf_hermCoord _ (hk.herm _ hx)]
  refine ⟨hermL u,hu,hermL z,⟨?_,?_⟩,he⟩
  · exact (eq_sub_of_add_eq' he).symm ▸ K.sub_mem hx (hj hu)
  intro Y hy
  have hY : hermOf (hermCoord Y) = Y := hermOf_hermCoord _ (hk.herm _ (hj hy))
  have ht := (U.mem_orthogonal z).mp hz (hermCoord Y) (show hermL (hermCoord Y) ∈ J by
    rwa [hermL_apply,hY])
  rw [← hY,hermL_apply,ntr,trace_hermOf_mul,ht,zero_div,Complex.ofReal_zero,mul_zero]


def metric (d : ℕ) := (d:ℝ)⁻¹ * (1 / 2)

lemma metric_pos (d : ℕ) [NeZero d] : 0 < metric d :=
  mul_pos (inv_pos.mpr (by exact_mod_cast NeZero.pos d)) (by norm_num)

structure Frame (K : Space d) (T : Fin n → One d) : Prop where
  mem : ∀ i, T i ∈ K
  pair : ∀ i j, ntr (T i * T j) = if i=j then (metric d:ℂ) else 0
  span : ∀ X ∈ K, ∃ v : Fin n → ℝ, ∑ i, v i • T i = X

theorem Algebra.frame (hk : Algebra K) :
    ∃ n, ∃ T : Fin n → One d, Frame K T := by
  let U := K.comap hermL
  let e := stdOrthonormalBasis ℝ U
  refine ⟨_,fun i => hermL (e i),fun i => (e i).2,?_,?_⟩
  · intro i j
    rw [hermL_apply,hermL_apply,ntr,Fintype.card_fin,trace_hermOf_mul,← Submodule.coe_inner,
      orthonormal_iff_ite.mp e.orthonormal i j]
    split <;> simp [metric]
  intro X hx
  have hv : hermCoord X ∈ U := by
    change hermL (hermCoord X) ∈ K
    rwa [hermL_apply,hermOf_hermCoord _ (hk.herm _ hx)]
  let v : U := ⟨hermCoord X,hv⟩
  refine ⟨fun i => inner ℝ (e i) v,?_⟩
  have hh := congrArg (fun y : U => hermL y.val) (e.sum_repr' v)
  simpa only [v,Submodule.coe_sum,Submodule.coe_smul,map_sum,map_smul,hermL_apply,
    hermOf_hermCoord _ (hk.herm _ hx)] using hh

end Kpz.Yangian.Range.Compact
