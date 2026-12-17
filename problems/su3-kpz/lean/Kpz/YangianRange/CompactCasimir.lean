import Kpz.YangianRange.CompactConstants

/-!
# The adjoint Casimir with the induced metric

Represent each adjoint action by its real skew matrix. The negative
sum of their squares is the Gram matrix of the brackets and commutes
with every action. Each eigenspace is an ideal, so simplicity forces
a scalar matrix.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range.Compact

open Kpz.Setting Block

variable {N d m n L r o : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

variable {K : Space d} {T : Fin n → One d}

lemma skew (T : Fin n → One d) (a b c : Fin n) :
    suF T a b c = -suF T a c b := by
  rw [← suF_cyc a b c,suF_anti c b,← suF_cyc a c b]

def gram (T : Fin n → One d) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ b, ∑ e, suF T b i e * suF T b j e

lemma gram_sym (T : Fin n → One d) : (gram T).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,gram,of_apply]
  exact sum_congr rfl fun b _ => sum_congr rfl fun e _ => mul_comm _ _

lemma gram_eq (T : Fin n → One d) :
    gram T = -∑ b, actionMatrix T b * actionMatrix T b := by
  ext i j
  simp only [gram,actionMatrix,of_apply,Matrix.neg_apply,Matrix.sum_apply,Matrix.mul_apply,
    ← Finset.sum_neg_distrib]
  exact sum_congr rfl fun b _ => sum_congr rfl fun e _ =>
    by rw [skew T b e i,neg_mul,neg_neg]

namespace Frame

variable [NeZero d] (h : Frame K T) (hk : Algebra K)
include h hk

lemma matrices (a b : Fin n) :
    actionMatrix T a * actionMatrix T b - actionMatrix T b * actionMatrix T a =
      ∑ i, suF T a b i • actionMatrix T i := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply h.injective
  simp only [Matrix.sub_mulVec,← Matrix.mulVec_mulVec,Matrix.sum_mulVec,Matrix.smul_mulVec,
    map_sub,map_sum,map_smul,← h.action hk]
  rw [rot_jacobi,add_sub_cancel_right,h.generator hk,suEmb_apply,rot_skew,map_sum,
    ← Finset.sum_neg_distrib]
  exact sum_congr rfl fun i _ => by
    rw [map_smul,rot_skew,smul_neg,neg_neg,Complex.coe_smul]

lemma invariant (a : Fin n) : Commute (gram T) (actionMatrix T a) := by
  rw [gram_eq]
  apply Commute.neg_left
  apply Commute.symm
  apply sub_eq_zero.mp
  rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib]
  have e (b : Fin n) :
      actionMatrix T a * (actionMatrix T b * actionMatrix T b) -
      actionMatrix T b * actionMatrix T b * actionMatrix T a =
      (∑ i, suF T a b i • actionMatrix T i) * actionMatrix T b +
      actionMatrix T b * ∑ i, suF T a b i • actionMatrix T i := by
    rw [← h.matrices hk,Matrix.sub_mul,Matrix.mul_sub]
    simp only [mul_assoc]
    abel
  simp only [e,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => suF T a i j • (actionMatrix T j * actionMatrix T i))]
  apply neg_eq_iff_add_eq_zero.mp
  simp only [← Finset.sum_neg_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    by rw [skew T a j i,neg_smul,neg_neg]

lemma scalar (hv : ∀ a, V.T a ∈ K) (i : Fin n) : ∃ c : ℝ, gram T = c • 1 := by
  let D := gram T
  let q := gram_sym T
  let c : ℝ := q.eigenvalues i
  let U := Module.End.eigenspace (Matrix.toLin' D) c
  have hu (x : Fin n → ℝ) : x ∈ U ↔ D *ᵥ x = c • x :=
    Module.End.mem_eigenspace_iff
  have hm : (q.eigenvectorBasis i).ofLp ∈ U :=
    (hu _).mpr (q.mulVec_eigenvectorBasis i)
  have hn : U ≠ ⊥ := by
    intro hz
    rw [hz,Submodule.mem_bot] at hm
    exact q.eigenvectorBasis.orthonormal.ne_zero i (WithLp.ofLp_injective 2 hm)
  have hfull : U = ⊤ := by
    refine (h.simple hk hv U ?_).resolve_left hn
    intro a x hx
    rw [hu,Matrix.mulVec_mulVec,(h.invariant hk a).eq,← Matrix.mulVec_mulVec,
      (hu x).mp hx,Matrix.mulVec_smul]
  exact ⟨c,Matrix.ext_iff_mulVec.mpr fun x => by
    rw [Matrix.smul_mulVec,Matrix.one_mulVec]
    exact (hu x).mp (hfull ▸ Submodule.mem_top)⟩


lemma positive (hv : ∀ a, V.T a ∈ K) (i : Fin n) :
    ∃ c : ℝ, 0 < c ∧ ∀ j k, (∑ b, ∑ e, suF T b j e * suF T b k e) =
      if j=k then c else 0 := by
  obtain ⟨c,hc⟩ := h.scalar hk hv i
  have hd (j k : Fin n) : (∑ b, ∑ e, suF T b j e * suF T b k e) =
      if j=k then c else 0 := by
    change gram T j k = _
    rw [hc,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  refine ⟨c,?_,hd⟩
  by_contra! hneg
  have he (b e : Fin n) : suF T b i e = 0 := by
    have hh := hd i i
    rw [ite_eq_left rfl] at hh
    have h₁ := Finset.single_le_sum (f:=fun b => ∑ e, suF T b i e * suF T b i e)
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (mem_univ b)
    have h₂ := Finset.single_le_sum (f:=fun e => suF T b i e * suF T b i e)
      (fun _ _ => mul_self_nonneg _) (mem_univ e)
    exact eq_zero_of_mul_self_eq_zero (le_antisymm (h₂.trans (h₁.trans (hh.le.trans hneg)))
      (mul_self_nonneg _))
  have hz (b : Fin n) : Commute (T i) (T b) := by
    apply Commute.symm
    rw [← rot_zero,h.generator hk,show suF T b i = 0 from funext (he b),map_zero]
  have ht : T i = 0 := by
    apply hk.central (V:=V) (h.mem i)
    intro a
    obtain ⟨w,hw⟩ := h.range_sum (hv a)
    rw [← hw,suEmb_apply]
    exact Commute.sum_right _ _ _ fun b _ => (hz b).smul_right _
  have hh := h.pair i i
  rw [ht,zero_mul,ntr_zero,ite_eq_left rfl] at hh
  exact (Complex.ofReal_ne_zero.mpr (metric_pos d).ne') hh.symm

end Frame
end Kpz.Yangian.Range.Compact
