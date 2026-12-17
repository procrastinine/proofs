import Kpz.YangianRange.Canonical

/-!
# Every symmetry in a single Lie image

The real algebra of traceless Hermitian generators commuting with
a density becomes a simple Lie algebra as soon as it contains
a nontrivial irreducible action. Complexification recovers every
traceless infinitesimal symmetry. For a canonical density these are
all symmetries even modulo differences of translates.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range.Compact

open Kpz.Setting Block

variable {N d m n L r o : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

variable {A : Obs d (m+1)}

def onsite (A : Obs d (m+1)) : Space d where
  carrier := {Y | Yᴴ = Y ∧ ntr Y = 0 ∧ Commute A (sumSpin Y (m+1))}
  zero_mem' := by
    refine ⟨conjTranspose_zero,ntr_zero,?_⟩
    simp [sumSpin,loc_zero]
  add_mem' := fun ⟨hx,hx',hc⟩ ⟨hy,hy',hd⟩ => by
    refine ⟨by rw [conjTranspose_add,hx,hy],by rw [ntr_add,hx',hy',add_zero],?_⟩
    simpa only [sumSpin,loc_add,Finset.sum_add_distrib] using hc.add_right hd
  smul_mem' := fun c X ⟨hx,hx',hc⟩ => by
    rw [← Complex.coe_smul]
    refine ⟨by rw [conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,hx],
      by rw [ntr_smul,hx',mul_zero],?_⟩
    simpa only [sumSpin,loc_smul,Finset.smul_sum] using hc.smul_right (c:ℂ)

lemma onsite_alg (A : Obs d (m+1)) : Algebra (onsite A) where
  herm _ h := h.1
  trace _ h := h.2.1
  bracket X hx Y hy := by
    refine ⟨rot_herm hx.1 hy.1,by rw [rot_apply,ntr_smul,ad_apply,ntr_sub,ntr_mul_comm,
      sub_self,mul_zero],?_⟩
    have he : sumSpin (rot X Y) (m+1) =
        (-Complex.I) • adM (sumSpin X (m+1)) (sumSpin Y (m+1)) := by
      change Coproduct.spin d _ ((-Complex.I) • adM X Y) =
        (-Complex.I) • adM (Coproduct.spin d _ X) (Coproduct.spin d _ Y)
      rw [Coproduct.spin_ad,map_smul]
    rw [he,ad_apply]
    exact ((hx.2.2.mul_right hy.2.2).sub_right (hy.2.2.mul_right hx.2.2)).smul_right _

lemma onsite_mem (ha : SpinInvariant V A) (a : Fin N) : V.T a ∈ onsite A :=
  ⟨V.herm a,V.ntr_T a,ha a⟩

lemma Frame.spin (h : Frame (onsite A) V.T) : SpinInvariant V A :=
  fun a => (h.mem a).2.2

lemma Frame.complexify (h : Frame (onsite A) V.T) (hh : Aᴴ = A)
    {Y : One d} (ht : ntr Y = 0) (hy : Commute A (sumSpin Y (m+1))) :
    Y ∈ lieImage V := by
  have hs : Commute A (sumSpin Yᴴ (m+1)) := by
    have he := congrArg Matrix.conjTranspose hy.eq.symm
    simpa only [commute_iff_eq,conjTranspose_mul,hh,sumSpin,conjTranspose_sum,conjTranspose_loc] using he
  have hm : Y + Yᴴ ∈ onsite A := by
    refine ⟨by rw [conjTranspose_add,conjTranspose_conjTranspose,add_comm],
      by rw [ntr_add,ntr_conjTranspose,ht,star_zero,zero_add],?_⟩
    simpa only [sumSpin,loc_add,Finset.sum_add_distrib] using hy.add_right hs
  have hn : Complex.I • (Y-Yᴴ) ∈ onsite A := by
    refine ⟨by rw [conjTranspose_smul,Complex.star_def,Complex.conj_I,conjTranspose_sub,
      conjTranspose_conjTranspose,neg_smul,← smul_neg,neg_sub],
      by rw [ntr_smul,ntr_sub,ntr_conjTranspose,ht,star_zero,sub_zero,mul_zero],?_⟩
    simpa only [sumSpin,loc_smul,loc_sub,smul_sub,Finset.sum_sub_distrib,Finset.smul_sum] using
      (hy.sub_right hs).smul_right Complex.I
  have he := (lieImage V).add_mem (h.include_complex hm)
    ((lieImage V).smul_mem Complex.I⁻¹ (h.include_complex hn))
  rw [inv_smul_smul₀ Complex.I_ne_zero,add_add_sub_cancel,← two_smul ℂ] at he
  exact ((lieImage V).smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp he

lemma Frame.maximal [NeZero d] (h : Frame (onsite A) V.T) (hh : Aᴴ = A) (hc : Canonical A) :
    Maximal V A := fun Y ht hy => h.complexify hh ht ((hc.onsite Y).mp hy)

end Kpz.Yangian.Range.Compact
