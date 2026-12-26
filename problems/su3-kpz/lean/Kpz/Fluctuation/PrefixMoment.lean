import Kpz.Fluctuation.Reach
import Kpz.Fluctuation.Difference
import Kpz.ModeExclusion.SpinSixth

/-!
# Recovering a linear spin sum

After division by the scale, a spin sum on a prefix of bounded
rescaled length has bounded fourth moment. Thus one difference
quotient suffices at every sufficiently large scale for any given
accuracy in mean square.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.ModeExclusion.Microscopic.Interval Kpz.Yangian.Periodic
variable {q : Mat (Fin d)}

lemma prefix_charge (h : k ≤ n) (q : Mat (Fin d)) :
    spinSum h q = padStar (show 0 + k ≤ n by simpa) 0 (charge q) := by
  rw [spinSum,padStar_apply,Kpz.Yangian.Periodic.charge,map_sum]
  exact sum_congr rfl fun j _ => (padL_loc (show 0 + k ≤ n by simpa) 0 j _ (by simp) q).symm

def momentBound (q : Mat (Fin d)) :=
  Real.sqrt (|(ntr (q^4)).re| + 3*|((ntr (q^2))^2).re|)

lemma fourth_bound (h : k ≤ n) (hh : qᴴ = q) (ht : ntr q = 0) :
    nrmA ((spinSum h q)^2) ≤ k * momentBound q := by
  have he : ms ((spinSum h q)^2) = (moment q k 4).re := by
    rw [ms,conjTranspose_pow,prefix_adj,hh,← pow_add,prefix_charge,← map_pow,padStar_apply,
      ntr_pad (show 0+k ≤ n by simpa)]
    rfl
  rw [ms_nrmA] at he
  rw [degree_four_general hh ht] at he
  rw [show (k:ℂ)*ntr (q^4)+3*k*(k-1)*(ntr (q^2))^2 =
        ((k:ℝ):ℂ)*ntr (q^4) + ((3*(k:ℝ)*(k-1):ℝ):ℂ)*(ntr (q^2))^2 by push_cast; rfl,
    Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul] at he
  apply le_of_sq_le_sq _ (by unfold momentBound; positivity)
  rw [he,mul_pow,momentBound,Real.sq_sqrt (by positivity)]
  have hk : (k:ℝ) ≤ k^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) k
  have hk' : 0 ≤ 3*(k:ℝ)*(k-1) := by nlinarith
  rw [mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg k) |>.trans
    (mul_le_mul_of_nonneg_right hk (abs_nonneg _))) ?_
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hk').trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _))

lemma linear_size (h : k ≤ n) (hh : qᴴ = q) (ht : ntr q = 0) {t : ℝ}
    (ht' : 0 < t) (N : ℕ) :
    nrmA ((N:ℂ)⁻¹ • spinSum h q -
      ((t:ℂ)*Complex.I)⁻¹ • (wave h q (t/N) - 1)) ≤
      t * ((k:ℝ)/N^2) * momentBound q := by
  have h₁ : (spinSum h q)ᴴ = spinSum h q := by rw [prefix_adj,hh]
  have h₂ : (N:ℂ)⁻¹ • spinSum h q = ((t:ℂ)*Complex.I)⁻¹ •
      (((t/N:ℝ):ℂ) • (Complex.I • spinSum h q)) := by
    rw [smul_smul,smul_smul,Complex.ofReal_div]
    congr 1
    have hn : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht'.ne'
    rw [Complex.ofReal_natCast,div_eq_mul_inv,mul_assoc,mul_right_comm (t:ℂ),← mul_assoc,inv_mul_cancel₀
      (mul_ne_zero hn Complex.I_ne_zero),one_mul]
  have h₃ := mean_linear_error h₁ (show 0 ≤ t/N by positivity)
  rw [h₂,← smul_sub,← neg_sub,size_smul,norm_inv,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht',show ∀ A : ChainOp d n, nrmA (-A) = nrmA A
      from fun A => by rw [← norm_emb 0,emb_neg,norm_neg,norm_emb],wave]
  refine (mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_left
    (fourth_bound h hh ht) (sq_nonneg _))) (by positivity : 0 ≤ t⁻¹)).trans_eq ?_
  rw [div_pow,div_eq_mul_inv,div_eq_mul_inv]
  field_simp


lemma Sized.bounded (h : Sized L) : ∃ b : ℝ, 0 < b ∧ ∀ᶠ N in atTop, scale L N ≤ b := by
  obtain ⟨x,hx⟩ := h
  exact ⟨|x|+1,by positivity,(hx.eventually (gt_mem_nhds
    (show x < |x|+1 by linarith [le_abs_self x]))).mono fun _ h => h.le⟩

lemma reach_hermitian (h : ∀ N, R N ≤ L N) (hR : Sized R)
    (hh : qᴴ = q) (ht : ntr q = 0) :
    Reach (fun N => (N:ℂ)⁻¹ • spinSum (h N) q) := by
  intro ε hε
  obtain ⟨b,hb,hB⟩ := hR.bounded
  have hm : 0 ≤ momentBound q := Real.sqrt_nonneg _
  let t := ε/(b*momentBound q+1)
  have ht' : 0 < t := by unfold t; positivity
  have hsmall : t*b*momentBound q < ε := by
    have he : t*(b*momentBound q+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  have hw := (Basic.spin h hR hh ht t).add (Basic.one.smul (-1))
  simp only [neg_one_smul,← sub_eq_add_neg] at hw
  refine ⟨_,hw.smul ((t:ℂ)*Complex.I)⁻¹,?_⟩
  filter_upwards [hB] with N hN
  exact (linear_size (h N) hh ht ht' N).trans_lt
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN ht'.le) hm).trans_lt hsmall)

lemma reach_linear (h : ∀ N, R N ≤ L N) (hR : Sized R) (ht : ntr q = 0) :
    Reach (fun N => (N:ℂ)⁻¹ • spinSum (h N) q) := by
  have ha := reach_hermitian h hR
    (q:=q+qᴴ) (by rw [conjTranspose_add,conjTranspose_conjTranspose,add_comm])
    (by rw [ntr_add,ntr_conjTranspose,ht,star_zero,add_zero])
  have hb := reach_hermitian h hR (q:=Complex.I • (q-qᴴ))
    (by rw [conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,Complex.star_def,
      Complex.conj_I,neg_smul,← smul_neg,neg_sub])
    (by rw [ntr_smul,ntr_sub,ntr_conjTranspose,ht,star_zero,sub_self,mul_zero])
  refine (((ha.sub (hb.smul Complex.I)).smul (2:ℂ)⁻¹)).congr (Eventually.of_forall fun N => ?_)
  simp only [spinSum,loc_add,loc_sub,loc_smul,sum_add_distrib,sum_sub_distrib,← Finset.smul_sum]
  rw [smul_comm (N:ℂ)⁻¹ Complex.I,← smul_assoc,smul_eq_mul,Complex.I_mul_I]
  module


end Kpz.Fluctuation
