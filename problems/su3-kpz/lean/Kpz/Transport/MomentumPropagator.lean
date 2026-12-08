import Kpz.Transport.MomentumGauge
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-! Operator-norm differentiation of the finite-volume propagators. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace Kpz.Transport

open Kpz.Rows Kpz.Setting
variable {d : ℕ} [NeZero d]

private abbrev op (d : ℕ) [NeZero d] := Hs d →L[ℂ] Hs d

private def evol (A : op d) (s : ℝ) : op d := NormedSpace.exp (s • A)

private lemma evol_zero (A : op d) : evol A 0 = 1 := by
  have h : (0:ℝ) • A = 0 := by ext1 v; simp
  rw [evol,h,NormedSpace.exp_zero]

private lemma evol_right (A : op d) (s : ℝ) : HasDerivAt (evol A) (evol A s*A) s :=
  hasDerivAt_exp_smul_const A s

private lemma evol_left (A : op d) (s : ℝ) : HasDerivAt (evol A) (A*evol A s) s :=
  hasDerivAt_exp_smul_const' A s

private lemma evol_reverse (A : op d) (t s : ℝ) :
    HasDerivAt (fun u => evol A (t-u)) (-(evol A (t-s)*A)) s := by
  change HasDerivAt (evol A ∘ fun u : ℝ => t-u) _ s
  convert (evol_right A (t-s)).scomp s ((hasDerivAt_id s).const_sub t) using 1 <;> simp

private lemma real_clm_apply {f : ℝ → op d} {v : ℝ → Hs d} {f' : op d} {v' : Hs d} {s : ℝ}
    (hf : HasDerivAt f f' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun u => f u (v u)) (f' (v s)+f s v') s := by
  let r := ContinuousLinearMap.restrictScalarsL ℂ (Hs d) (Hs d) ℝ ℝ
  exact (r.hasFDerivAt.comp_hasDerivAt s hf).clm_apply hv

private lemma finite_evol (b : ℤ) (L : ℕ) (t : ℝ) :
    UΛ (d:=d) b L t = evol (Complex.I • KΛ b L) t := by
  apply wordEntry_ext; intro u w
  have hv := mem_Loc_of_mem (ew_mem_HL_box w)
  let A : op d := Complex.I • KΛ b L
  let F := fun s : ℝ => evol A (t-s) (UΛ b L s (ew w))
  have hF (s : ℝ) : HasDerivAt F 0 s := by
    have hE := evol_reverse A t s
    have hU : HasDerivAt (fun u => UΛ b L u (ew w)) (A (UΛ b L s (ew w))) s := by
      simpa [A] using (swapBond d).hasDerivAt_UΛ b L hv 1 s
    simpa [F] using real_clm_apply hE hU
  have H := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) t 0
  simp only [F,sub_self,evol_zero,ContinuousLinearMap.one_apply,sub_zero,(swapBond d).UΛ_zero] at H
  exact congrArg (fun v : Hs d => v u) H

lemma finite_deriv_left (b : ℤ) (L : ℕ) (s : ℝ) :
    HasDerivAt (UΛ (d:=d) b L) ((Complex.I • KΛ b L)*UΛ b L s) s := by
  rw [show UΛ (d:=d) b L = evol (Complex.I • KΛ b L) from funext (finite_evol b L)]
  exact evol_left _ _

lemma finite_deriv_right (b : ℤ) (L : ℕ) (s : ℝ) :
    HasDerivAt (UΛ (d:=d) b L) (UΛ b L s*(Complex.I • KΛ b L)) s := by
  rw [show UΛ (d:=d) b L = evol (Complex.I • KΛ b L) from funext (finite_evol b L)]
  exact evol_right _ _

lemma gauge_inverse (k : ℝ) : siteGauge (d:=d) k * siteGauge (-k) = 1 := by
  ext1 v; apply ext_coef; intro w
  simp only [ContinuousLinearMap.mul_apply,siteGauge_apply,phase_neg_k,←mul_assoc,
    ← Fibre.ph_add,add_neg_cancel,Fibre.ph_zero,one_mul,ContinuousLinearMap.one_apply]

lemma gauge_inverse' (k : ℝ) : siteGauge (d:=d) (-k) * siteGauge k = 1 := by
  simpa using gauge_inverse (d:=d) (-k)

lemma siteConj_one (k : ℝ) : siteConj (d:=d) k 1 = 1 := by rw [siteConj,mul_one,gauge_inverse]

lemma siteConj_mul (k : ℝ) (A B : op d) : siteConj k (A*B) = siteConj k A*siteConj k B := by
  simp only [siteConj,mul_assoc,← mul_assoc (siteGauge (-k)) (siteGauge k),gauge_inverse',one_mul]

lemma siteConj_smul (k : ℝ) (a : ℂ) (A : op d) : siteConj k (a • A) = a • siteConj k A := by
  simp [siteConj,mul_smul_comm,smul_mul_assoc]

lemma siteConj_deriv (k : ℝ) {f : ℝ → op d} {f' : op d} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun u => siteConj k (f u)) (siteConj k f') s := by
  exact (hf.const_mul (siteGauge k)).mul_const (siteGauge (-k))

lemma finite_unit_norm (b : ℤ) (L : ℕ) (t : ℝ) : ‖UΛ (d:=d) b L t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v; rw [(swapBond d).norm_UΛ,one_mul]

lemma finite_conj_norm (b : ℤ) (L : ℕ) (k t : ℝ) : ‖siteConj k (UΛ (d:=d) b L t)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v; simp only [siteConj,ContinuousLinearMap.mul_apply,siteGauge_norm,(swapBond d).norm_UΛ,one_mul,le_refl]

lemma finite_zero_op (b : ℤ) (L : ℕ) : UΛ (d:=d) b L 0 = 1 := by
  ext1 v; exact (swapBond d).UΛ_zero _ _ _

end Kpz.Transport

