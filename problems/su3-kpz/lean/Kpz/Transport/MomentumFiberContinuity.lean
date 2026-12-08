import Kpz.Transport.MomentumFiber

/-! Uniform operator-norm continuity of the physical momentum fibres. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace Kpz.Transport

open Kpz.Fibre Kpz.Rows Kpz.Setting
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

lemma gauge_add (j k : ℝ) : siteGauge (d:=d) (j+k) = siteGauge j*siteGauge k := by
  ext1 v; apply ext_coef; intro w
  simp only [ContinuousLinearMap.mul_apply,siteGauge_apply,←mul_assoc]
  congr 1; unfold Fibre.ph; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma siteConj_add (j k : ℝ) (A : Hs d →L[ℂ] Hs d) :
    siteConj (j+k) A = siteConj j (siteConj k A) := by
  simp only [siteConj,show -(j+k) = -k+ -j by ring,gauge_add,mul_assoc]

lemma siteConj_sub (j : ℝ) (A B : Hs d →L[ℂ] Hs d) :
    siteConj j (A-B) = siteConj j A-siteConj j B := by
  ext1 x; simp [siteConj,map_sub]

lemma norm_siteConj (j : ℝ) (B : Hs d →L[ℂ] Hs d) : ‖siteConj j B‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v; show ‖siteGauge j (B (siteGauge (-j) v))‖ ≤ _
  rw [siteGauge_norm,←siteGauge_norm (-j) v]; exact B.le_opNorm _

lemma fibOp_siteConj (k : ℝ) (M : Hs d →L[ℂ] Hs d) : fibOp M k = fibOp (siteConj k M) 0 := by
  refine ContinuousLinearMap.ext fun b => ext_inner_left ℂ fun a => ?_
  rw [inner_fibOp,inner_fibOp]; apply ulim_congr
  filter_upwards [ev_unit] with r hr
  unfold wf
  rw [← gauge_packet k hr.1.le hr.2 a.2,← gauge_packet k hr.1.le hr.2 b.2,← inner_siteGauge k]
  have E := congrArg (fun M : Hs d →L[ℂ] Hs d => M (Jz 0 r (a : Hs d))) (gauge_inverse k)
  rw [show siteGauge k (siteGauge (-k) (Jz 0 r (a : Hs d))) = _ from E]; rfl

private lemma norm_fibOp_sub (A B : Hs d →L[ℂ] Hs d) (k : ℝ) :
    ‖fibOp A k - fibOp B k‖ ≤ ‖A-B‖ := by
  have E := fibOp_add (A-B) B k
  rw [sub_add_cancel] at E
  have H : fibOp A k - fibOp B k = fibOp (A-B) k := by
    ext1 v; rw [E]; simp
  rw [H]; exact norm_fibOp_le _ _

private lemma norm_conj_diff_nonneg (k : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖siteConj k (U (d:=d) t)-U t‖ ≤ 4*Dk k*t := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity [Dk_nonneg k])
  intro v
  have h := (((siteGauge k).continuous.tendsto _).comp ((swapBond d).tendsto_UΛ t (siteGauge (-k) v))).sub ((swapBond d).tendsto_UΛ t v)
  apply le_of_tendsto h.norm
  filter_upwards with n
  let V := UΛ (d:=d) (-(n : ℤ)) (2*n+1) t
  exact ((siteConj k V-V).le_opNorm v).trans (mul_le_mul_of_nonneg_right (finite_conj_difference _ _ k ht) (norm_nonneg v))

private lemma norm_fiber_nonneg (k j : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(swapBond d).Uf t k-(swapBond d).Uf t j‖ ≤ 4*t*Dk (k-j) := by
  rw [Kpz.Setting.Bond.Uf,Kpz.Setting.Bond.Uf,fibOp_siteConj k,fibOp_siteConj j]
  apply (norm_fibOp_sub _ _ _).trans
  have E : siteConj k (U (d:=d) t) = siteConj j (siteConj (k-j) (U t)) := by
    rw [← siteConj_add]; congr 1; ring
  rw [E,←siteConj_sub]
  apply (norm_siteConj ..).trans
  simpa [mul_comm,mul_assoc,mul_left_comm] using norm_conj_diff_nonneg (d:=d) (k-j) ht

/-- For every two wavevectors and every real time the physical fibre groups
differ in operator norm by at most four times the time and the chordal distance. -/
theorem fiber_momentum_lipschitz (k j t : ℝ) :
    ‖(swapBond d).Uf t k-(swapBond d).Uf t j‖ ≤ 4*|t| *Dk (k-j) := by
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht]; exact norm_fiber_nonneg _ _ ht
  have H := norm_fiber_nonneg (d:=d) k j (neg_nonneg.mpr ht)
  have E : ((swapBond d).Uf t k-(swapBond d).Uf t j).adjoint = ((swapBond d).Uf t k).adjoint-((swapBond d).Uf t j).adjoint := by
    ext1 x; apply ext_inner_left ℂ; intro y
    simp only [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right]
  rw [←(swapBond d).Uf_adjoint,←(swapBond d).Uf_adjoint,←E,ContinuousLinearMap.adjoint.norm_map] at H
  simpa [abs_of_nonpos ht] using H

private def anchoredCurrent (q : Matrix (Fin d) (Fin d) ℂ) : Kf d := ⟨xa q,xa_mem⟩

private lemma xk_eq_phase (k : ℝ) : xk q k = Fibre.ph k 1 • anchoredCurrent q :=
  Subtype.ext (coe_xk k)

lemma current_charFun_anchored (k t : ℝ) :
    charFun (Ik q k) t = ⟪anchoredCurrent q,(swapBond d).Uf t k (anchoredCurrent q)⟫_ℂ := by
  rw [charFun_Ik,←inner_xk_Uf,xk_eq_phase,map_smul,inner_smul_left (𝕜:=ℂ) (anchoredCurrent q) _ (Fibre.ph k 1),inner_smul_right (𝕜:=ℂ) (anchoredCurrent q) _ (Fibre.ph k 1),
    ← mul_assoc,conj_ph,←Fibre.ph_add,neg_add_cancel,Fibre.ph_zero,one_mul]

/-- Continuity of each physical current characteristic function with its explicit spatial modulus. -/
theorem current_charFun_lipschitz (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (k j t : ℝ) :
    ‖charFun (Ik q k) t-charFun (Ik q j) t‖ ≤ 8*|t| *Dk (k-j) := by
  rw [current_charFun_anchored,current_charFun_anchored,← inner_sub_right (𝕜:=ℂ) (anchoredCurrent q) ((swapBond d).Uf t k (anchoredCurrent q)) ((swapBond d).Uf t j (anchoredCurrent q))]
  let x := anchoredCurrent q
  let M := (swapBond d).Uf t k-(swapBond d).Uf t j
  have hx : ‖x‖^2 = 2 := by
    change ‖Sh (-1) (xv q)‖^2=2
    rw [LinearIsometryEquiv.norm_map,norm_xv hH h0 htr,Real.sq_sqrt (by norm_num)]
  have H := (norm_inner_le_norm (𝕜:=ℂ) x (M x)).trans (mul_le_mul_of_nonneg_left
    ((M.le_opNorm _).trans (mul_le_mul_of_nonneg_right (fiber_momentum_lipschitz k j t) (norm_nonneg _))) (norm_nonneg _))
  change ‖⟪x,M x⟫_ℂ‖ ≤ _
  nlinarith only [H,congrArg (fun a : ℝ => 4*|t| *Dk (k-j)*a) hx]

end Kpz.Transport

