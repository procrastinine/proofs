import Kpz.Transport.MomentumGauge

/-! Identification of the Abel packet gauge with Fourier momentum. -/
noncomputable section
open Matrix Real MeasureTheory Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace Kpz.Transport

open Kpz.Fibre Kpz.Setting
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

lemma gauge_shift_anchor (k : ℝ) (n : ℤ) {v : Hs d} (hv : v ∈ Kf d) :
    siteGauge k (Sh n v) = Fibre.ph k n • Sh n v := by
  apply ext_coef; intro w
  rw [siteGauge_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Sh_apply]
  by_cases h : Rm n w
  · rw [rightSite_of_rm h]
  · rw [hv _ (mt anch_shW.mp h)]; simp

theorem gauge_packet (k : ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {v : Hs d} (hv : v ∈ Kf d) :
    siteGauge (-k) (Jz 0 r v) = Jz k r v := by
  rw [Jz_apply,Jz_apply,map_smul]
  congr 1
  have S (u : ℝ) := hasSum_Rz (by rw [norm_zk u h0]; exact h1) v
  apply ((S 0).mapL (siteGauge (-k))).unique
  refine (S k).congr_fun fun n => ?_
  change siteGauge (-k) (zk 0 r^n • Sh (n : ℤ) v) = _
  rw [map_smul,gauge_shift_anchor _ _ hv,smul_smul,zk_pow,zk_pow,phase_neg_k]
  simp [Fibre.ph]

lemma inner_siteGauge (k : ℝ) (x y : Hs d) :
    ⟪siteGauge k x,siteGauge k y⟫_ℂ = ⟪x,y⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (siteGauge (d:=d) k)).mp (siteGauge_norm k) x y

lemma wf_siteConj (k : ℝ) (M : Hs d →L[ℂ] Hs d) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)
    {v : Hs d} (hv : v ∈ Kf d) : wf M k v v r = wf (siteConj k M) 0 v v r := by
  unfold wf
  rw [← gauge_packet k h0 h1 hv,←inner_siteGauge k]
  have E (x : Hs d) : siteGauge k (siteGauge (-k) x) = x := by
    apply ext_coef; intro w
    simp only [siteGauge_apply,phase_neg_k,←mul_assoc,←Fibre.ph_add,add_neg_cancel,Fibre.ph_zero,one_mul]
  rw [E]; rfl

lemma charFun_current_anchor (k t : ℝ) :
    charFun (Ik q k) t = ulim (wf (U t) k (xa q) (xa q)) := by
  rw [charFun_Ik,←inner_xk_Uf,Kpz.Setting.Bond.Uf,inner_fibOp,coe_xk]
  apply ulim_congr
  filter_upwards with r
  rw [wf_smul_left,wf_smul_right,←mul_assoc,conj_ph,← Fibre.ph_add,neg_add_cancel,Fibre.ph_zero,one_mul]

end Kpz.Transport

