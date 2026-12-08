import Kpz.Transport.LogAverageEstimate
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section
open Filter Set Real MeasureTheory Matrix
open scoped Topology
namespace Kpz.LaxChain

open Kpz.Transport

/-- **prop:log-average** for every chain with constants `c`: the loss-free logarithmic-time average of
every spatial moment of order in [3/2,2), with the floor constant `b` of eq:lf-floor.
The extended-real lower limit also covers windows with unbounded normalized averages. -/
theorem spatial_log_average (c : LConsts) {p r : ℝ} (hp : 3/2 ≤ p) (hp' : p < 2) (hr : r=2*p/3)
    {J : Type*} {f : Filter J} [NeBot f] {S T : J → ℝ} (hS : Tendsto S f atTop) (hT : Tendsto T f atTop)
    (hST : ∀ᶠ i in f, S i < T i) (hΦ : Tendsto (fun i => Phi (log (T i))/log (T i/S i)) f (𝓝 0))
    (Hs : Type) [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] [CompleteSpace Hs] (X : LChain c Hs) :
    ((2*momentNormalizer r*c.bL^r/(3*momentNormalizer p) : ℝ) : EReal) ≤
      liminf (fun i => (((∫ u in Ioc (S i) (T i), (∑' x : ℤ, |(x:ℝ)|^p * X.ct u x)/u^r/u) / log (T i/S i) : ℝ) : EReal)) f := by
  obtain ⟨U,A,E,hU,hA,hE0,H⟩ := finite_log_average c hp hp' hr
  let s := fun i => log (S i)
  let t := fun i => log (T i)
  let w := fun i => log (T i/S i)
  have hs := tendsto_log_atTop.comp hS
  have ht := tendsto_log_atTop.comp hT
  have hp0 : 0 < p := by linarith
  have hap := momentNormalizer_pos hp0 hp'
  have hb : 0 < c.bL := c.bL_pos
  have small1 : Tendsto (fun i => exp (-s i/3)) f (𝓝 0) := by
    have h₁ := tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (show -(1/3:ℝ)<0 by norm_num))
    simpa [Function.comp_def,s,div_eq_mul_inv,mul_comm] using h₁
  have hbase : Tendsto (fun i => c.bL-E*exp (-s i/3)) f (𝓝 c.bL) := by
    simpa using (tendsto_const_nhds (x := c.bL)).sub (small1.const_mul E)
  have htΦ := tendsto_Phi_atTop.comp ht
  have small2 : Tendsto (fun i => exp (-Phi (t i))) f (𝓝 0) := by
    simpa [Function.comp_def,t] using tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htΦ)
  have small3 : Tendsto (fun i => exp (-p*(A*Phi (t i)))) f (𝓝 0) := by
    simpa [Function.comp_def,t,mul_assoc] using tendsto_exp_atBot.comp (htΦ.const_mul_atTop_of_neg (show -p*A<0 by nlinarith [mul_pos hp0 hA]))
  have score : Tendsto (fun i => averageScore c.bL E p r U A (s i) (t i)) f (𝓝 (momentNormalizer r*c.bL^r)) := by
    have hb' := (Real.continuousAt_rpow_const c.bL r (.inl hb.ne')).tendsto.comp hbase
    simpa [averageScore,Function.comp_def] using (((hb'.const_mul (momentNormalizer r)).sub (small2.const_mul U)).sub (small3.const_mul (2/r)))
  have ratio : Tendsto (fun i => (2/3:ℝ) - (2*A)*(Phi (t i)/w i)) f (𝓝 (2/3:ℝ)) := by
    simpa [t,w] using (tendsto_const_nhds (x := (2/3:ℝ))).sub (hΦ.const_mul (2*A))
  let L := fun i => averageScore c.bL E p r U A (s i) (t i)*((2/3)-(2*A)*(Phi (t i)/w i))/momentNormalizer p
  have lower : Tendsto L f (𝓝 (2*momentNormalizer r*c.bL^r/(3*momentNormalizer p))) := by
    convert (score.mul ratio).div_const (momentNormalizer p) using 2 <;> ring
  have point : ∀ᶠ i in f, L i ≤ (∫ u in Ioc (S i) (T i), (∑' x : ℤ, |(x:ℝ)|^p * X.ct u x)/u^r/u) / w i := by
    filter_upwards [hST,hS.eventually_gt_atTop 0,hs.eventually_ge_atTop 1,
      hbase.eventually (lt_mem_nhds hb),ratio.eventually (lt_mem_nhds (show (0:ℝ)<2/3 by norm_num))] with i hst hsp hs' hbd hwide
    have htp := hsp.trans hst
    have hW : w i=t i-s i := log_div htp.ne' hsp.ne'
    have htst : s i < t i := log_lt_log hsp hst
    have hw : 0 < w i := hW ▸ sub_pos.mpr htst
    change 1 ≤ s i at hs'
    change 0 < (2/3)-(2*A)*(Phi (t i)/w i) at hwide
    have hWidth : 2*(A*Phi (t i)) ≤ (2/3)*(t i-s i) := by
      rw [←hW]
      have hh := mul_lt_mul_of_pos_right (show (2*A)*(Phi (t i)/w i)<2/3 by linarith) hw
      field_simp [hw.ne'] at hh; linarith
    have h := H Hs X (s i) (t i) hs' htst.le hbd.le hWidth
    have he : (∫ u in Ioc (exp (s i)) (exp (t i)), LaxChain.spatialMoment X p u * weight r u) =
        ∫ u in Ioc (S i) (T i), (∑' x : ℤ, |(x:ℝ)|^p * X.ct u x)/u^r/u := by
      simp only [s,t,exp_log hsp,exp_log htp,LaxChain.spatialMoment]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro u hu
      have hu' := hsp.trans hu.1
      change (∑' x : ℤ, |(x:ℝ)|^p * X.ct u x) * weight r u = (∑' x : ℤ, |(x:ℝ)|^p * X.ct u x)/u^r/u
      rw [weight,abs_of_pos hu',show -1-r = -r + -1 by ring,Real.rpow_add hu',Real.rpow_neg hu'.le,Real.rpow_neg_one]
      ring
    rw [he,←hW] at h
    dsimp only [L]
    rw [div_le_div_iff₀ hap hw]
    have h' : ((2/3)-(2*A)*(Phi (t i)/w i))*w i = (2/3)*w i-2*(A*Phi (t i)) := by field_simp <;> ring
    rw [mul_assoc,h']
    linarith
  have hE : Tendsto (fun i => (L i : EReal)) f (𝓝 (((2*momentNormalizer r*c.bL^r/(3*momentNormalizer p)) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp lower
  rw [← hE.liminf_eq]
  exact liminf_le_liminf (point.mono (fun i h => EReal.coe_le_coe_iff.mpr h))

end Kpz.LaxChain

namespace Kpz.Main

open Kpz.Fibre Kpz.Setting
open Kpz.Transport
variable {d : ℕ} [NeZero d]

/-- The loss-free logarithmic-time average of every spatial moment of order in [3/2,2).
The extended-real lower limit also covers windows with unbounded normalized averages. -/
theorem spatial_log_average (hd : 2 ≤ d) {q : Matrix (Fin d) (Fin d) ℂ} (hqH : qᴴ=q) (hq0 : q ≠ 0)
    (hq : trace q=0) {p r : ℝ} (hp : 3/2 ≤ p) (hp' : p < 2) (hr : r=2*p/3)
    {ι : Type*} {f : Filter ι} [NeBot f] {S T : ι → ℝ} (hS : Tendsto S f atTop) (hT : Tendsto T f atTop)
    (hST : ∀ᶠ i in f, S i < T i) (hΦ : Tendsto (fun i => Phi (log (T i))/log (T i/S i)) f (𝓝 0)) :
    ((2*momentNormalizer r*(bd d)^r/(3*momentNormalizer p) : ℝ) : EReal) ≤
      liminf (fun i => (((∫ u in Ioc (S i) (T i), (∑' x : ℤ, |(x:ℝ)|^p * ct q u x)/u^r/u) / log (T i/S i) : ℝ) : EReal)) f := by
  obtain ⟨c,hcd,hX⟩ := exists_concrete_chain hd
  obtain ⟨X,-,-,hct⟩ := hX q hqH hq0 hq
  have h := LaxChain.spatial_log_average (LaxChain.toL c) hp hp' hr hS hT hST hΦ (Kf d) X.toL
  have hct' : X.toL.ct = ct q := hct
  rw [LaxChain.bL_toL, hcd, hct'] at h
  exact h

omit [NeZero d] in
theorem spatial_log_average_constant_pos (hd : 2 ≤ d) {p r : ℝ} (hp : 3/2 ≤ p) (hp' : p < 2) (hr : r=2*p/3) :
    0 < 2*momentNormalizer r*(bd d)^r/(3*momentNormalizer p) := by
  have h1 := momentNormalizer_pos (p := r) (by linarith) (by linarith)
  have h2 := momentNormalizer_pos (p := p) (by linarith) hp'
  have hb : 0 < bd d := by unfold bd; positivity
  positivity
end Kpz.Main
