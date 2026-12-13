module

public import Kpz.Profile.WaveSchurHolomorphic
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Dividing by the difference of the spectral parameters
-/

@[expose] public section

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Kpz.Profile.Schur.ComplexKernel

open Axis

variable {b : ℝ → ℕ → ℝ} {L : ℝ} (h : ScalarFlow b) (hL : 0 ≤ L)


def quotient (m : ℂ × ℂ → ℂ) (p : ℂ × ℂ) := (m p - 1) / (p.2 - p.1)

include h hL

theorem zero_slope {z : ℂ} (hz : z ≠ 0) : HasDerivAt (fun w => M b L (z,w)) 0 z := by
  let D := fderiv ℂ (M b L) (z,z)
  have hd : HasFDerivAt (M b L) D (z,z) := (smooth_at h hL ⟨hz,hz⟩).hasFDerivAt
  have hi := hasDerivAt_id' z
  have hc := hasDerivAt_const z z
  have hi₁ : HasDerivAt (fun w => M b L (w,z)) (D (1,0)) z :=
    hd.comp_hasDerivAt (f:=fun w => (w,z)) z (HasDerivAt.prodMk hi hc)
  have hi₂ : HasDerivAt (fun w => M b L (z,w)) (D (0,1)) z :=
    hd.comp_hasDerivAt (f:=fun w => (z,w)) z (HasDerivAt.prodMk hc hi)
  have hi₃ : HasDerivAt (fun w => M b L (w,w)) (D (1,1)) z :=
    hd.comp_hasDerivAt (f:=fun w => (w,w)) z (HasDerivAt.prodMk hi hi)
  have hd₁ : D (1,1) = 0 := by
    refine hi₃.unique ((hasDerivAt_const z (1:ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact unit h hL hw
  have hd₂ : D (0,1) = D (1,0) :=
    hi₂.unique (hi₁.congr_of_eventuallyEq (Eventually.of_forall fun w => symmetric b L z w))
  rw [show ((1:ℂ),(1:ℂ)) = (1,0)+(0,1) by simp, map_add,← hd₂,← two_smul ℂ] at hd₁
  exact hi₂.congr_deriv ((smul_eq_zero.mp hd₁).resolve_left two_ne_zero)

theorem quadratic {z w : ℂ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ y ∈ ball z r, (z,y) ∈ domain)
    (hm : ∀ y ∈ ball z r, dist (M b L (z,y)) 1 ≤ 1) (hw : w ∈ ball z r) :
    ‖M b L (z,w)-1‖ ≤ (‖w-z‖/r)^2 := by
  have hz := (hd z (mem_ball_self hr)).1
  have hf : DifferentiableOn ℂ (fun y => M b L (z,y)) (ball z r) := by
    exact fun y hy => ((smooth_at h hL (hd y hy)).comp y
      (show DifferentiableAt ℂ (fun t => (z,t)) y by fun_prop)).differentiableWithinAt
  have hb : MapsTo (fun y => M b L (z,y)) (ball z r) (closedBall (M b L (z,z)) 1) := by
    intro y hy
    rw [mem_closedBall,unit h hL hz]
    exact hm y hy
  have hp := (zero_slope h hL hz).isLittleO.norm_right
  have he := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n:=1) hf hb
    (by simpa using hp) hw
  rw [unit h hL hz,one_mul,dist_eq_norm,dist_eq_norm] at he
  exact he

theorem continuous_quotient {p : ℂ × ℂ} (hp : p ∈ domain) :
    ContinuousAt (quotient (M b L)) p := by
  by_cases he : p.2 = p.1
  case neg =>
    exact ((smooth_at h hL hp).continuousAt.sub continuousAt_const).div
      (continuousAt_snd.sub continuousAt_fst) (sub_ne_zero.mpr he)
  obtain ⟨z,w⟩ := p
  change w = z at he
  subst w
  have hv : domain ∈ 𝓝 (z,z) := by
    filter_upwards [continuousAt_fst.eventually_ne hp.1,continuousAt_snd.eventually_ne hp.2]
      with y h₁ h₂
    exact ⟨h₁,h₂⟩
  have hf : ∀ᶠ q in 𝓝 (z,z), dist (M b L q) 1 < 1 := by
    have hm := (smooth_at h hL hp).continuousAt (ball_mem_nhds (M b L (z,z)) zero_lt_one)
    rw [unit h hL hp.1] at hm
    exact hm
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem hv hf)
  let R := r/2
  have hR : 0 < R := by unfold R; positivity
  change Tendsto _ _ _
  rw [show quotient (M b L) (z,z) = 0 by simp [quotient]]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hlim : Tendsto (fun q : ℂ × ℂ => ‖q.2-q.1‖ / R^2) (𝓝 (z,z)) (𝓝 0) := by
    simpa using ((continuousAt_snd.sub continuousAt_fst).norm.div_const (R^2)).tendsto
      (x:=(z,z))
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [ball_mem_nhds (z,z) (show 0 < R/2 by positivity)] with q hq
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hq
  have hh (u : ℂ) (hu : u ∈ ball q.1 R) : (q.1,u) ∈ ball (z,z) r := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    rw [mem_ball] at hu
    dsimp only at hq ⊢
    unfold R at hq hu
    constructor <;> linarith [dist_triangle u q.1 z]
  have ht : q.2 ∈ ball q.1 R := by
    rw [mem_ball]
    dsimp only at hq
    linarith [dist_triangle_right q.2 q.1 z]
  have hb := quadratic h hL hR (fun u hu => (hs (hh u hu)).1)
    (fun u hu => (hs (hh u hu)).2.le) ht
  rw [quotient,norm_div]
  by_cases hd : q.2-q.1=0
  · simp [hd]
  rw [div_le_iff₀ (norm_pos_iff.mpr hd),div_pow] at *
  exact hb.trans_eq (by ring)

end Kpz.Profile.Schur.ComplexKernel
