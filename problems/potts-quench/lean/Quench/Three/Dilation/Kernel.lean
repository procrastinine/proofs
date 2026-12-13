module

public import Quench.Three.Dilation.Slice
public import Quench.Three.Dilation.Action

/-!
# Exchange after Gaussian convolution

Each annular trace is holomorphic along complex curves of the
temperatures. Uniform bounds when varying the real circumference
allow the convolution to be continued along such curves, including
the logarithm introduced by inversion.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open MeasureTheory Complex Filter Topology FourPhase
open scoped Real ComplexConjugate

structure Kernel where
  F : ℝ → ℂ → ℂ → ℂ
  part : Index → ℝ → ℂ → ℂ → ℂ
  full (t : ℝ) (z w : Temp) : F t z w = ∑ i, part i t z w
  along (i : Index) (t : ℝ) (z w : Temp) : part i t (advance z) w = Modular.phases.z i * part i t z w
  exchange (t : ℝ) (z : ℂ) : 0 < z.re →
    F (t+Real.log ‖z‖) z⁻¹ (conj z)⁻¹ = F t z (conj z)
  period (t : ℝ) (z w : Temp) : F t (advance z) (retreat w) = F t z w
  continuous (z w : ℂ) : Continuous (fun r => F r z w)
  analytic (t : ℝ) : Along (F t)
  bound (z w : ℂ) : 0 < z.re → 0 < w.re →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℂ × ℂ in 𝓝 (z,w), ∀ t, ‖F t p.1 p.2‖ ≤ C * weight t
  growth (i : Index) (z w : Temp) : RealGrowth (fun r => part i r z w)

namespace Kernel

variable (H : Kernel) (n : ℕ)

def G (r z w : ℂ) := smooth n (fun t => H.F t z w) r

theorem G_analytic {R Z W : ℂ → ℂ} {u} (hr : AnalyticAt ℂ R u)
    (hx : AnalyticAt ℂ Z u) (hy : AnalyticAt ℂ W u)
    (hz : 0 < (Z u).re) (hw : 0 < (W u).re) :
    AnalyticAt ℂ (fun v => H.G n (R v) (Z v) (W v)) u := by
  obtain ⟨C,hC,hc⟩ := H.bound _ _ hz hw
  obtain ⟨A,_,ha⟩ := disk_bound n (‖R u‖+1)
  refine analytic_integral (F := fun v t => H.F t (Z v) (W v) * gaussian n (R v-t))
    (fun v => by have := H.continuous (Z v) (W v); unfold gaussian; fun_prop)
    ((integrable_exp_neg_mul_sq (by norm_num : 0 < (1/4:ℝ))).const_mul (C*A)) ?_
  filter_upwards [hr.eventually_analyticAt,positive_analytic hx hz,positive_analytic hy hw,
    hr.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖R u‖)),
    (hx.continuousAt.prodMk_nhds hy.continuousAt).eventually hc] with v hv hx' hy' hm h
  intro t
  refine ⟨(H.analytic t hx'.1 hy'.1 hx'.2 hy'.2).differentiableAt.mul ?_,?_⟩
  · have hd := hv.differentiableAt
    unfold gaussian
    fun_prop
  rw [norm_mul,mul_assoc]
  refine (mul_le_mul_of_nonneg_right (h t) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha _ hm.le t) hC.le

theorem growth_F (z w : ℂ) (hz : 0 < z.re) (hw : 0 < w.re) :
    RealGrowth (fun r => H.F r z w) := by
  obtain ⟨C,hC,hc⟩ := H.bound z w hz hw
  exact ⟨H.continuous _ _,C,hC,hc.self_of_nhds⟩

theorem G_exchange (r z w : ℂ) (hz : 0 < z.re) (hw : 0 < w.re) :
    H.G n (r+log z/2+log w/2) z⁻¹ w⁻¹ = H.G n r z w := by
  apply conjugate_identity (F := fun z w => H.G n (r+log z/2+log w/2) z⁻¹ w⁻¹)
    (G := H.G n r) _ _ _ hz hw
  · intro Z W u hx hy hx' hy'
    have h₁ := positive_log hx hx'
    have h₂ := positive_log hy hy'
    exact H.G_analytic n (R := fun u => r+log (Z u)/2+log (W u)/2) (by fun_prop)
      (hx.inv (positive_ne hx')) (hy.inv (positive_ne hy')) (inverse_pos hx') (inverse_pos hy')
  · intro Z W u hx hy hx' hy'
    exact H.G_analytic n (R := fun _ => r) analyticAt_const hx hy hx' hy'
  intro z hz
  have he : r+log z/2+log (conj z)/2 = r+(Real.log ‖z‖:ℂ) := by
    rw [conjugate_log hz,← log_re]
    have ha := Complex.add_conj (log z)
    push_cast at ha
    linear_combination ha / 2
  have hg := H.growth_F _ _ (inverse_pos hz) (inverse_pos (by simpa using hz : 0 < (conj z).re))
  rw [he,G,← hg.smooth_add]
  exact congrArg (fun g => smooth n g r) (funext fun t => H.exchange t z hz)

def equations : Equations where
  F r z w := H.G n r z w
  part i r z w := smooth n (fun t => H.part i t z w) r
  full r z w := by
    unfold G
    simp_rw [H.full _ z w]
    exact smooth_sum n univ _ (fun i _ => H.growth i z w) r
  along i r z w := by
    simp_rw [H.along i _ z w]
    exact smooth_const_mul n _ _ r
  exchange r z w := H.G_exchange n r z w z.property w.property
  period r z w := by
    unfold G
    simp_rw [H.period _ z w]

end Kernel

end Quench.Potts.Three.Magnetic.Dilation
