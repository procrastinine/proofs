module

public import Squeezing.SpectrumJoint

@[expose] public section

/-!
# The complete equilibrium transition law at minimum response
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open MeasureTheory

def jointNormal (r : ℝ) : ProbabilityMeasure (ℝ × ℝ) := (normal r).map diag

namespace Ordered

variable {d : Scale} {r : ℝ} {g : ∀ n, Gibbs r (d.step n)}

theorem mass_limit (h : Ordered d g) :
    Tendsto (fun n => (g n).law.mass) atTop (𝓝 r) := by
  have hr : Tendsto (fun n => r*1*(g n).defect) atTop (𝓝 0) := by
    simpa using h.radius.const_mul (r*1)
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hr.eventually_lt_const he] with n hn
  have hm := (g n).marginal (f:=fun _ => 1) (fun _ => (abs_one (α:=ℝ)).le)
  simp only [Gibbs.mean,mul_one,(g n).sum] at hm
  rw [Real.dist_eq,Law.mass]
  exact hm.trans_lt (by simpa using hn)

theorem event_pos (h : Ordered d g) :
    ∀ᶠ n in atTop, 0 < (g n).law.mass := h.mass_limit.eventually_const_lt (g 0).scale

theorem weak (h : Ordered d g) (hl : Line (fun n => (g n).law)) :
    Tendsto (fun n => (g n).law.joint) atTop (𝓝 (jointNormal r)) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C,hC⟩ ⟨L,hL⟩
  have ht := (tendsto_iff_forall_lipschitz_integral_tendsto.mp
      (h.charge_limit hl)) (fun q => f (diag q)) ⟨C,fun _ _ => hC _ _⟩
      ⟨L,hL.comp (show LipschitzWith 1 diag by
         apply LipschitzWith.of_dist_le_mul
         intro x y
         simp [diag,Prod.dist_eq]) |>.weaken (by simp)⟩
  have hi : (∫ x, f x ∂(jointNormal r : Measure (ℝ × ℝ))) =
      ∫ q, f (diag q) ∂(normal r : Measure ℝ) := by
    rw [jointNormal,ProbabilityMeasure.toMeasure_map]
    exact integral_map (show Measurable diag from by unfold diag; fun_prop).aemeasurable
      hL.continuous.aestronglyMeasurable
  rw [hi]
  simp only [Gibbs.chargeLaw,empirical_real] at ht
  have hm : Tendsto (fun n => (g n).mean (fun q => f (diag q))) atTop
      (𝓝 (∫ q, f (diag q) ∂(normal r : Measure ℝ))) := ht
  let A (n : ℕ) := (g n).law.avg (fun i => f ((g n).law.point i))
  have hu : Tendsto A atTop (𝓝 (r*(∫ q, f (diag q) ∂(normal r : Measure ℝ)))) := by
    apply (hm.const_mul r).congr_dist
    have hfb (x : ℝ) : |f (diag x)| ≤ C + |f (0,0)| := by
      have hx := hC (diag x) (0,0)
      rw [Real.dist_eq] at hx
      rw [abs_le]
      constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,
        le_abs_self (f (0,0)),neg_le_abs (f (0,0))]
    have hδ : Tendsto (fun n => r*(C+|f (0,0)|)*(g n).defect +
        Real.sqrt ((g n).law.mass * ((C^2+(L:ℝ)^2)*(g n).law.error))) atTop (𝓝 0) := by
      unfold Line at hl
      simpa using (h.radius.const_mul (r*(C+|f (0,0)|))).add
        (h.mass_limit.mul (hl.const_mul (C^2+(L:ℝ)^2))).sqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun _ => dist_nonneg) (fun n => ?_)
    rw [Real.dist_eq,abs_sub_comm,add_comm]
    have h1 (x y : ℝ × ℝ) : |f x-f y| ≤ C := by simpa [Real.dist_eq] using hC x y
    have h2 (x y : ℝ × ℝ) : |f x-f y| ≤ L*dist x y := by
      simpa only [Real.dist_eq] using hL.dist_le_mul x y
    exact (abs_sub_le _ _ _).trans (add_le_add ((g n).law.reduce_lipschitz f h1 h2)
      ((g n).marginal hfb))
  have hr := (g 0).scale
  have hj := hu.div h.mass_limit hr.ne'
  rw [mul_div_cancel_left₀ _ hr.ne'] at hj
  apply hj.congr'
  filter_upwards [h.event_pos] with n hn
  exact ((g n).law.integral_joint hn f).symm

def diagonalLoss : BoundedContinuousFunction (ℝ × ℝ) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => loss (x.2-x.1),by unfold loss; fun_prop⟩ 1 (by
      intro x y
      change dist (loss (x.2-x.1)) (loss (y.2-y.1)) ≤ 1
      have he (t : ℝ) : 0 ≤ loss t ∧ loss t ≤ 1 :=
        ⟨le_min zero_le_one (sq_nonneg _),min_le_left ..⟩
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith [he (x.2-x.1),he (y.2-y.1)])

theorem line_of_weak (h : Ordered d g)
    (hw : Tendsto (fun n => (g n).law.joint) atTop (𝓝 (jointNormal r))) :
    Line (fun n => (g n).law) := by
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hw diagonalLoss
  have hi : (∫ x, diagonalLoss x ∂(jointNormal r : Measure (ℝ × ℝ))) = 0 := by
    rw [jointNormal,ProbabilityMeasure.toMeasure_map,
      integral_map (show Measurable diag from by unfold diag; fun_prop).aemeasurable
        diagonalLoss.continuous.aestronglyMeasurable]
    change (∫ q, loss (q-q) ∂(normal r : Measure ℝ)) = 0
    simp [loss]
  rw [hi] at ht
  have hh := ht.mul h.mass_limit
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [h.event_pos] with n hn
  rw [(g n).law.integral_joint hn,div_mul_cancel₀ _ hn.ne']
  rfl

/-- The measured charge and frequency tend jointly to a Gaussian variable
on the diagonal precisely at the optimal filtered response. -/
theorem joint_iff (h : Ordered d g) :
    (∃ u : ℕ → ℝ, Window d u ∧
       Tendsto (fun n => (g n).law.power (u n)) atTop (𝓝 1)) ↔
    Tendsto (fun n => (g n).law.joint) atTop (𝓝 (jointNormal r)) :=
  h.line_iff.trans ⟨h.weak,h.line_of_weak⟩

end Ordered

end Squeezing.RotationSpectrum
