import Kpz.ModeExclusion.PulseReference

/-!
# A single comparison at an auxiliary cutoff

Multiplying by the relative mean of the fine window cancels the
Hamiltonian and translation phases exactly. Only the known unweighted
power estimate is spent at the auxiliary cutoff.
-/
noncomputable section

open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell Kpz.Profile.Gauge
open scoped ProbabilityTheory NNReal ComplexConjugate

namespace Kpz.ModeExclusion

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
    {f g : ℝ × Ω → ℂ} {N x y t a : ℝ}
variable {d n : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η K H L δ u v A : ℝ}
  {C : Cutoff} {B : ℝ} {hb : UniformBounds C d B}
  {J : JointRows hS q Q κ}
open JointRows
variable [NeZero (d-1)]

def translatedList (J : JointRows hS q Q κ) (hb : UniformBounds C d B)
    (he : 0 < ε) (N y t : ℝ) :=
  J.dynamics N 0 y * J.windowMean hb he N 0 t

def pinningError (A H L u a : ℝ) :=
  (1+a⁻¹)*(1024*comparisonError A H L u)+comparisonError A H L u

omit [IsMarkovKernel κ] [NeZero (d-1)] in
lemma dynamics_add (J : JointRows hS q Q κ) (N x y s t : ℝ) :
    J.dynamics N x s * J.dynamics N y t = J.dynamics N (x+y) (s+t) := by
  funext p
  rw [Pi.mul_apply,JointRows.dynamics,JointRows.dynamics,JointRows.dynamics,←Angle.unit_add]
  congr 1
  ring

omit [IsMarkovKernel κ] in
lemma dynamics_mul (J : JointRows hS q Q κ) (hb : UniformBounds C d B)
    (he : 0 < ε) (N x t : ℝ) :
    J.dynamics N x t * J.relativeMean hb he N x t = J.windowMean hb he N x t := by
  rw [relativeMean,←mul_assoc,dynamics_add,add_neg_cancel,add_neg_cancel]
  funext p
  simp only [Pi.mul_apply,dynamics,zero_mul,zero_add,Angle.unit_zero,one_mul]

namespace Reference

variable (h : Reference J hb H δ A u N)
include h

theorem pin {U : ℝ} (ha : 0 < a)
    (hL : 1 ≤ L) (hx : 1+|x|+|y| ≤ L)
    (hm : Measurable f) (hf : ∀ p, ‖f p‖ ≤ 1)
    (hk : Integrable (deviation (f*J.relativeMean hb (inv_pos.mpr (by linarith [h.fine] : 0 < u))
      N x y)) (brillouin ⊗ₘ κ))
    (hu : |expense κ N (f*J.relativeMean hb (inv_pos.mpr (by linarith [h.fine] : 0 < u))
      N x y)-U| ≤ comparisonError A H L u) :
    Integrable (deviation f) (brillouin ⊗ₘ κ) ∧
      |expense κ N f-U| ≤ a*expense κ N f+pinningError A H L u a := by
  have he : 0 < u := by linarith [h.fine]
  have h₀ := h.window h.fine le_rfl
  have hK := Real.one_le_rpow h.scale.test.scale (by norm_num : (0:ℝ) ≤ 1/10)
  have hj := (h.scale.raw h₀.positive h₀.small h₀.wide le_rfl hK x y).1
  have hg := J.relativeMean_le hb h₀.positive N x y
  have hi := deviation_integrable_factor hf hg hj hk hm
  have hs := expense_stable hf hg hi hj hk N ha
  have hb' := h.theory.window_bound h.fine h.large hL (hx.trans
    (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow
      (by linarith [h.fine]) (by norm_num))))
  rw [mul_assoc 1024] at hb'
  refine ⟨hi,(abs_sub_le _ (expense κ N (f*J.relativeMean hb h₀.positive N x y)) _).trans ?_⟩
  rw [abs_sub_comm (expense κ N f),pinningError,←add_assoc]
  exact add_le_add (hs.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hb' (by positivity)) _)) hu

theorem angular (hv : 4 < v) (hv' : v ≤ u) (ha : 0 < a)
    (hL : 2+|y|+|t| ≤ L) :
    let hu := inv_pos.mpr (by linarith [h.fine] : 0 < u)
    let he := inv_pos.mpr (by linarith : 0 < v)
    AngularComparison J N (translatedList J hb he N y t)
      (fun x => ((windowLaw C d hb.one hu x y).both (windowLaw C d hb.one he 0 t)).cost Q)
      (fun x => (windowLaw C d hb.one hu x 0).cost Q)
      a (pinningError A H L u a) := by
  intro hu he
  have hL' : 1 ≤ L := by linarith [abs_nonneg y,abs_nonneg t]
  refine ⟨zero_lt_one.trans_le h.scale.test.scale,ha,fun x hx => ?_,fun x hx => ?_⟩
  · obtain ⟨hi,hb'⟩ := h.paired hv hv' hL' (by linarith : 1+|x|+|y|+|t| ≤ L)
    have heq : J.dynamics N x 0*translatedList J hb he N y t*
        J.relativeMean hb hu N x y = J.windowMean hb hu N x y * J.windowMean hb he N 0 t := by
      rw [translatedList,←mul_assoc,dynamics_add,add_zero,zero_add,mul_right_comm,
        dynamics_mul]
    rw [←heq] at hi hb'
    have hr := h.realized hv hv' 0 t
    have hm : Measurable (J.windowMean hb he N 0 t) :=
      (joint_sampleProduct hr.measurable).stronglyMeasurable.integral_prod_left'.measurable
    refine h.pin ha hL' (by linarith [abs_nonneg t] : 1+|x|+|y| ≤ L) ?_ ?_ hi hb'
    · exact (moving_unimodular J N x 0).measurable.mul
        ((moving_unimodular J N 0 y).measurable.mul hm)
    · intro p
      rw [translatedList,Pi.mul_apply,Pi.mul_apply,norm_mul,norm_mul,
        (moving_unimodular J _ _ _).unit,(moving_unimodular J _ _ _).unit,one_mul,one_mul]
      exact meanProduct_bound _ _ hr.unit p
  · have hxs : 1+|x|+|0| ≤ L := by rw [abs_zero]; linarith [abs_nonneg y,abs_nonneg t]
    obtain ⟨hi,hb'⟩ := h.single hL' hxs
    rw [←dynamics_mul J hb hu N x 0] at hi hb'
    have hm := moving_unimodular J N x 0
    exact (h.pin ha hL' hxs hm.measurable (fun p => (hm.unit p).le) hi hb').2

end Reference
end Kpz.ModeExclusion
