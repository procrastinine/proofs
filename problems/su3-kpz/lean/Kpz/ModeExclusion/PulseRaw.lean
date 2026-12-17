import Kpz.ModeExclusion.PulseDamping

/-!
# Weighted spin comparison at a reference scale

A cell average of m translates replaces the width of the momentum
interval by the exact grid mass. The remaining errors come from a
vanishingly small neighbourhood of zero and the outer tail.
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

variable {m j : ℕ} {Z : ℝ × Ω → PhaseState} {D : ℝ}

omit [IsMarkovKernel κ] in
lemma mesh_mul_integrable {g : ℝ × Ω → ℝ}
    (hi : Integrable g (brillouin ⊗ₘ κ)) (m j : ℕ) :
    Integrable (fun p => meshWeight m j p.1 * g p) (brillouin ⊗ₘ κ) := by
  have hm : Measurable (fun p : ℝ × Ω => meshWeight m j p.1) :=
    (mesh_measurable m j).comp measurable_fst
  refine hi.norm.mono' (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    (.of_forall fun p => ?_)
  rw [norm_mul,Real.norm_of_nonneg (mesh_nonneg _ _ _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (mesh_le _ _ _)

theorem conditional_mesh (h : Gauge.Approximation κ Z N x t D)
    (he : relativeCost Z N x t =ᵐ[brillouin ⊗ₘ κ] deviation f) (m j : ℕ) :
    weightedCost κ N (meshWeight m j) f =
      (∫ k, meshWeight m j k*(conditionalError κ Z N x t k / Dk k^2) ∂brillouin)/N^2 := by
  have hi := mesh_mul_integrable h.integrable m j
  unfold weightedCost
  rw [integral_congr_ae
    (show (fun p => meshWeight m j p.1 * deviation f p) =ᵐ[brillouin ⊗ₘ κ]
      (fun p => meshWeight m j p.1 * relativeCost Z N x t p) from
      he.symm.mono fun p hp => congrArg (meshWeight m j p.1 * ·) hp),
    Measure.integral_compProd hi]
  simp_rw [relativeCost,integral_const_mul,integral_div,conditionalError_eq h.measurable]

def directCost (H N ε t K : ℝ) (m : ℕ) :=
  2*H*|t| *N^2*ε*log (2*N)^7*(m:ℝ)⁻¹ + vectorConstant H 0 t/N^8 +
    4*H*|t| /N^110 + 16/K

structure LatticeTest (J : JointRows hS q Q κ) (C : Cutoff) (B H L N ε : ℝ) : Prop where
  window : Cell.Window C d B ε N
  constants : Constants d B L H
  large : 16*d*B ≤ H
  scale : 1 ≤ N
  log : 1 ≤ Real.log (2*N)
  herm : q.IsHermitian
  traceless : trace q = 0
  nonzero : q ≠ 0
  derivative : ∀ᵐ k ∂brillouin, |k| ≤ N^(-2+1/10:ℝ) → J.Derivative C L (ε*N) N k

namespace LatticeTest

variable (h : LatticeTest J C B H L N ε)
include h

omit [NeZero (d-1)] h in
lemma coordinate_nonnegative {X : Type*} [MeasurableSpace X] (r : ℝ≥0) (ν : Measure X)
    [IsProbabilityMeasure ν] {F : ℝ × Ω → X → ℂ}
    (J : JointRows hS q Q κ) (C : Cutoff) (ε N k : ℝ)
    (hm : Measurable (Function.uncurry F)) (hu : ∀ p x, ‖F p x‖ = 1) :
    ∀ᵐ z ∂(phaseLaw κ (J.coordinates C (ε*N) N r ν F) k : Measure PhaseState), 0 ≤ z.2.2.2 := by
  have hc : Measurable (fun w => J.coordinates C (ε*N) N r ν F (k,w)) :=
    (J.coordinates_measurable C (ε*N) N hm).comp measurable_prodMk_left
  rw [phaseLaw_apply,ae_map_iff hc.aemeasurable (measurableSet_le measurable_const (by fun_prop))]
  exact .of_forall fun z => poissonLoss_nonneg r ν (f:=F (k,z)) (hu (k,z))

set_option maxHeartbeats 500000 in
theorem conditional (hK : K ≤ N^(1/10:ℝ)) (t : ℝ) :
    let Z := J.listCoordinates h.window.bounds h.window.positive N 0 t
    ∀ᵐ k ∂brillouin, |conditionalError κ Z N 0 t k| ≤ 4 ∧ (|k| ≤ K/N^2 →
      |conditionalError κ Z N 0 t k| ≤
        2*H*|t| *N^4*ε*Real.log (2*N)^7*Dk k^2 + H*|t| *N^(-120:ℝ) ∧
      |conditionalError κ Z N 0 t k| ≤ vectorConstant H 0 t*N^6*Dk k^2) := by
  intro Z
  let w := h.window.distribution Q zero_lt_one h.large 0 t
  have heq : Z = J.coordinates C (ε*N) N w.r w.ν (J.marked w) := rfl
  rw [heq]
  have hw := h.window.samples Q zero_lt_one h.large 0 t
  have hu := J.marked_unit w
  have hm := J.marked_measurable w
  have hr := J.marked_loss w h.window.bounds h.window.wide h.scale hw
  have hn := h.window.scale
  have hh := h.herm
  filter_upwards [J.regular_ae h.herm h.traceless h.nonzero,h.derivative,ae_brillouin_Dk,
    phase_quotient_bound S.two_le hh h.nonzero h.traceless (0*N^2) (t*N^3)]
    with k hk hd hD hf
  have hl := coordinate_nonnegative w.r w.ν J C ε N k hm hu
  refine ⟨(errorAngle_mean hl N 0 t k).trans (by norm_num),fun hp => ?_⟩
  have hh' : |k| ≤ N^(-2+1/10:ℝ) := by
    apply hp.trans
    rw [div_le_iff₀ (sq_pos_of_pos hn),←Real.rpow_natCast N 2,←Real.rpow_add hn]
    norm_num
    exact hK
  have hg := (hd hh').moments h.window.bounds h.constants hk h.window.wide h.scale h.log
    h.window.positive h.window.small hm hu hr
  exact ⟨time_discrepancy (hd hh') h.window.bounds h.constants hk h.window.wide
    h.scale h.log h.window.positive hm hu hr,
    errorAngle_quadratic hg hl hh h.nonzero h.traceless
      (zero_lt_one.trans_le h.constants.one) h.scale (by linarith [h.window.small]) hD hf⟩

theorem weighted (hK : 1 ≤ K) (hK' : K ≤ N^(1/10:ℝ)) (m : ℕ) (t : ℝ) :
    weightedCost κ N (meshWeight m 1)
      (J.relativeMean h.window.bounds h.window.positive N 0 t) ≤
      directCost H N ε t K m := by
  have ha := J.window_approximation h.window h.herm h.traceless h.nonzero h.constants h.large
    h.scale h.log hK hK' h.derivative 0 t
  have hn := h.window.scale
  have he := h.window.positive
  have hp := h.constants.one
  have hl : 0 ≤ Real.log (2*N) := zero_le_one.trans h.log
  have hv := vectorConstant_ge (zero_lt_one.trans_le hp) 0 t
  rw [conditional_mesh ha (J.window_deviation h.window 0 t)]
  have hz := weighted_zone (h:=1/N^12) (by positivity : 0 < K/N^2) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (conditionalError_measurable ha.measurable κ N 0 t) m (h.conditional hK' t)
  refine (div_le_div_of_nonneg_right hz (sq_nonneg _)).trans_eq ?_
  unfold directCost
  rw [Real.rpow_neg hn.le,show (120:ℝ) = (120:ℕ) by norm_num,Real.rpow_natCast]
  field_simp

end LatticeTest
end Kpz.ModeExclusion
