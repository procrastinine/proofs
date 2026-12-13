import Kpz.Profile.JetReference
import Kpz.Profile.JetVariation
import Kpz.Profile.WaveSmoothed
import Kpz.Profile.WaveLiftPhysical

/-!
# A single averaged estimate for the two fusion channels

The only error left with a sign is the difference of the paired and
fused multipliers, tested with one coefficient at all rapidities.
-/
noncomputable section
open Real Filter Set MeasureTheory ProbabilityTheory Matrix
open scoped ComplexConjugate Topology
namespace Kpz.Profile.Cut
open Kpz.LaxFamily Scatter.Cell Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {Ω : Type*} [MeasurableSpace Ω]
  {κ : Kernel ℝ Ω} [IsMarkovKernel κ] {J : JointRows hS q Q κ}

namespace JointRows.Continuation
open Jet
variable (A : J.Continuation)


def discrepancy (k : ℝ) (i : RowIndex d) (Z : Test Ω) (φ : Ω → ℝ) (t u : ℝ) :=
  ∫ z, (pairTest Z φ z * (A.pairPhase (k,z) i u t - A.fused (k,z) i u)).im ∂κ k

lemma discrepancy_int (k : ℝ) (i : RowIndex d) (Z : Test Ω) {φ : Ω → ℝ} (hφ : Measurable φ)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (u : ℝ) :
    Integrable (fun z => (pairTest Z φ z * (A.pairPhase (k,z) i u t - A.fused (k,z) i u)).im)
      (κ k) := by
  have hm := (pairTest_measurable Z hφ).mul
    ((A.endpoint_measurable i t k).comp (measurable_id.prodMk (measurable_const (a := u))))
  refine (integrable_const (2:ℝ)).mono' hm.im.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pairTest_bound _ _ _)).trans
    (A.endpoint_bounded i ht k z u)

variable {A} {k C L B t x : ℝ} {i : RowIndex d} {φ : Ω → ℝ}

theorem Regular.channel_integrals (h : A.Regular k)
    (hφ : Measurable φ) (hi : Integrable φ (κ k)) (ht : 0 < t) (ht' : t < 1)
    (Z : Test Ω) (u : ℝ)
    (hd : Integrable (fun z => Angle.defect (A.H (k,z) i u t)) (κ k))
    (hg : Integrable (fun z => (A.angle (k,z) i u - φ z)^2) (κ k))
    (hw : Integrable (fun z => A.risk (k,z) i u) (κ k)) :
    |Strip.sides (A.affineTest k i Z φ) t u - (A.realRows.response k Z).outward i.1 i.2 u -
      A.discrepancy k i Z φ t u| ≤
        (∫ z, |Angle.defect (A.H (k,z) i u t)| ∂κ k) +
        (∫ z, A.penalty (k,z) i u t ∂κ k) +
        24*(∫ z, (A.angle (k,z) i u - φ z)^2 ∂κ k) +
        2*(∫ z, A.risk (k,z) i u ∂κ k) := by
  obtain ⟨h₁,e₁⟩ := h.sides Z hφ hi ht ht' i u
  obtain ⟨h₂,e₂⟩ := A.parts_test k Z i u
  have h₃ := A.discrepancy_int k i Z hφ ⟨ht.le,ht'⟩ u
  have hp := A.penalty_integrable i u t k
  have hj := (hd.abs.add hp).add (hg.const_mul 24)
  have hb := hj.add (hw.const_mul 2)
  rw [e₁,←e₂,discrepancy,←integral_sub' h₁ h₂,←integral_sub' (h₁.sub h₂) h₃,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono ((h₁.sub h₂).sub h₃).norm hb ?_).trans ?_)
  · intro z
    dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    rw [Real.norm_eq_abs,pairTest,mul_assoc,Complex.im_ofReal_mul,←mul_sub,←mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Z.bound z)).trans
      (A.channel_estimate _ _ _ _ ((abs_of_pos ht).trans_lt ht'))
  · have hd' : Integrable (fun z => |Angle.defect (A.H (k,z) i u t)|) (κ k) := hd.abs
    have hp' := hd'.add hp
    have hg' : Integrable (fun z => 24 * (A.angle (k,z) i u - φ z)^2) (κ k) := hg.const_mul _
    have hw' : Integrable (fun z => 2 * A.risk (k,z) i u) (κ k) := hw.const_mul _
    rw [integral_add' (hp'.add hg') hw',integral_add' hp' hg',integral_add' hd' hp,
      integral_const_mul,integral_const_mul]

theorem Regular.channel (h : A.Regular k) (hl : A.LiftBound L k) (hr : A.RiskEstimate B k)
    (hv : A.Variation C k i x φ) (hφ : Measurable φ) (hi : Integrable φ (κ k))
    (ht : 0 < t) (ht' : t < 1) (Z : Test Ω) (u : ℝ) :
    let s := (i.2:ℝ)+1
    |Strip.sides (A.affineTest k i Z φ) t u - (A.realRows.response k Z).outward i.1 i.2 u -
      A.discrepancy k i Z φ t u| ≤
        L * Dk k^2 * (s+|u|)^2 * log (2*s)^5 * log (2*s/(1-t))^2 +
        L * Dk k^2 * (s+|u|)^2 * log (2*s)^5 +
        24*(C * Dk k^2 * (s+|u|+|x|)^2 * log (2*s) * (1+|u-x|)^2) +
        2*(B * Dk k^2 * (s+|u|)^2 * log (2*s)) := by
  intro s
  obtain ⟨hpen,hd,hdef⟩ := hl i u t ht.le ht'
  obtain ⟨hg,heg⟩ := hv u
  obtain ⟨hw,hew⟩ := hr i u
  refine (h.channel_integrals hφ hi ht ht' Z u hd hg hw).trans ?_
  exact add_le_add (add_le_add (add_le_add hdef hpen)
      (mul_le_mul_of_nonneg_left heg (by norm_num))) (mul_le_mul_of_nonneg_left hew (by norm_num))


end JointRows.Continuation
end Kpz.Profile.Cut
