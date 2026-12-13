import Kpz.Profile.WaveContactDecay
import Kpz.Profile.WaveEnergyRows
import Kpz.Profile.WavePenalty
import Kpz.Profile.WaveAngleBoundary

/-!
# Absolute estimates outside the small momentum region

The scale used to linearize the logarithm can absorb the polynomial
size of the complex row energy. The resulting bound applies at every
rapidity and costs only a width logarithm. At larger momenta the
reciprocal correlation length supplies a second estimate retaining
the square of the dispersion.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}


namespace Angle

lemma outside_rate {s D u : ℝ} (hs : 2 ≤ s) (h : contactRate s u ≤ D^2) :
    1 ≤ 1200000*D^2*(s+|u|)^2*log (2*s) := by
  have hL := contact_log hs
  have hp := zero_lt_one.trans_le hL
  have h' : (0:ℝ) < s := by linarith
  have hv := (div_le_iff₀ (by positivity : 0 < 20096*(1+55*log (2*s))*(s+|u|)^2)).mp h
  refine hv.trans ?_
  calc
    _ = D^2*(s+|u|)^2*(20096*(1+55*log (2*s))) := by ring
    _ ≤ D^2*(s+|u|)^2*(1200000*log (2*s)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

lemma outside_defect {s D u M : ℝ} (hs : 2 ≤ s) (hm : 0 ≤ M)
    (h : contactRate s u ≤ D^2) :
    500*(log (2*s)+M+D^2*(s+|u|)^2)*M ≤
      10^9*D^2*(s+|u|)^2*log (2*s)*(log (2*s)+M)*M := by
  have hL := contact_log hs
  have h' : 1 ≤ log (2*s)*(log (2*s)+M) :=
    one_le_mul_of_one_le_of_one_le hL (by linarith)
  have hv := outside_rate hs h
  have hu := mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ log (2*s)+M)
  have ha := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ D^2*(s+|u|)^2)
  exact mul_le_mul_of_nonneg_right (by linarith) hm

end Angle

open scoped Matrix.Norms.L2Operator

namespace JointRows

variable [IsMarkovKernel κ]

theorem energy_prefactor (J : JointRows hS q Q κ) {s : ℝ} (hs : (d:ℝ) ≤ s) :
    2 * Innovation.complexBound Q * s^2 ≤ (2*s)^16 := by
  have hd : (2:ℝ) ≤ d := by exact_mod_cast S.two_le
  have hu := hd.trans hs
  have hp : 0 < s := by linarith
  have hq := J.probe_norm_le.trans hs
  have h₁ : (d:ℝ)+1 ≤ 2*s := by linarith
  unfold Innovation.complexBound Innovation.gramBound
  calc
    _ ≤ 2 * (49 * (4*4) * (12*s^4*(2*s)^4*s^2))*s^2 := by
      have hπ : π ≤ 4 := by linarith [pi_lt_d2]
      gcongr
    _ ≤ (2:ℝ)^16 * (s^12*2^4) := by
      have hm : 0 ≤ s^12 := by positivity
      linarith
    _ ≤ (2:ℝ)^16 * (s^12*s^4) := by gcongr
    _ = _ := by ring

namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)

open Angle

theorem contact_universal {i : RowIndex d} (hs : d ≤ i.2+1) {k : ℝ}
    (he : A.RowEnergy k i (2*Innovation.complexBound Q*Dk k^2*((i.2:ℝ)+1)^2))
    (u T : ℝ) (hT : 0 ≤ T) (hT' : T < 1) :
    let s := (i.2:ℝ)+1
    let M := -log (1-T)
    Integrable (fun w => Angle.defect (A.H (k,w) i u T)) (κ k) ∧
      ∫ w, |Angle.defect (A.H (k,w) i u T)| ∂κ k ≤
        500*(log (2*s)+M+Dk k^2*(s+|u|)^2)*M := by
  intro s M
  have hs' : (d:ℝ) ≤ s := by unfold s; exact_mod_cast hs
  have hs₁ : 2 ≤ s := by unfold s; exact_mod_cast S.two_le.trans hs
  have hp : 0 < s := by linarith
  have hL := contact_log hs₁
  have hM : 0 ≤ M := neg_nonneg.mpr (log_nonpos (by linarith) (by linarith))
  have ht : 1 ≤ (2*s)^16 := one_le_pow₀ (by linarith)
  have ht' : 0 < (2*s)^16 := by positivity
  have hB := Innovation.complexBound_nonneg Q
  have hK (t : ℝ) (_ : t ∈ Ioc 0 T) : ∫ w, A.penalty (k,w) i u t ∂κ k ≤ 2 := by
    simpa using integral_mono (A.penalty_integrable i u t k) (integrable_const (2:ℝ))
      (fun w => A.penalty_le (k,w) i u t)
  obtain ⟨hi,h⟩ := A.lift_boundary_at ht he (by positivity) u hT hT' hK
  have hg : 16*(2*Innovation.complexBound Q*Dk k^2*s^2)*(s+|u|)^2/(2*s)^16 ≤
      16*Dk k^2*(s+|u|)^2 := by
    rw [div_le_iff₀ ht']
    exact (le_of_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (J.energy_prefactor hs')
        (by positivity : 0 ≤ 16*Dk k^2*(s+|u|)^2))
  refine ⟨hi,h.trans ?_⟩
  rw [Real.log_div ht'.ne' (by linarith),Real.log_pow]
  push_cast
  apply mul_le_mul_of_nonneg_right _ hM
  change 8*((16*log (2*s)-log (1-T)+2)*2+
    16*(2*Innovation.complexBound Q*Dk k^2*s^2)*(s+|u|)^2/(2*s)^16) ≤ _
  unfold M at *
  linarith [show 0 ≤ Dk k^2*(s+|u|)^2 by positivity]

end Continuation
end JointRows
end Kpz.Profile.Cut
