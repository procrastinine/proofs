import Kpz.Fluctuation.LeftBlock
import Kpz.Fluctuation.TemporalGenerator

/-!
# From a phase estimate to a vector estimate

Acting on a normalized interval charge costs at most four times
the cut variance in squared norm. The factor is independent of
the interval length.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open MeasureTheory ProbabilityTheory Kpz.Transport Kpz.Fibre Kpz.Profile.Cut
open scoped ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {q Q : Mat (Fin d)} {D : ChargeSpectrum Q κ} {f g : ℕ → ℝ × Ω → ℂ}
  {X Y Z : ℕ → Hs d}

open Kpz.Profile.Gauge Kpz.Profile.Gauge.Shear Contact Contact.Scales Optical Scatter.Cell
open Kpz.ZeroMomentum

variable [IsMarkovKernel κ] {m : ℕ} {S : Kpz.LaxFamily.Setting m d}
  {hS : IsDefiningSU S} {J : JointRows hS q Q κ}
  {C : Cutoff} {ε t : ℝ} {B : ℝ}

omit [IsMarkovKernel κ] in
lemma coefficient_norm_sq {x : Hs d} (hx : x ∈ D.space) :
    ‖x‖^2 = ∫ p, ‖D.coefficient x p‖^2 ∂brillouin ⊗ₘ κ := by
  rw [← coefficient_norm hx]
  apply Complex.ofReal_injective
  have he : ⟪D.coefficient x,D.coefficient x⟫_ℂ = (‖D.coefficient x‖ : ℂ)^2 :=
    inner_self_eq_norm_sq_to_K _
  rw [← integral_complex_ofReal,Complex.ofReal_pow,← he,L2.inner_def]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

lemma scalar_estimate {a b z : ℂ} {r N : ℝ} (hr : 0 < r)
    (hz : r * ‖z‖ ≤ 2/N) :
    ‖a*z-b*z‖^2 ≤ (4/N^2) * (‖a-b‖^2 / r^2) := by
  rw [← sub_mul,norm_mul,mul_pow]
  have h := pow_le_pow_left₀ (mul_nonneg hr.le (norm_nonneg _)) hz 2
  rw [mul_pow,div_pow] at h
  calc
    _ ≤ ‖a-b‖^2 * ((2^2/N^2)/r^2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [le_div_iff₀' (by positivity)]
      exact h
    _ = _ := by ring

omit [IsMarkovKernel κ] in
lemma field_estimate (hy : Inside D Y) (hz : Inside D Z)
    (hf : Multiplies D f (field Q (leftStart L) L) Y)
    (hg : Multiplies D g (field Q (leftStart L) L) Z) (N : ℕ)
    (hi : Integrable (cutDensity (f N) (g N)) (brillouin ⊗ₘ κ)) :
    ‖Y N - Z N‖^2 ≤ 4 * cutVariance N κ (f N) (g N) := by
  let x := Y N-Z N
  rw [coefficient_norm_sq (D.space.sub_mem (hy N) (hz N))]
  have hd := Measure.ae_compProd_of_ae_fst κ
    (measurableSet_lt measurable_const Dk_continuous.measurable) ae_brillouin_Dk
  calc
    _ ≤ ∫ p, (4/(N:ℝ)^2) * cutDensity (f N) (g N) p ∂brillouin ⊗ₘ κ := by
      refine integral_mono_ae ((Lp.memLp (D.coefficient x)).norm.integrable_sq)
        (hi.const_mul _) ?_
      filter_upwards [hf N,hg N,hd,left_bound D L N,
        Lp.coeFn_sub (D.coefficient (Y N)) (D.coefficient (Z N))] with p h₁ h₂ hd hp he
      rw [map_sub,he,Pi.sub_apply,h₁,h₂]
      exact scalar_estimate hd hp
    _ = _ := by rw [integral_const_mul,cutVariance]; ring

def physical (d : ℕ) [NeZero d] (t : ℝ) (N : ℕ) := U (d:=d) ((N:ℝ)^3*t)

omit [IsMarkovKernel κ] in
lemma time_inside (hJ : J.Physical) (t : ℝ) (hx : Inside J.spectrum X) :
    Inside J.spectrum (fun N => physical d t N (X N)) :=
  fun N => (hJ.time _).stable _ (hx N)

omit [IsMarkovKernel κ] in
lemma time_multiplies (hJ : J.Physical) (t : ℝ) (hx : Inside J.spectrum X) :
    Multiplies J.spectrum (fun N => signalPhase (freeTime J N t)) X
      (fun N => physical d t N (X N)) := by
  intro N
  rw [J.spectrum.coefficient_of_mem (time_inside hJ t hx N),
    J.spectrum.coefficient_of_mem (hx N)]
  filter_upwards [(hJ.time ((N:ℝ)^3*t)).action ⟨_,hx N⟩] with p hp
  refine hp.trans ?_
  unfold signalPhase freeTime Angle.unit
  push_cast
  ring_nf

end Kpz.Fluctuation
