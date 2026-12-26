import Kpz.Fluctuation.TimeAction
import Kpz.Profile.WaveLag
import Kpz.Profile.JetChord
import Kpz.Profile.SharpPhysical
import Kpz.Profile.WaveFrequencySignal

/-!
# Momentum density of the integrated current

The continuity equation puts the integrated current in the charge
space. Conditioning its spectral coefficient on momentum identifies
the density with the measured current signal at that momentum.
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

open Frequency

variable {x : Hs d}

lemma current_gradient (q : Mat (Fin d)) (t : ℝ) :
    qv q 0 - U t (qv q 0) = Nt q t - Sh (-1) (Nt q t) := by
  have h := U_qv_sub (q := q) 0 t
  rw [zero_sub,ShL_apply,ShL_apply,Sh_zero] at h
  exact (neg_sub _ _).symm.trans ((congrArg Neg.neg h).trans (neg_sub _ _))

omit [IsMarkovKernel κ] in
lemma current_mem (hJ : J.Physical) (t : ℝ) : Nt Q t ∈ J.spectrum.space :=
  ChargeSpectrum.gradient_mem ((hJ.time t).stable _ J.spectrum.charge) J.spectrum.charge
    (Nt_mem_H0 _) (current_gradient _ _)

lemma current_conditional (hJ : J.Physical) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) (t : ℝ) :
    ∀ᵐ k ∂brillouin, 2*(1-chargeCos q k t) =
      Dk k ^ 2 * J.spectrum.density (Nt Q t) k := by
  let y := qv Q 0
  let F := fun p => Angle.unit (t*J.ω p)
  have hy : y ∈ J.spectrum.space := J.spectrum.charge
  have hg : ∀ᵐ p ∂brillouin ⊗ₘ κ, J.spectrum.coefficient y p = 1 := by
    rw [J.spectrum.coefficient_of_mem hy]
    exact J.spectrum.normalized
  have hf : ∀ᵐ p ∂brillouin ⊗ₘ κ, J.spectrum.coefficient (U t y) p = F p := by
    rw [J.spectrum.coefficient_of_mem ((hJ.time t).stable _ hy)]
    filter_upwards [(hJ.time t).action ⟨y,hy⟩,J.spectrum.normalized] with p hp he
    refine hp.trans ?_
    simp only [F,Angle.unit,Complex.ofReal_mul,y,he,mul_one]
  have hd := ChargeSpectrum.gradient_density (F := F) (G := fun _ => 1)
    ((hJ.time t).stable _ hy) hy (Nt_mem_H0 t) (current_gradient Q t) hf hg
  filter_upwards [hd,J.marginal] with k hk hm
  have hw : Measurable (fun z => J.ω (k,z)) :=
    J.frequency.comp (measurable_const.prodMk measurable_id)
  rw [← hk.2,chargeCos_integral hH h0 ht,← hm,integral_map hw.aemeasurable (by fun_prop)]
  have hi := cosine_integrable (μ := κ k) (hw.mul_const t)
  rw [← show (∫ _ : Ω, (1:ℝ) ∂κ k) = 1 by simp,← integral_sub (integrable_const _) hi,
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [F]
  rw [norm_sub_rev,Cut.Jet.chord_one_sq,mul_comm t]

theorem current_density (hJ : J.Physical) (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) (t : ℝ) :
    ∀ᵐ k ∂brillouin, J.spectrum.density (Nt Q t) k = 2 * signal (Ik q k) |t| := by
  filter_upwards [current_conditional hJ hH h0 ht t,ae_brillouin_Dk] with k he hk
  have ha : chargeCos q k |t| = chargeCos q k t := by
    simpa using chargeCos_abs_time hH h0 ht k t 1
  have hb := departure_signal hd hH h0 ht k |t| (abs_nonneg _)
  change 1 - chargeCos q k |t| = _ at hb
  rw [ha] at hb
  apply mul_left_cancel₀ (pow_ne_zero 2 hk.ne')
  rw [← he,hb]
  ring

lemma current_upper (hd : 2 ≤ d) (hH : qᴴ = q) (h0 : q ≠ 0)
    (ht : trace q = 0) : ∃ C : ℝ, 0 < C ∧
      ∀ k t : ℝ, 2 * signal (Ik q k) |t| ≤ C * |t|^(4/3:ℝ) := by
  obtain ⟨C,_,_,hC,_,_,hu,_⟩ := exchange_current hd hH h0 ht
  refine ⟨4*(3*C+2),by positivity,fun k t => ?_⟩
  rcases (abs_nonneg t).eq_or_lt with he|he
  · rw [← he]
    have hl := signal_le hH h0 ht k 0
    rw [Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
    nlinarith
  linarith [signal_current hu hC.le hH h0 ht k _ he]

end Kpz.Fluctuation
