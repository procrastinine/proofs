import Kpz.Fluctuation.RegularizedTime
import Kpz.Fluctuation.TemporalGenerator
import Kpz.Fluctuation.CutoffLimit

/-!
# The cutoff exponential in the joint spectrum

For the lattice spectral representative of an interval field, the
exponential of the integrated limiting rows acts by the one-time phase.
This identifies the vector approximating physical evolution.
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


theorem rowAverage_acts (hJ : J.Physical) (C : Cutoff) (he : 0 < ε)
    (i : Fin (d-1)) (o : Bool) :
    Acts J.spectrum (averagedRow J C ε i o) (rowAverage hS C he i o) := by
  intro X hx hX
  obtain ⟨⟨_,hg⟩,hy,hw⟩ := average_image hJ C he i o hx hX
  refine ⟨_,hy,hw,hg.strong,hg.vec_integral (row_integrable hS C i o he hX.vec) ?_⟩
  filter_upwards [ae_restrict_mem measurable_upper] with p hp
  obtain ⟨hv,hv'⟩ := row_varying hS i o he hp tendsto_const_nhds hX
  exact ⟨hv.smul (unitWeight C d p:ℂ),(hv.vec_smul _).trans (congrArg (_ • ·) hv')⟩

theorem imaginaryRow_acts (hJ : J.Physical) (C : Cutoff) (he : 0 < ε)
    (i : Fin (d-1)) :
    Acts J.spectrum (fun N w => (phaseIntegral J i (N*ε) (unitWeight C d) w:ℂ))
      (imaginaryRow hS C he i) := by
  have ha := ((rowAverage_acts hJ C he i true).add
    ((rowAverage_acts hJ C he i false).smul (-1))).smul (-Complex.I/2)
  simpa only [imaginaryRow,neg_one_smul,← sub_eq_add_neg] using
    ha.congr (phase_as_average J C i ε)

theorem generator_acts (hJ : J.Physical) (C : Cutoff) (he : 0 < ε) (t : ℝ) :
    Acts J.spectrum (fun N w => (oneTime J C N ε t w:ℂ) * Complex.I)
      (((t:ℂ) * Complex.I) • regularized hS C ε) := by
  have ha := Acts.sum univ (V:=imaginaryRow hS C he)
    (F:=fun i N w => (phaseIntegral J i (N*ε) (unitWeight C d) w:ℂ))
    (fun i _ => imaginaryRow_acts hJ C he i)
  rw [regularized,dite_eq_left he,smul_smul]
  refine (ha.smul _).congr (fun N w => ?_)
  simp only [oneTime,← Finset.mul_sum,Complex.ofReal_mul,Complex.ofReal_sum,
    Complex.ofReal_div,Complex.ofReal_inv]
  ring

theorem cutoffTime_acts (hJ : J.Physical) (C : Cutoff) (he : 0 < ε) (t : ℝ) :
    Acts J.spectrum (fun N => signalPhase (oneTime J C N ε t)) (cutoffTime hS C ε t) :=
  (generator_acts hJ C he t).exp (oneTime_preserves hJ C he t) (oneTime_bound J C ε t)

theorem cutoffTime_left (hd : 2 ≤ d) (hJ : J.Physical) (hP : S.h = swapM)
    (hh : q.IsHermitian) (ht : trace q = 0) (hq : q ≠ 0) (C : Cutoff) (t : ℝ) (hL : Sized L) :
    let x := linearField (located_left hL) hL J.traceless
    Tendsto (fun ε => cutoffTime hS C ε t x) (𝓝[>] (0:ℝ)) (𝓝 (flow hd t x)) := by
  let hX := strong_field (located_left hL) hL J.traceless
  change Tendsto (fun ε => cutoffTime hS C ε t hX.vec) _ (𝓝 (flow hd t hX.vec))
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let : NeZero (d-1) := ⟨by omega⟩
  filter_upwards [left_approximation hJ hP hh ht hq C t hL (half_pos hδ),
    self_mem_nhdsWithin] with ε hy he
  obtain ⟨Y,hy,hY,hg,ha⟩ := hy
  have hw := (cutoffTime_acts hJ C (show 0 < ε from he) t).identify
    (left_inside J.spectrum L) hX hy hY hg
  rw [← hw,dist_comm,dist_eq_norm,flow_apply,evolution_vec]
  exact lt_of_le_of_lt (le_of_tendsto ((physical_strong hd t hX).vec_distance hY)
    (ha.mono fun _ hn => hn.le)) (half_lt_self hδ)


theorem cutoffTime_left_field (hd : 2 ≤ d) (hS : IsDefiningSU S) (hP : S.h = swapM)
    (hh : qᴴ = q) (ht : trace q = 0) (C : Cutoff) (t : ℝ) (hL : Sized L) :
    let x := linearField (located_left hL) hL ht
    Tendsto (fun ε => cutoffTime hS C ε t x) (𝓝[>] (0:ℝ)) (𝓝 (flow hd t x)) := by
  dsimp only
  by_cases hq : q = 0
  · subst q
    have hz : linearField (located_left hL) hL ht = 0 := by
      apply norm_eq_zero.mp
      refine tendsto_nhds_unique (strong_field (located_left hL) hL ht).vec_norm ?_
      simp only [field_zero,norm_zero]
      exact tendsto_const_nhds
    simp only [hz,map_zero]
    exact tendsto_const_nhds
  let : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨κ,hκ,J,hJ⟩ := exists_physical hS hP (show q.IsHermitian from hh) hq ht
  let c := (Real.sqrt (chi q):ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (chi_pos hh hq)).ne'
  have hv : linearField (located_left hL) hL ht =
      c • linearField (located_left hL) hL J.traceless := by
    rw [linearField,linearField,← Strong.vec_smul]
    refine Strong.vec_congr _ _ fun N => ?_
    change _ = c • field (c⁻¹ • q) _ _ N
    rw [field_smul,smul_inv_smul₀ hc]
  simp only [hv,map_smul]
  exact (cutoffTime_left hd hJ hP hh ht hq C t hL).const_smul c

theorem cutoffTime_interval (hd : 2 ≤ d) (hS : IsDefiningSU S) (hP : S.h = swapM)
    (hh : qᴴ = q) (ht : trace q = 0) (C : Cutoff) (t : ℝ)
    {b : ℕ → ℤ} (hb : Located b) (hL : Sized L) :
    Tendsto (fun ε => cutoffTime hS C ε t (linearField hb hL ht)) (𝓝[>] (0:ℝ))
      (𝓝 (flow hd t (linearField hb hL ht))) := by
  let hc := hb.sub (located_left hL)
  have he : linearField hb hL ht = shift d hc (linearField (located_left hL) hL ht) := by
    rw [shift_interval,linearField,linearField]
    exact Strong.vec_congr _ _ fun N => by simp only [field,add_sub_cancel]
  simp only [he,shift_time,cutoffTime_shift]
  exact ((shift d hc).continuous.tendsto _).comp
    (cutoffTime_left_field hd hS hP hh ht C t hL)

theorem cutoffTime_limit (hd : 2 ≤ d) (hS : IsDefiningSU S) (hP : S.h = swapM)
    (C : Cutoff) (t : ℝ) {x : Space d} (hx : LinearProbe x) :
    Tendsto (fun ε => cutoffTime hS C ε t x) (𝓝[>] (0:ℝ)) (𝓝 (flow hd t x)) := by
  obtain ⟨b,L,hb,hL,l,rfl⟩ := hx
  induction l with
  | nil =>
    simp only [Pulse.sumField_nil,map_zero]
    exact tendsto_const_nhds
  | cons p l ih =>
    simp only [Pulse.sumField_cons,map_add]
    exact (cutoffTime_interval hd hS hP p.herm (trace_zero p.centered) C t hb
      ⟨p.length,p.scales⟩).add ih


end Kpz.Fluctuation
