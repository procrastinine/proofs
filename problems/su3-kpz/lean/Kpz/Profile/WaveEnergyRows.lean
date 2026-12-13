import Kpz.Profile.WaveComplexRow
import Kpz.Profile.WaveCommonBounds

/-!
# A common full set for the complex phase estimates

For every physical representation the row estimate holds at all
complex arguments of the strip on one set of full momentum measure.
Schwarz reflection supplies the reciprocal estimate at the same time.
This suffices for testing the lifted phases by arbitrary bounded
spectral observables.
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


namespace JointRows
namespace Continuation

variable {J : JointRows hS q Q κ} (A : J.Continuation)


variable [IsMarkovKernel κ]

theorem complex_error_all (hJ : J.Physical) :
    ∀ᵐ k ∂brillouin, ∀ (i : RowIndex d) (z : ℂ), z ∈ strip →
      Integrable (fun w => ‖A.F (k,w) i z - 1‖^2) (κ k) ∧
      ∫ w, ‖A.F (k,w) i z - 1‖^2 ∂κ k ≤
        Innovation.complexBound Q * Dk k ^ 2 * ((i.2:ℝ)+1)^2 *
          ((i.2:ℝ)+1 + |z.re|)^2 / (1-2*|z.im|) := by
  refine ae_all_iff.mpr fun i => ?_
  let f := fun (k : ℝ) (z : strip) (w : Ω) => ‖A.F (k,w) i z - 1‖^2
  let b := fun (k : ℝ) (z : strip) => Innovation.complexBound Q * Dk k ^ 2 *
    ((i.2:ℝ)+1)^2 * ((i.2:ℝ)+1 + |(z:ℂ).re|)^2 / (1-2*|(z:ℂ).im|)
  have hm (k) (z : strip) : Measurable (f k z) := by
    have h : Measurable (fun w => A.F (k,w) i z) :=
      (A.measurable_fibre k i).comp measurable_prodMk_right
    exact (h.sub measurable_const).norm.pow_const _
  have hc (k : ℝ) (w : Ω) : Continuous (fun z => f k z w) := by
    have h : ContinuousOn (A.F (k,w) i) strip := (A.phase i (k,w)).analytic.continuousOn
    exact (((continuousOn_iff_continuous_domRestrict.mp h).sub continuous_const).norm.pow _)
  have hb (k) : Continuous (b k) := by
    have hr : Continuous (fun z : strip => |(z:ℂ).re|) :=
      (Complex.continuous_re.comp continuous_subtype_val).abs
    have hi : Continuous (fun z : strip => |(z:ℂ).im|) :=
      (Complex.continuous_im.comp continuous_subtype_val).abs
    have hden : Continuous (fun z : strip => 1 - 2 * |(z:ℂ).im|) :=
      continuous_const.sub (continuous_const.mul hi)
    have hne (z : strip) : 1 - 2 * |(z:ℂ).im| ≠ 0 := by
      have h : |(z:ℂ).im| < 1/2 := z.property
      linarith
    exact (continuous_const.mul ((continuous_const.add hr).pow 2)).div hden hne
  have h := simultaneous_bound (μ := brillouin) (fun k => κ k) f b (fun _ => univ) hm
    (fun _ _ _ => sq_nonneg _) hc hb (fun _ => isOpen_univ)
    (fun z => (A.complex_error hJ i z.property).mono fun k hk _ => hk)
  filter_upwards [h] with k hk z hz
  exact hk ⟨z,hz⟩ (mem_univ _)

theorem row_energy (hJ : J.Physical) :
    ∀ᵐ k ∂brillouin, ∀ i : RowIndex d,
      A.RowEnergy k i (2 * Innovation.complexBound Q * Dk k ^ 2 * ((i.2:ℝ)+1)^2) := by
  filter_upwards [A.complex_error_all hJ] with k hk i z hz
  obtain ⟨ha,ha'⟩ := hk i z hz
  obtain ⟨hb,hb'⟩ := hk i (conj z) (strip_conj hz)
  rw [Complex.conj_re,Complex.conj_im,abs_neg] at hb'
  refine ⟨ha.add hb,?_⟩
  unfold Angle.energy
  rw [integral_add ha hb]
  exact (add_le_add ha' hb').trans_eq (by ring)

theorem harmonic_tests (hJ : J.Physical) :
    ∀ᵐ k ∂brillouin, ∀ (i : RowIndex d) (Z : Jet.Test Ω),
      AnalyticOnNhd ℂ (fun w => ∫ z, (Z.z z:ℂ) * A.θ (k,z) i w ∂κ k) strip ∧
      ∀ t : ℝ, t < 1 → ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, |w.im| ≤ t/2 →
        Integrable (fun z => A.θ (k,z) i w) (κ k) ∧
        Integrable (fun z => (Z.z z:ℂ) * A.θ (k,z) i w) (κ k) ∧
        (∫ z, ‖A.θ (k,z) i w‖ ∂κ k) ≤ C * exp |w.re| ∧
        ‖∫ z, (Z.z z:ℂ) * A.θ (k,z) i w ∂κ k‖ ≤ C * exp |w.re| := by
  filter_upwards [A.row_energy hJ] with k hk i Z
  have hb : 0 ≤ 2 * Innovation.complexBound Q * Dk k ^ 2 * ((i.2:ℝ)+1)^2 := by
    have hp := Innovation.complexBound_nonneg Q
    positivity
  refine ⟨A.test_analytic (hk i) hb Z,fun t ht =>
    ⟨_,Angle.growthBound_pos (n := (i.2:ℝ)+1) hb ht,fun w hw => ?_⟩⟩
  have ha := A.lift_growth (hk i) hb hw ht
  have ht' := A.test_growth (hk i) hb Z hw ht
  exact ⟨ha.1,ht'.1,ha.2,ht'.2⟩

end Continuation
end JointRows
end Kpz.Profile.Cut
