import Kpz.Profile.WaveContactWindow
import Kpz.Profile.WaveContactTuning

/-!
# A quantitative test of the fusion formula

After averaging against either harmonic kernel the difference
between interior and fused rows costs the squared dispersion and
a twelfth power of the inverse scale. The cutoff in rapidity can
depend on the momentum because all natural radii are tested on one
set of full measure.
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

open Smear

attribute [local irreducible] pairPhase fused F

set_option maxRecDepth 4096

theorem fusion_test (hJ : J.Physical) (hq : trace q = 0)
    {N : ℝ} (hN : 10^8 ≤ N) :
    ∀ᵐ k ∂brillouin, ∀ i : RowIndex d, d ≤ i.2+1 → ((i.2:ℝ)+1)^8 ≤ N^9 →
      Dk k * ((i.2:ℝ)+1+3) ≤ 1/1000 →
    ∀ (j : Fin 2) (x : ℝ) (Z : Ω → ℂ), Measurable Z → (∀ z, ‖Z z‖ ≤ 1) →
      let t := 1-(N⁻¹)^400
      let g := fun u => Jet.Strip.density j t (u-x) *
        (∫ z, (Z z * (A.pairPhase (k,z) i u t - A.fused (k,z) i u)).im ∂κ k)
      Integrable g ∧ |∫ u, g u| ≤ 10^12 * (1+x^2) * ((N⁻¹)^12+Dk k^2) := by
  let t := 1-(N⁻¹)^400
  have hW : ∀ᵐ k ∂brillouin, ∀ i : RowIndex d, d ≤ i.2+1 → ((i.2:ℝ)+1)^8 ≤ N^9 →
      ∀ M : ℕ, 1 ≤ (M:ℝ) → Dk k^2 ≤ 1/10048/((i.2:ℝ)+1+M)^2 →
      ∀ (a b : ℝ) (F : ℝ → ℂ), -(M:ℝ) ≤ a → b ≤ M → b-a ≤ 1 →
        Measurable F → (∀ u ∈ Icc a b, ‖F u‖ ≤ 1) →
        (∫ z, ‖∫ u in Icc a b, F u *
          (A.pairPhase (k,z) i u t - A.fused (k,z) i u)‖^2 ∂κ k) ≤ ((N⁻¹)^30)^2 := by
    exact ae_all_iff.mpr fun i => ae_all_iff.mpr fun hs => ae_all_iff.mpr fun hs' =>
      ae_all_iff.mpr fun M => ae_all_iff.mpr fun hM => A.fusion_window hJ hq hN hM hs hs'
  obtain ⟨_,_,ht,ht',_⟩ := endpoint_scale hN
  have hp : 0 < N := by linarith
  filter_upwards [hW] with k hk i hs hs' hd j x Z hz hZ
  let M := fusionRadius N (Dk k)
  obtain ⟨hM,hu,he,hb⟩ := radius_price hN (Dk_nonneg k) (by simp : 1 ≤ (i.2:ℝ)+1) hd
  let w := fun z u => A.pairPhase (k,z) i u t - A.fused (k,z) i u
  obtain ⟨hi,h⟩ := integrated_error (w := w) (μ := κ k) (A.endpoint_measurable i t k)
    (A.endpoint_bounded i ht' k) (zero_lt_one.trans_le hM)
    ht ht'.2.le (by positivity : 0 < (N⁻¹)^30) (hk i hs hs' M hM he) j x hz hZ
  exact ⟨hi,h.trans (radius_loss (by linarith) hu hb x)⟩

end Continuation
end JointRows
end Kpz.Profile.Cut
