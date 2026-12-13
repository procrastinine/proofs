import Kpz.Profile.WaveSmearPhysical
import Kpz.Profile.WaveSmoothBound
import Kpz.Profile.WaveSmoothLoss

/-!
# The fused and paired rows after harmonic averaging

For small momenta we can choose the rapidity window on each fibre
without changing the strip height. The endpoint error, integrated
against either strip density, is quadratic in the translation
multiplier up to an arbitrarily small polynomial remainder.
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


open Smear

attribute [local irreducible] pairPhase fused F

def Smoothed (C N k : ℝ) : Prop :=
  let t := 1 - (N^(-10000:ℝ))^24
  ∀ i : RowIndex d, (i.2:ℝ)+1 ≤ 3*N →
    ∀ (j : Fin 2) (x : ℝ) (Z : Ω → ℂ), Measurable Z → (∀ z, ‖Z z‖ ≤ 1) →
      let g := fun u => Jet.Strip.density j t (u-x) *
        (∫ z, (Z z * (A.pairPhase (k,z) i u t - A.fused (k,z) i u)).im ∂κ k)
      Integrable g ∧ |∫ u, g u| ≤ C * (1+x^2) * (N^(-125:ℝ)+Dk k^2)

variable [IsMarkovKernel κ]

theorem smoothed (hJ : J.Physical) (hq : trace q = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ N : ℝ in atTop, ∀ᵐ k ∂brillouin,
      |k| ≤ N^(-2+1/10:ℝ) → A.Smoothed C N k := by
  obtain ⟨C,c,hC,hc,hc',h⟩ := A.smearing hJ hq
  let K := 2*envelope*C*4^24+16*π*envelope*(32/c^2)
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  filter_upwards [eventually_ge_atTop 2,windows_eventually hc] with N hN hn
  let t := 1 - (N^(-10000:ℝ))^24
  have hn' : 1 ≤ N := by linarith
  obtain ⟨hη,hη',ht,ht'⟩ := fusion_parameter hN
  have h₀ : 1-t ≤ (N^(-10000:ℝ))^24 := by unfold t; linarith
  have h₁ : ∀ᵐ k ∂brillouin, ∀ M : ℕ, 2 ≤ (M:ℝ) → ∀ i : RowIndex d,
      Dk k^2 ≤ c/(((i.2:ℝ)+1+M)^2) →
      ∀ (a b : ℝ) (F : ℝ → ℂ), -(M:ℝ) ≤ a → b ≤ M → b-a ≤ 1 →
        Measurable F → (∀ u ∈ Icc a b, ‖F u‖ ≤ 1) →
        (∫ z, ‖∫ u in Icc a b, F u *
          (A.pairPhase (k,z) i u t - A.fused (k,z) i u)‖^2 ∂κ k) ≤
          C * Dk k^2 * ((i.2:ℝ)+1+M)^24 * N^(-10000:ℝ) := by
    refine ae_all_iff.mpr fun M => ?_
    by_cases hM : 2 ≤ (M:ℝ)
    · exact (h.simultaneous (by linarith : 1 ≤ (M:ℝ)) ht' hη hη' h₀).mono
        fun _ hk _ => hk
    exact .of_forall fun _ hm => (hM hm).elim
  filter_upwards [h₁] with k hk hk'
  have hd := (Dk_le_abs k).trans hk'
  have hd' : Dk k^2 ≤ 1 := pow_le_one₀ (Dk_nonneg _)
    (hd.trans (Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num)))
  obtain ⟨M,hM,hM',he,hs⟩ := rapidity_window hn' hc hc' (Dk_nonneg k) (hn (Dk k) hd)
  intro i hi j x Z hz hZ
  have hs₀ : 1 ≤ (i.2:ℝ)+1 := by simp
  have h₂ := hk M hM i (hs _ hs₀ hi)
  have h₃ := localError_sq hC hn' hs₀ hi hM hM' hd'
  let w := fun z u => A.pairPhase (k,z) i u t - A.fused (k,z) i u
  obtain ⟨hint,hb⟩ := integrated_error (w := w) (μ := κ k) (A.endpoint_measurable i t k)
    (A.endpoint_bounded i ht' k) (by linarith : 0 < (M:ℝ))
    ht ht'.2.le (localError_pos hC hn')
    (fun a b F ha hb hab hm hf => (h₂ a b F ha hb hab hm hf).trans h₃) j x hz hZ
  refine ⟨hint,hb.trans ((total_loss hC hn' envelope_pos hM' he x).trans ?_)⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right 1 K) (by positivity)) (by positivity)

end Continuation
end JointRows
end Kpz.Profile.Cut
