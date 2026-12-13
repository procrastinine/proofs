import Kpz.Profile.WaveSmearGradient
import Kpz.Profile.WaveFused

/-!
# Comparing the paired and fused multipliers after integration

The only estimate needed away from equal rapidity is an inner-product
bound in the full tracial space. An averaged moment of a smeared cut
retains a factor of its full norm. Abel summation transfers this gain
to almost every momentum fibre.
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

variable [IsMarkovKernel κ] {a b B η M ρ t : ℝ} {i : RowIndex d} {f : ℝ → ℂ}

theorem row_difference (hJ : J.Physical) (hq : trace q = 0)
    (i : RowIndex d) (u t : ℝ) (ht : |t| < 1) (c : ℂ) :
    c • rowDifference Q i u t ht.le ∈ J.spectrum.space ∧
      ∀ᵐ p ∂brillouin ⊗ₘ κ, J.spectrum.coefficient (c • rowDifference Q i u t ht.le) p =
        c * (A.pairPhase p i u t - A.fused p i u) := by
  have hx := A.paired_charge hJ hq i u t ht
  rw [J.normalized] at hx
  have hy := A.fused_charge i u
  refine ⟨J.spectrum.space.smul_mem _ (J.spectrum.space.sub_mem hx.1 hy.1),?_⟩
  have hs := Lp.coeFn_smul c (J.spectrum.coefficient (rowDifference Q i u t ht.le))
  rw [map_smul]
  filter_upwards [hx.2,hy.2,hs,
    Lp.coeFn_sub (J.spectrum.coefficient (pairedRows i u t ht.le (qv Q 0)))
      (J.spectrum.coefficient (pairedRows i u 1 (by simp) (qv Q 0)))] with p hx' hy' h h'
  rw [h,Pi.smul_apply,smul_eq_mul,rowDifference,map_sub,h',Pi.sub_apply,hx',hy']
  rfl

theorem integrated_difference (hJ : J.Physical) (hq : trace q = 0)
    (i : RowIndex d) (ht : |t| < 1) (hw : Window a b M f) (hF : ∀ u, ‖f u‖ ≤ 1) :
    let x := ∫ u in Icc a b, f u • rowDifference Q i u t ht.le
    x ∈ J.spectrum.space ∧ ∀ᵐ p ∂brillouin ⊗ₘ κ, J.spectrum.coefficient x p =
      ∫ u in Icc a b, f u * (A.pairPhase p i u t - A.fused p i u) := by
  intro x
  have hi := hw.row_integrable ht.le Q i
  have hv (u : ℝ) := A.row_difference hJ hq i u t ht (f u)
  refine ⟨ChargeSpectrum.integral_mem hi (fun u => (hv u).1),?_⟩
  refine ChargeSpectrum.integral_coefficient (D := J.spectrum) hi
    (F := fun u p => f u * (A.pairPhase p i u t - A.fused p i u)) ?_
    (C := 2) ?_ (fun u => (hv u).2)
  · exact (hw.measurable.comp measurable_fst).mul
      ((A.measurable_pairPhase i t).sub (A.measurable_fused i))
  · intro u p
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hF u)).trans
      ((norm_sub_le _ _).trans (by rw [A.pairPhase_norm _ _ _ ht]; linarith [A.fused_bound p i u]))

theorem smear_estimate_of_bounded (hJ : J.Physical) (hq : trace q = 0)
    {ht : t ∈ Ico (0:ℝ) 1} (hg : Separated Q i t B η ht)
    (hB : 0 ≤ B) (hη : 0 < η) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hr : Rate Q i M B ρ) (hw : Window a b M f) (hF : ∀ u, ‖f u‖ ≤ 1) :
    ∀ᵐ k ∂brillouin, Dk k^2 ≤ ρ →
      (∫ z, ‖∫ u in Icc a b, f u *
        (A.pairPhase (k,z) i u t - A.fused (k,z) i u)‖^2 ∂κ k) ≤
        Dk k^2 * (16*π*(6*B^2*η)/ρ) := by
  have hx := A.integrated_difference hJ hq i (interior_parameter ht) hw hF
  have hz := hr.gradient hw (interior_parameter ht).le J.traceless
  have hy : ∀ᵐ p ∂brillouin ⊗ₘ κ, J.spectrum.coefficient 0 p = 0 := by
    rw [map_zero]
    exact Lp.coeFn_zero ℂ 2 _
  have h := ChargeSpectrum.gradient_estimate (D := J.spectrum)
    (F := fun p => ∫ u in Icc a b, f u * (A.pairPhase p i u t - A.fused p i u))
    (G := fun _ => 0) hx.1 (J.spectrum.space.zero_mem) hz.1 hz.2 hx.2 hy
    hρ hρ' (B := 6*B^2*η) (hg.moment hB hη hρ hr hw)
  filter_upwards [h] with k hk hk'
  simpa only [zero_sub,norm_neg] using (hk hk').2

theorem smear_estimate (hJ : J.Physical) (hq : trace q = 0)
    {ht : t ∈ Ico (0:ℝ) 1} (hg : Separated Q i t B η ht)
    (hB : 0 ≤ B) (hη : 0 < η) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hr : Rate Q i M B ρ) (hw : Window a b M f) :
    ∀ᵐ k ∂brillouin, Dk k^2 ≤ ρ →
      (∫ z, ‖∫ u in Icc a b, f u *
        (A.pairPhase (k,z) i u t - A.fused (k,z) i u)‖^2 ∂κ k) ≤
        Dk k^2 * (16*π*(6*B^2*η)/ρ) := by
  let g := (Icc a b).indicator f
  have hi (u : ℝ) (hu : u ∈ Icc a b) : g u = f u := indicator_of_mem hu f
  have hF (u : ℝ) : ‖g u‖ ≤ 1 := by
    by_cases hu : u ∈ Icc a b
    · rw [hi _ hu]
      exact hw.size u hu
    · rw [show g u = 0 from indicator_of_notMem hu f,norm_zero]
      exact zero_le_one
  have hw' : Window a b M g :=
    ⟨hw.left,hw.right,hw.width,hw.measurable.indicator measurableSet_Icc,fun u _ => hF u⟩
  have he (p : ℝ × Ω) :
      (∫ u in Icc a b, g u * (A.pairPhase p i u t - A.fused p i u)) =
        ∫ u in Icc a b, f u * (A.pairPhase p i u t - A.fused p i u) :=
    setIntegral_congr_fun measurableSet_Icc (fun u hu => by rw [hi _ hu])
  have hs := A.smear_estimate_of_bounded hJ hq hg hB hη hρ hρ' hr hw' hF
  simp_rw [he] at hs
  exact hs

end Continuation
end JointRows
end Kpz.Profile.Cut
