import Kpz.ThermalPressure.TwoCharges
import Kpz.YangianBoundary.MicroscopicOverlap

/-!
# A single end measures the current overlap of any rational hierarchy

There is no need to vary the auxiliary representation. For every
temperature the Kubo variance of one transported spin determines the
current overlap. At infinite temperature its ordinary variance gives
the derivative.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open Kpz.Yangian.Thermodynamic
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet

variable {d N k m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {site i : RowIndex k}
    {α : Type} [Fintype α] [DecidableEq α] {A : Rep G α}
    {J I L : Type} [Fintype J] [Fintype I] [Fintype L]
    {D : ℕ} {b : ℂ}


open Set
namespace Kpz.ThermalPressure
open Kpz.ThermalDefect.Slots


variable (Q : RationalSquare V) (v : Fin N → ℝ) (x : Coeff m)

theorem endVariance_analytic (β : ℝ) : AnalyticAt ℝ (endVariance Q v x) β :=
  (analyticAt_const (v:=(2:ℝ))).mul ((Complex.reCLM.analyticAt _).comp
    (show AnalyticAt ℝ (atColour Q (affine Q 0 x) v) β from
      energy_analytic _ _ _ _ _ _))

lemma variance_ray (β : ℝ) :
    β^2 * endVariance Q v x β =
      G.Cadj / 2 * (β * x.val 0 * Q.susceptibility v 0 +
        G.Cadj / 2 * Q.moment v (β • x.val)) := by
  have e := spin_response Q v (fits (β • x)) (Q.cellEnergy (fits (β • x))) 0
  rw [← endColour,endColour_scale,bare_scale,← atColour_eval] at e
  have hr := congrArg Complex.re e
  change (((β:ℂ)^2 * atColour Q (affine Q 0 x) v β).re) =
    ((G.Cadj:ℂ)/4 * (((β * x.val 0:ℝ):ℂ) * ntr (V.act v * V.act v) +
     (G.Cadj:ℂ)/2 * (Q.moment v (β • x.val):ℂ))).re at hr
  have h2 : (2:ℂ) = ((2:ℝ):ℂ) := by norm_num
  have h4 : (4:ℂ) = ((4:ℝ):ℂ) := by norm_num
  rw [← Complex.ofReal_pow,h4,h2,← Complex.ofReal_div,← Complex.ofReal_div] at hr
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
    zero_mul,sub_zero] at hr
  rw [endVariance,Q.susceptibility_zero,ms,V.act_herm]
  linear_combination 2 * hr

variable (hv : V.act v ≠ 0)
include hv

theorem cut_variance (β : ℝ) :
    ThermalHierarchy.overlap (Q.moment v) G.Cadj x.val β =
      2 * Q.susceptibility v 0 * x.val 0 - (4 / G.Cadj * β) * endVariance Q v x β := by
  have S := Q.statics v hv
  by_cases h : β = 0
  · subst β
    rw [S.trace_overlap,mul_zero,zero_mul,sub_zero]
  have hp := S.casimir.ne'
  rw [S.potential.overlap_eq _ _ h]
  field_simp
  linear_combination 4 * variance_ray Q v x β

theorem cut_slope :
    deriv (ThermalHierarchy.overlap (Q.moment v) G.Cadj x.val) 0 =
      -(4 / G.Cadj) * endVariance Q v x 0 := by
  have hd := (endVariance_analytic Q v x 0).differentiableAt.hasDerivAt
  have hm := ((((hasDerivAt_id' (0:ℝ)).const_mul (4/G.Cadj)).fun_mul hd).const_sub
    (2 * Q.susceptibility v 0 * x.val 0)).deriv
  rw [funext (cut_variance Q v x hv)]
  simpa using hm

end Kpz.ThermalPressure
