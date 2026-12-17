import Kpz.ThermalTransport.TimeProbe
import Kpz.ThermalCurrent.Products
import Kpz.Singlet.UGen

/-!
# Time integrals of currents after averaging over rows

Two exact derivatives suffice. A cut identifies the change across
a row, and an independent primitive can replace the current by a
more convenient representative inside the averaged product.
-/

noncomputable section

open MeasureTheory Filter Set Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent Kpz.Rows
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ℝ → H →L[ℂ] H} {P : Set ℝ → H →L[ℂ] H}

variable {x y z : H}

theorem map_flow_derivative (M : H →L[ℂ] H)
    (hm : ∀ t u, M (V t u) = V t (M u))
    (h : ∀ t, HasDerivAt (fun r => V r y) (V t x) t) (t : ℝ) :
    HasDerivAt (fun r => V r (M y)) (V t (M x)) t := by
  have he (w : H) : M.restrictScalars ℝ w = M w := rfl
  simpa only [zero_apply,zero_add,he,hm] using
    (hasDerivAt_const t (M.restrictScalars ℝ)).clm_apply (h t)

theorem primitive_derivative (hv : Inputs.UGroup V)
    (h : Singlet.IsGen V y z) (t : ℝ) :
    HasDerivAt (fun r => V r ((-Complex.I) • y)) (V t z) t := by
  simpa only [Pi.smul_def,map_smul,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] using
    (h.hasDerivAt hv t).const_smul (-Complex.I)

theorem timeSum.cut (hv : Inputs.UGroup V) (R : Cut V x)
    {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ t, HasDerivAt (fun r => V r y) (V t (z-x)) t) :
    ‖timeSum V T x‖ ≤ T * ‖R.T z‖ + 2 * ‖R.b‖ + 2 * ‖y‖ := by
  have hr (t : ℝ) (v : H) : R.T (V t v) = V t (R.T v) :=
    DFunLike.congr_fun (R.commute t) v
  have h₀ := timeSum.boundary hv R.flux T
  have h₁ := timeSum.boundary hv (map_flow_derivative R.T hr h) T
  rw [map_sub] at h₁
  rw [timeSum.sub hv,norm_sub_rev] at h₀ h₁
  have h₂ := norm_le_norm_sub_add (timeSum V T x) (timeSum V T (R.T x))
  have h₃ := norm_le_norm_sub_add (timeSum V T (R.T x)) (timeSum V T (R.T z))
  linarith [norm_apply_le_of_norm_le_one R.T R.contraction y,timeSum.norm_le hv hT (R.T z)]

/-- A change of observable intertwining evolution and the row.
This includes the finite spatial Fourier sum and its normalization. -/
def mappedCut (R : Cut V x) (M : H →L[ℂ] H)
    (ht : ∀ t u, M (V t u) = V t (M u)) (hr : ∀ u, M (R.T u) = R.T (M u)) :
    Cut V (M x) where
  T := R.T
  b := M R.b
  contraction := R.contraction
  commute := R.commute
  flux := by
    have h := map_flow_derivative M ht R.flux
    rw [map_sub,hr] at h
    exact h

theorem timeSum.product (hv : Inputs.UGroup V) (R : ℕ → Cut V x)
    {C : ℝ} (hb : ∀ s : ℕ, 1 ≤ s → ‖(R s).b‖ ≤ C*(s:ℝ)^2)
    {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ t, HasDerivAt (fun r => V r y) (V t (z-x)) t)
    {L : List (ℕ × ℕ)} (hL : Valid L) :
    ‖timeSum V T x‖ ≤ T * ‖prodOp (fun s => (R s).T) L z‖ +
      2 * (C * cost L) + 2 * ‖y‖ := by
  obtain ⟨S,he,hs⟩ := Cut.costed_product R hb hL
  rw [← he]
  exact (timeSum.cut hv S hT h).trans (by gcongr)

end Kpz.ThermalTransport
