import Kpz.ThermalTransport.Integrated
import Kpz.ThermalTransport.Realization

/-!
# A finite time probe of the low-frequency spectral measure

Every frequency up to 1/(2T) retains at least half its amplitude
under averaging from zero to T. This estimate applies to an arbitrary
strongly continuous unitary group with its spectral resolution.
-/

noncomputable section

open MeasureTheory Filter Set Kpz.Setting Kpz.Yangian Kpz.ThermalCurrent Kpz.Rows
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ℝ → H →L[ℂ] H} {P : Set ℝ → H →L[ℂ] H}

/-- The time integral without the factor 1/T. -/
def timeSum (V : ℝ → H →L[ℂ] H) (T : ℝ) (x : H) := ∫ t in (0:ℝ)..T, V t x

namespace timeSum

variable (hv : Inputs.UGroup V)
include hv

theorem commute (T : ℝ) (M : H →L[ℂ] H) (hM : ∀ t x, M (V t x) = V t (M x)) (x : H) :
    M (timeSum V T x) = timeSum V T (M x) := by
  rw [timeSum,← M.intervalIntegral_comp_comm ((hv.cont x).intervalIntegrable _ _)]
  simp only [hM,timeSum]

theorem sub (T : ℝ) (x y : H) :
    timeSum V T (x-y) = timeSum V T x - timeSum V T y := by
  simp only [timeSum,map_sub]
  exact intervalIntegral.integral_sub ((hv.cont x).intervalIntegrable _ _)
    ((hv.cont y).intervalIntegrable _ _)

theorem norm_le {T : ℝ} (hT : 0 ≤ T) (x : H) :
    ‖timeSum V T x‖ ≤ T * ‖x‖ := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=T) (f:=fun t => V t x) (C:=‖x‖)
    (fun t _ => (hv.norm_map t x).le)).trans_eq ?_
  rw [sub_zero,abs_of_nonneg hT,mul_comm]

theorem boundary {x y : H} (h : ∀ t, HasDerivAt (fun u => V u y) (V t x) t) (T : ℝ) :
    ‖timeSum V T x‖ ≤ 2 * ‖y‖ := by
  rw [timeSum,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h t) ((hv.cont x).intervalIntegrable _ _)]
  exact (norm_sub_le ..).trans_eq (by rw [hv.norm_map,hv.norm_map,two_mul])

theorem projection (hp : Inputs.SpecRes V P) {T w : ℝ}
    (hT : 0 ≤ T) (hw : 0 ≤ w) (ht : T*w ≤ 1/2) (x : H) :
    T * ‖P (Icc (-w) w) x‖ ≤ 2 * ‖timeSum V T x‖ := by
  let B := Icc (-w) w
  have hb : MeasurableSet B := measurableSet_Icc
  let y := P B x
  have hu : ∀ t z, P B (V t z) = V t (P B z) := by
    intro t z
    have he := hp.comm hv (M:=V t) (fun u => by rw [← hv.add,← hv.add,add_comm]) hb
    exact (DFunLike.congr_fun he z).symm
  have h₁ : ‖timeSum V T y‖ ≤ ‖timeSum V T x‖ := by
    rw [show y = P B x from rfl,← commute hv T _ hu]
    exact hp.norm_le hb _
  have h₂ : ‖timeSum V T y - T • y‖ ≤ 1/2 * ‖y‖ * T := by
    have hf (t : ℝ) (h : t ∈ uIoc (0:ℝ) T) : ‖V t y - y‖ ≤ 1/2 * ‖y‖ := by
      rw [uIoc_of_le hT] at h
      have he := hp.norm_V_sub_proj_le hv hb hw (fun _ hm => abs_le.mpr hm) t x
      rw [abs_of_pos h.1] at he
      exact he.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right h.2 hw).trans ht) (norm_nonneg y))
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const hf
    rw [intervalIntegral.integral_sub ((hv.cont y).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,abs_of_nonneg hT] at hh
    exact hh
  have h₃ := norm_le_norm_sub_add (T • y) (timeSum V T y)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hT,norm_sub_rev] at h₃
  change T * ‖y‖ ≤ _
  linarith

end timeSum
end Kpz.ThermalTransport
