import Kpz.Profile.WaveOriginRows
import Kpz.Profile.WaveStripRows
import Kpz.Profile.WaveTime

/-!
# Comparing the fundamental row with the translated time evolution

The difference of the two tracial vectors vanishes to first order.
The charge spectrum expresses the same difference as a difference
of two scalar multipliers.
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

variable [NeZero (d-1)] (J : JointRows hS q Q κ)

def sourceDifference (t : ℝ) :=
  J.spectrum.coefficient (rectangularRows S hS (0,0) t (qv Q 0) - Sh (-1) (U t (qv Q 0)))

theorem sourceDifference_zero (hP : S.h = swapM) :
    J.sourceDifference 0 = 0 ∧ HasDerivAt J.sourceDifference 0 0 := by
  have hv := fundamental_translation hS hP J.hermitian J.traceless
  have hu := Kpz.Setting.hasDerivAt_U_qv (q := Q) 0 0
  rw [zero_sub,Bond.U_zero] at hu
  constructor
  · rw [sourceDifference,hv.1,Bond.U_zero,sub_self,map_zero]
  · let L := (Sh (-1) : Hs d ≃ₗᵢ[ℂ] Hs d).toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
    have hd : HasDerivAt (fun t => Sh (-1) (U t (qv Q 0)))
        (Sh (-1) (jv Q (-1) - jv Q 0)) 0 :=
      L.hasFDerivAt.comp_hasDerivAt _ hu
    have he := hv.2.sub hd
    rw [sub_self] at he
    have hc := (J.spectrum.coefficient.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt _ he
    rw [map_zero] at hc
    exact hc

namespace Continuation

variable {J} (A : J.Continuation)

theorem sourceDifference_value (hJ : J.Physical) (t : ℝ) :
    ∀ᵐ p ∂brillouin ⊗ₘ κ, J.sourceDifference t p =
      A.F p (0,0) t - Kpz.Setting.ph p.1 1 * Complex.exp ((t:ℂ) * J.ω p * Complex.I) := by
  have hm := (hJ.time t).stable _ J.spectrum.charge
  have he := J.spectrum.translate ⟨_,hm⟩
  have hx := J.coefficient_row (0,0) t
  rw [J.normalized] at hx
  simp only [sourceDifference,map_sub]
  filter_upwards [hx,A.agree (0,0) t,he,(hJ.time t).charge_value,
    Lp.coeFn_sub (J.spectrum.coefficient (rectangularRows S hS (0,0) t (qv Q 0)))
      (J.spectrum.coefficient (Sh (-1) (U t (qv Q 0))))] with p hp ha hs ht hv
  rw [hv,Pi.sub_apply,hp,ha,J.spectrum.coefficient_of_mem (J.spectrum.shift _ hm)]
  exact congrArg (fun z => J.F p (0,0) t - z)
    (hs.trans (congrArg (Kpz.Setting.ph p.1 1 * ·) ht))

end Continuation
end JointRows
end Kpz.Profile.Cut
