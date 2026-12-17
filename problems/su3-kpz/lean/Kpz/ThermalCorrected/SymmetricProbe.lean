import Kpz.ThermalCorrected.FiniteResponse
import Kpz.ThermalTransport.Symmetry

/-!
# A pair of momentum fibres for the symmetrized current

Reversing time in the negative momentum fibre produces the frequency
reflection in the anticommutator. This construction remains valid
when the dynamics break reflection symmetry.
-/

noncomputable section
open MeasureTheory Filter Set Kpz.ThermalCurrent
open scoped Topology InnerProductSpace ENNReal

namespace Kpz.ThermalTransport

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : ℝ → H →L[ℂ] H} {P : Set ℝ → H →L[ℂ] H}

namespace timeSum

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {W : ℝ → K →L[ℂ] K}

open WithLp

def pairMotion (V : ℝ → H →L[ℂ] H) (W : ℝ → K →L[ℂ] K) (t : ℝ) :
    WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K) :=
  let e := prodContinuousLinearEquiv 2 ℂ H K
  e.symm.toContinuousLinearMap.comp (((V t).prodMap (W t)).comp e.toContinuousLinearMap)

omit [CompleteSpace H] [CompleteSpace K] in
theorem pair_apply (t : ℝ) (z : WithLp 2 (H × K)) :
    pairMotion V W t z = toLp 2 (V t z.fst,W t z.snd) := rfl

theorem pair_group (hv : Inputs.UGroup V) (hw : Inputs.UGroup W) :
    Inputs.UGroup (pairMotion V W) where
  zero := by
    apply ContinuousLinearMap.ext
    intro z
    rw [pair_apply,hv.zero,hw.zero,one_apply_eq_self,one_apply_eq_self,one_apply_eq_self]
    rfl
  add s t := by
    apply ContinuousLinearMap.ext
    intro z
    rw [pair_apply,hv.add,hw.add,mul_apply_eq_comp,mul_apply_eq_comp,mul_apply_eq_comp,
      pair_apply,pair_apply]
    rfl
  adj t := by
    apply ContinuousLinearMap.ext
    intro z
    apply ext_inner_right ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_left,pair_apply,pair_apply]
    simp only [prod_inner_apply,← hv.adj,← hw.adj,
      ContinuousLinearMap.adjoint_inner_left]
    rfl
  cont z := (prod_continuous_toLp 2 H K).comp ((hv.cont z.fst).prodMk (hw.cont z.snd))

theorem reversed_group (hv : Inputs.UGroup V) : Inputs.UGroup (fun t => V (-t)) where
  zero := by simpa using hv.zero
  add s t := by rw [neg_add,hv.add]
  adj t := hv.adj _
  cont x := (hv.cont x).comp continuous_neg

def symmetric {μ : ℝ → Measure ℝ} [∀ k, IsFiniteMeasure (μ k)] {k : ℝ}
    (F : Realization (μ k)) (G : Realization (μ (-k))) : Realization (symmetrize μ k) :=
  let U := pairMotion F.V (fun t => G.V (-t))
  let X : WithLp 2 (F.H × G.H) := ((Real.sqrt 2:ℂ)⁻¹) • toLp 2 (F.x,G.x)
  let hU := pair_group F.group (reversed_group G.group)
  let hP := (Inputs.spectral U hU).choose_spec
  { H := WithLp 2 (F.H × G.H)
    V := U
    P := (Inputs.spectral U hU).choose
    x := X
    group := hU
    spectral := hP
    measure := by
      symm
      refine hP.sm_eq_of_charFun _ _ fun t => ?_
      have h₁ := F.spectral.charFun_sm F.x t
      have h₂ := G.spectral.charFun_sm G.x (-t)
      rw [F.measure] at h₁
      rw [G.measure,charFun_neg] at h₂
      have hs : (Real.sqrt 2 : ℂ)^2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
      rw [charFun_symmetrize,h₁,h₂]
      unfold X U
      rw [map_smul,inner_smul_left,inner_smul_right,map_inv₀,Complex.conj_ofReal,← mul_assoc,
        ← pow_two,inv_pow,hs,pair_apply,prod_inner_apply]
      simp [div_eq_mul_inv,mul_comm] }

end timeSum
end Kpz.ThermalTransport
