import Kpz.Profile.WaveFlat
import Kpz.Profile.WaveStripPair

/-!
# Analytic continuation of a family with orthogonal translates

The real vectors determine an analytic family in the spectral
Hilbert space. If their translates by any nonzero distance are
orthogonal to the entire real family, the same statement at complex
arguments follows by applying the identity theorem in both variables.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}


namespace ChargeSpectrum

variable {D : ChargeSpectrum q κ}

def inverse (D : ChargeSpectrum q κ) (h : Function.Surjective D.transform) :
    Lp ℂ 2 (brillouin ⊗ₘ κ) →L[ℂ] Hs d :=
  D.space.subtypeL.comp
    ((LinearIsometryEquiv.ofSurjective D.transform h).symm.toLinearIsometry.toContinuousLinearMap)

lemma inverse_mem (h : Function.Surjective D.transform) (y : Lp ℂ 2 (brillouin ⊗ₘ κ)) :
    D.inverse h y ∈ D.space :=
  ((LinearIsometryEquiv.ofSurjective D.transform h).symm y).property

lemma inverse_coefficient (h : Function.Surjective D.transform)
    {x : Hs d} (hx : x ∈ D.space) : D.inverse h (D.coefficient x) = x := by
  rw [D.coefficient_of_mem hx]
  let e := LinearIsometryEquiv.ofSurjective D.transform h
  exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)

lemma coefficient_inverse (h : Function.Surjective D.transform)
    (y : Lp ℂ 2 (brillouin ⊗ₘ κ)) : D.coefficient (D.inverse h y) = y := by
  rw [D.coefficient_of_mem (inverse_mem h y)]
  exact (LinearIsometryEquiv.ofSurjective D.transform h).apply_symm_apply y

variable [IsMarkovKernel κ]

theorem flat_strip {x : ℝ → Hs d} (hD : Function.Surjective D.transform)
    (hx : ∀ t, x t ∈ D.space)
    (K : StripKernel (fun u v => ⟪x u,x v⟫_ℂ))
    (V : AnalyticVersion (fun t => D.coefficient (x t)) strip)
    (hm : ∀ (u v : ℝ) (m : ℕ), 0 < m → ⟪x u,Sh (-(m:ℤ)) (x v)⟫_ℂ = 0)
    {z : ℂ} (hz : z ∈ strip) :
    ∀ᵐ k ∂brillouin,
      Integrable (fun w => ‖V.path (z,k,w)‖^2) (κ k) ∧
      ∫ w, ‖V.path (z,k,w)‖^2 ∂κ k ≤ 4 * π * ‖K.K (conj z) z‖ := by
  let y := fun w => D.inverse hD (V.value w)
  have hy : AnalyticOnNhd ℂ y strip := (D.inverse hD).comp_analyticOnNhd V.analytic
  have hr (t : ℝ) : y t = x t := by
    rw [show y t = D.inverse hD (V.value t) from rfl,V.real _ (strip_real _)]
    exact inverse_coefficient hD (hx t)
  have h₀ (m : ℕ) (hp : 0 < m) : ⟪y z,Sh (-(m:ℤ)) (y z)⟫_ℂ = 0 := by
    let Z : StripKernel (fun _ _ => 0) :=
      ⟨fun _ _ => 0,fun _ _ => rfl,fun _ _ => differentiableOn_const _,
        fun _ _ => differentiableOn_const _,continuousOn_const⟩
    have hq : AnalyticOnNhd ℂ (fun w => Sh (-(m:ℤ)) (y w)) strip :=
      (Sh (-(m:ℤ))).toLinearIsometry.toContinuousLinearMap.comp_analyticOnNhd hy
    have he := Z.pair hq hy (fun u v => by rw [hr,hr]; exact (hm v u m hp).symm)
      z hz (conj z) (strip_conj hz)
    rw [starRingEnd_self_apply] at he
    exact he.symm
  have ha : K.K (conj z) z = ⟪y z,y z⟫_ℂ := by
    have he := (K.transpose (g := fun u v => ⟪x v,x u⟫_ℂ) (fun _ _ => rfl)).pair hy hy
      (fun u v => by rw [hr,hr]) z hz (conj z) (strip_conj hz)
    rw [starRingEnd_self_apply] at he
    exact he
  have hd := flat_density (inverse_mem hD (V.value z)) h₀
  have hi : Integrable (fun p => ‖V.value z p‖^2) (brillouin ⊗ₘ κ) :=
    MemLp.integrable_norm_pow (p := 2) (by norm_num; exact Lp.memLp _) two_ne_zero
  filter_upwards [hd,Measure.ae_ae_of_ae_compProd (V.version z hz),
    ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).1] with k hk hv hki
  have h : (fun w => ‖V.value z (k,w)‖^2) =ᵐ[κ k] fun w => ‖V.path (z,k,w)‖^2 :=
    hv.mono fun w hw => congrArg (fun a : ℂ => ‖a‖^2) hw
  refine ⟨hki.congr h,?_⟩
  rw [ha,← integral_congr_ae h]
  rw [density,coefficient_inverse] at hk
  exact hk

end ChargeSpectrum
end Kpz.Profile.Cut
