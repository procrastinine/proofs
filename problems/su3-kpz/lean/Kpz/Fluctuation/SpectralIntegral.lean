import Kpz.Fluctuation.Multipliers
import Kpz.Fluctuation.Propagation

/-!
# Averages in the charge representation

Integration of row actions can be performed before or after the
spectral transform. Testing against an arbitrary square-integrable
function gives a scalar integral to which Fubini's theorem applies.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open MeasureTheory ProbabilityTheory Kpz.Transport Kpz.Fibre Kpz.Profile.Cut
open scoped ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {q Q : Mat (Fin d)} {D : ChargeSpectrum Q κ} {f g : ℕ → ℝ × Ω → ℂ}
  {X Y Z : ℕ → Hs d}

variable {ι E : Type*} [MeasurableSpace ι] [MeasurableSpace E]
    {μ : Measure ι} [SFinite μ] {ν : Measure E} [SFinite ν]

lemma average_action (G : ι → Lp ℂ 2 ν) (V : Lp ℂ 2 ν)
    {P : ι → E → ℂ} {w : ι → ℝ} (hi : Integrable G μ)
    (hm : Measurable (Function.uncurry P)) (hw : Integrable w μ)
    (hb : ∀ i p, ‖P i p‖ ≤ w i)
    (he : ∀ i, ∀ᵐ p ∂ν, G i p = P i p * V p) :
    ∀ᵐ p ∂ν, (∫ i, G i ∂μ) p = (∫ i, P i p ∂μ) * V p := by
  let A := fun p => ∫ i, P i p ∂μ
  let W := fun p => A p * V p
  have hA : StronglyMeasurable A := hm.stronglyMeasurable.integral_prod_left'
  have hW : MemLp W 2 ν := by
    refine ((Lp.memLp V).norm.const_smul (∫ i, w i ∂μ)).mono'
      (hA.aestronglyMeasurable.mul (Lp.aestronglyMeasurable V)) (.of_forall fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_integral_le_of_norm_le hw (.of_forall fun i => hb i p)) (norm_nonneg _)
  suffices h : (∫ i, G i ∂μ) = hW.toLp W by rw [h]; exact hW.coeFn_toLp
  refine ext_inner_left ℂ fun U => ?_
  let H := fun p => ⟪U p,V p⟫_ℂ
  have hh : Integrable H ν := L2.integrable_inner U V
  have hmH : Measurable H :=
    (Lp.stronglyMeasurable U).measurable.inner (Lp.stronglyMeasurable V).measurable
  have ht : Integrable (Function.uncurry fun i p => P i p * H p) (μ.prod ν) := by
    refine (hw.mul_prod hh.norm).mono'
      ((hm.mul (hmH.comp measurable_snd)).aestronglyMeasurable) (.of_forall fun x => ?_)
    dsimp only [Function.uncurry]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _ _) (norm_nonneg _)
  rw [← integral_inner hi]
  calc
    _ = ∫ i, ∫ p, P i p * H p ∂ν ∂μ := by
      refine integral_congr_ae (.of_forall fun i => ?_)
      dsimp only
      rw [L2.inner_def]
      refine integral_congr_ae ((he i).mono fun p hp => ?_)
      dsimp only
      rw [hp,← smul_eq_mul,inner_smul_right]
    _ = _ := by
      rw [integral_integral_swap ht,L2.inner_def]
      refine integral_congr_ae (hW.coeFn_toLp.mono fun p hp => ?_)
      dsimp only
      rw [integral_mul_const,hp]
      change A p * ⟪U p,V p⟫_ℂ = ⟪U p,A p • V p⟫_ℂ
      rw [inner_smul_right]

omit [SFinite μ] in
lemma average_inside (hd : Function.Surjective D.transform) {G : ι → Hs d}
    (hi : Integrable G μ) (he : ∀ i, G i ∈ D.space) : (∫ i, G i ∂μ) ∈ D.space := by
  let T := (D.inverse hd).comp D.coefficient
  have h (i : ι) : T (G i) = G i := ChargeSpectrum.inverse_coefficient hd (he i)
  have hh := T.integral_comp_comm hi
  simp_rw [h] at hh
  exact hh.symm ▸ ChargeSpectrum.inverse_mem hd (D.coefficient (∫ i, G i ∂μ))


theorem multiplier_integral [IsMarkovKernel κ] (hd : Function.Surjective D.transform)
    {w : ι → ℝ} (hw : Integrable w μ)
    (T : ℕ → ι → Hs d →L[ℂ] Hs d) (P : ℕ → ι → ℝ × Ω → ℂ)
    (hT : ∀ N x, StronglyMeasurable (fun i => T N i x))
    (hP : ∀ N, Measurable (Function.uncurry (P N)))
    (hb : ∀ N i, ‖T N i‖ ≤ 1) (hu : ∀ N i p, ‖P N i p‖ = 1)
    (hp : ∀ᵐ i ∂μ, Propagates (fun N => T N i))
    (ha : ∀ N i, Diagonal D (T N i) (P N i))
    (hm : Measurable w)
    (hx : Inside D X) (hX : Strong X) :
    let G := fun N i => (w i:ℂ) • T N i (X N)
    (∃ C, Dominated μ G (fun i => |w i| * C)) ∧ Inside D (average μ G) ∧
      Multiplies D (fun N p => ∫ i, (w i:ℂ) * P N i p ∂μ) X (average μ G) := by
  obtain ⟨C,hC⟩ := hX.bounded
  let G := fun N i => (w i:ℂ) • T N i (X N)
  have hg : Dominated μ G (fun i => |w i| * C) := by
    refine ⟨hw.abs.mul_const _,fun N =>
      (((Complex.continuous_ofReal.measurable.comp hm).stronglyMeasurable).smul (hT N _)).aestronglyMeasurable,
      fun N => .of_forall fun i => ?_,hp.mono fun i hi => (hi hX).smul _⟩
    dsimp only [G]
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact ((T N i).le_of_opNorm_le (hb N i) _).trans ((one_mul _).le.trans (hC N))
  refine ⟨⟨C,hg⟩,fun N => average_inside hd (hg.integrable N)
    (fun i => D.space.smul_mem _ ((ha N i).stable _ (hx N))),fun N => ?_⟩
  unfold average
  rw [← D.coefficient.integral_comp_comm (hg.integrable N)]
  refine average_action _ _ (P := fun i p => (w i:ℂ) * P N i p)
    (D.coefficient.integrable_comp (hg.integrable N))
    (((Complex.continuous_ofReal.measurable.comp hm).comp measurable_fst).mul (hP N)) hw.abs
    (fun i p => by rw [norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs]) ?_
  intro i
  dsimp only [G]
  rw [map_smul,D.coefficient_of_mem ((ha N i).stable _ (hx N)),D.coefficient_of_mem (hx N)]
  filter_upwards [(ha N i).action ⟨_,hx N⟩,
    Lp.coeFn_smul (w i:ℂ) (D.transform ⟨_,(ha N i).stable _ (hx N)⟩)] with p he hs
  rw [hs,Pi.smul_apply,smul_eq_mul,he,mul_assoc]

theorem Preserves.integral [IsMarkovKernel κ] (hd : Function.Surjective D.transform)
    {w : ι → ℝ} (hw : Integrable w μ)
    (T : ℕ → ι → Hs d →L[ℂ] Hs d) (P : ℕ → ι → ℝ × Ω → ℂ)
    (hT : ∀ N x, StronglyMeasurable (fun i => T N i x))
    (hP : ∀ N, Measurable (Function.uncurry (P N)))
    (hb : ∀ N i, ‖T N i‖ ≤ 1) (hu : ∀ N i p, ‖P N i p‖ = 1)
    (hp : ∀ᵐ i ∂μ, Propagates (fun N => T N i))
    (ha : ∀ N i, Diagonal D (T N i) (P N i))
    (hm : Measurable w) :
    Preserves D (fun N p => ∫ i, (w i:ℂ) * P N i p ∂μ) := by
  intro X hx hX
  obtain ⟨⟨_,hg⟩,hy,hw⟩ := multiplier_integral hd hw T P hT hP hb hu hp ha hm hx hX
  exact ⟨_,hy,hg.strong,hw⟩

end Kpz.Fluctuation
