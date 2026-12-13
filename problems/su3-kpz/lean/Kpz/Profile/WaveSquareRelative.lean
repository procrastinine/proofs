module

public import Kpz.Profile.WaveSquareAlignment

/-!
# Relative rotational invariance of a pair of frames

To identify a projection it suffices to fix one of the frames and
rotate the other, provided this preserves the distribution of their
overlap. Averaging over the rotation eliminates both frames without
any measurable choice of their complements.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {n d p : ℕ}
  {E : Ω → Matrix (Fin d) (Fin n) ℂ} {M : Ω → Matrix (Fin d) (Fin p) ℂ}

lemma entries_prod (he : Measurable (entries E)) (hm : Measurable (entries M)) :
    Measurable (entries (fun x => (E x)ᴴ * M x)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable (fun x => ((E x)ᴴ * M x) i j)
  simp only [Matrix.mul_apply,conjTranspose_apply]
  exact Finset.measurable_sum _ fun r _ =>
    (continuous_star.measurable.comp ((he.eval (a:=r)).eval (a:=i))).mul
      ((hm.eval (a:=r)).eval (a:=j))

lemma entries_rotate {R : Ω → Group d}
    (hr : Measurable R) (hm : Measurable (entries M)) :
    Measurable (entries (fun x => (R x).val * M x)) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  change Measurable (fun x => ((R x).val * M x) i j)
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun r _ => ((measurable_entry i r).comp hr).mul
    ((hm.eval (a:=r)).eval (a:=j))

theorem map_average {Y Ξ : Type*} [MeasurableSpace Y] [MeasurableSpace Ξ]
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {τ : Measure Y}
    {f : Ω → Y} {H : Ω × Ξ → Y} (hm : Measurable H)
    (hr : ∀ u, μ.map (fun x => H (x,u)) = μ.map f)
    (hi : ∀ᵐ x ∂μ, ν.map (fun u => H (x,u)) = τ) : μ.map f = τ := by
  ext s hs
  let t := H ⁻¹' s
  have ht : MeasurableSet t := hm hs
  have eq := (Measure.prod_apply_symm (μ:=μ) (ν:=ν) ht).symm.trans (Measure.prod_apply ht)
  have h₁ (u : Ξ) : μ ((fun x => (x,u)) ⁻¹' t) = μ.map f s := by
    have hf : Measurable (fun x => H (x,u)) := hm.comp (measurable_id.prodMk measurable_const)
    rw [← hr u,Measure.map_apply hf hs]
    rfl
  have h₂ : ∀ᵐ x ∂μ, ν ((fun u => (x,u)) ⁻¹' t) = τ s := by
    filter_upwards [hi] with x hx
    have hf : Measurable (fun u => H (x,u)) := hm.comp (measurable_const.prodMk measurable_id)
    rw [← hx,Measure.map_apply hf hs]
    rfl
  rw [lintegral_congr_ae h₂] at eq
  simp only [h₁,lintegral_const,measure_univ,mul_one] at eq
  exact eq

theorem Marginal.of_relative (he : Measurable (entries E)) (hm : Measurable (entries M))
    (hi : ∀ᵐ x ∂μ, (E x)ᴴ * E x = 1 ∧ (M x)ᴴ * M x = 1)
    (hr : ∀ U : Group d, μ.map (entries (fun x => (E x)ᴴ * (U.val * M x))) =
      μ.map (entries (fun x => (E x)ᴴ * M x))) :
    Marginal μ (fun x => (E x)ᴴ * M x) d := by
  obtain ⟨x₀,hw,hv⟩ := hi.exists
  let H := fun z : Ω × Group d => entries (overlap (E z.1) (M z.1)) z.2
  have hE : Measurable (entries (fun z : Ω × Group d => E z.1)) := he.comp measurable_fst
  have hM : Measurable (entries (fun z : Ω × Group d => M z.1)) := hm.comp measurable_fst
  have hU : Measurable (entries (fun z : Ω × Group d => z.2.val * M z.1)) :=
    entries_rotate (R:=fun z : Ω × Group d => z.2) measurable_snd hM
  have hH : Measurable H := entries_prod hE hU
  refine ⟨entries_prod he hm,E x₀,M x₀,hw,hv,map_average (ν:=haar d) hH hr ?_⟩
  filter_upwards [hi] with x hx
  exact intrinsic hx.1 hx.2 hw hv

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
