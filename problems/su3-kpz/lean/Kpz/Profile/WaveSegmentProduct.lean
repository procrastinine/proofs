import Kpz.Profile.WaveSegmentStep

/-!
# Applying the one-line estimate behind an independent product
-/

noncomputable section

open Matrix Real MeasureTheory Filter Kpz.Profile.Scatter
open scoped Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne


open Square Square.Rotation Groups


namespace Rail

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {X : Type} [MeasurableSpace X]
  {L : List ι} {i : ι} {U : Rotation.Group n} {A : Operator n} {z : ℂ} {s : ι → RowLabel} {b p t : ℝ}

lemma independent_step {f : (ι → Line n) → X} {g : X × Line n → ℝ}
    {h : (ι → Line n) → ℝ} (hl : i ∉ L) (hf : Measurable f)
    (hs : ∀ p q, (∀ i ∈ L, p i = q i) → f p = f q)
    (hg : Measurable g) (hg₀ : ∀ p P, 0 ≤ g (f p,P)) (hh : Integrable h (ArrayLaw n ι))
    (hb : ∀ p, Integrable (fun P => g (f p,P)) (lineLaw n) ∧
      (∫ P, g (f p,P) ∂lineLaw n) ≤ h p) :
    Integrable (fun p => g (f p,p i)) (ArrayLaw n ι) ∧
      (∫ p, g (f p,p i) ∂ArrayLaw n ι) ≤ ∫ p, h p ∂ArrayLaw n ι := by
  let μ := ArrayLaw n ι
  let ν := lineLaw n
  let ρ := (μ.map f).prod ν
  have hi : MeasurePreserving (fun p : ι → Line n => p i) μ ν :=
    measurePreserving_eval (fun _ => lineLaw n) i
  have hx := independent_sublists (L := L) (M := [i]) hf hi.measurable hs
    (fun _ _ h => h i (by simp)) (by simpa using hl)
  let w := fun p : ι → Line n => (f p,p i)
  have hw : MeasurePreserving w μ ρ :=
    ⟨hf.prodMk hi.measurable,(hx.map_prod_eq_prod_map_map hf.aemeasurable hi.aemeasurable).trans
      (congrArg (Measure.prod (μ.map f)) hi.map_eq)⟩
  let v := Prod.map f (id : Line n → Line n)
  have hv : MeasurePreserving v (μ.prod ν) ρ :=
    MeasurePreserving.prod ⟨hf,rfl⟩ (MeasurePreserving.id ν)
  have hm := (hg.comp hv.measurable).stronglyMeasurable
  have hk : Integrable (g ∘ v) (μ.prod ν) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun p => (hb p).1,hh.mono' hm.norm.integral_prod_right'.aestronglyMeasurable ?_⟩
    filter_upwards with x
    change ‖∫ P, ‖g (f x,P)‖ ∂ν‖ ≤ h x
    rw [Real.norm_of_nonneg (integral_nonneg fun P => norm_nonneg _)]
    simp_rw [Real.norm_of_nonneg (hg₀ x _)]
    exact (hb x).2
  have he := integral_map (f := g) hw.aemeasurable hg.aestronglyMeasurable
  have ht := integral_map (f := g) hv.aemeasurable hg.aestronglyMeasurable
  rw [hw.map_eq] at he
  rw [hv.map_eq] at ht
  refine ⟨(hw.integrable_comp hg.aestronglyMeasurable).mpr
    ((hv.integrable_comp hg.aestronglyMeasurable).mp hk),?_⟩
  change (∫ x, g (w x) ∂μ) ≤ ∫ x, h x ∂μ
  rw [← he,ht]
  change (∫ x, (g ∘ v) x ∂μ.prod ν) ≤ _
  rw [integral_prod _ hk]
  exact integral_mono hk.integral_prod_left hh fun x => (hb x).2

end Rail

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
