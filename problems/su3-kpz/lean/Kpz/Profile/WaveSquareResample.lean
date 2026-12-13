import Kpz.Profile.WaveSquareIndependent

/-!
# Resampling the first label

On a product of Haar lines an unused coordinate can be integrated
separately. The tail observable may depend on the entire sublist.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {L : List ι} {i : ι}

lemma plane_countable (n : ℕ) [NeZero n] : SecondCountableTopology (Plane (Fin n)) :=
  (show Topology.IsInducing (fun P : Plane (Fin n) => fun i j => P.val i j)
    from ⟨rfl⟩).secondCountableTopology

theorem resample (hi : i ∉ L)
    (F : Plane (Fin n) → (ι → Plane (Fin n)) → ℂ)
    (hc : Continuous (Function.uncurry F))
    (hl : ∀ P p q, (∀ j ∈ L, p j = q j) → F P p = F P q) :
    (∫ p, F (p i) p ∂ArrayLaw n ι) =
      ∫ p, ∫ P, F P p ∂lineLaw n ∂ArrayLaw n ι := by
  classical
  have := plane_countable n
  let μ := ArrayLaw n ι
  let f (p : ι → Plane (Fin n)) (j : ι) := if j ∈ L then p j else basePlane n
  have hf : Continuous f := by
    refine continuous_pi fun j => ?_
    by_cases hj : j ∈ L
    · simp only [f,hj,↓reduceIte]
      exact continuous_apply j
    simp only [f,hj,↓reduceIte]
    exact continuous_const
  have hm : MeasurePreserving (fun p : ι → Plane (Fin n) => p i) μ (lineLaw n) :=
    measurePreserving_eval (fun _ => lineLaw n) i
  have hind : IndepFun f (fun p => p i) μ := by
    refine independent_sublists (L := L) (M := [i]) hf.measurable hm.measurable
      ?_ (fun _ _ h => h i (by simp)) (by simpa)
    intro p q h
    funext j
    by_cases hj : j ∈ L <;> simp [f,hj,h]
  let g (p : (ι → Plane (Fin n)) × Plane (Fin n)) := F p.2 p.1
  have hg : Continuous g := hc.comp continuous_swap
  have he : MeasurePreserving (fun p => (f p,p i)) μ ((μ.map f).prod (lineLaw n)) :=
    ⟨hf.measurable.prodMk hm.measurable, by
      rw [hind.map_prod_eq_prod_map_map hf.measurable.aemeasurable
        hm.measurable.aemeasurable,hm.map_eq]⟩
  have hs (P p) : F P (f p) = F P p := hl P _ _ (fun j hj => by simp [f,hj])
  have ha := (integral_map he.measurable.aemeasurable (μ := μ)
    hg.aestronglyMeasurable)
  rw [he.map_eq,integral_prod g (Coherent.integrable_cont hg)] at ha
  rw [integral_map hf.measurable.aemeasurable
    (hg.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)] at ha
  simpa only [g,hs] using ha.symm

theorem resample_rotated (hi : i ∉ L)
    (F G : Plane (Fin n) → (ι → Plane (Fin n)) → ℂ)
    (hc : Continuous (Function.uncurry F)) (hg : Continuous (Function.uncurry G))
    (hl : ∀ P p q, (∀ j ∈ L, p j = q j) → F P p = F P q)
    (ht : ∀ᵐ p ∂ArrayLaw n ι, ∃ U : unitaryGroup (Fin n) ℂ,
      ∀ᵐ P ∂lineLaw n, F P p = G (rotatePlane U P) p) :
    (∫ p, F (p i) p ∂ArrayLaw n ι) =
      ∫ P, ∫ p, G P p ∂ArrayLaw n ι ∂lineLaw n := by
  have := plane_countable n
  rw [resample hi F hc hl,integral_integral_swap (Coherent.integrable_cont hg)]
  apply integral_congr_ae
  filter_upwards [ht] with p hp
  obtain ⟨U,hU⟩ := hp
  have h₀ : Continuous (fun P => G P p) := hg.comp (continuous_id.prodMk continuous_const)
  have hu : MeasurePreserving (rotatePlane U) (lineLaw n) (lineLaw n) :=
    orbitLaw_invariant _ U
  exact (integral_congr_ae hU).trans ((integral_map hu.measurable.aemeasurable
    h₀.aestronglyMeasurable).symm.trans (congrArg (fun μ => ∫ P, G P p ∂μ) hu.map_eq))

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
