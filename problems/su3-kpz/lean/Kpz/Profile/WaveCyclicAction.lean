module

public import Kpz.Profile.WaveCyclic

/-!
# Action on the closed cyclic subspace

Equality with multiplication passes to Hilbert limits by taking
subsequences which converge pointwise almost everywhere. Thus the
formula on the continuous orbit determines the spectral action on
the whole subspace.
-/
@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory WeakDual
open scoped ComplexConjugate InnerProductSpace CompactlySupported ENNReal

namespace Kpz.Profile.Cut

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]


variable {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}


variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {π : X → Y}

theorem multiplier_limit {u v : ℕ → Lp ℂ 2 ν} {U V : Lp ℂ 2 ν} {F : Y → ℂ}
    (hu : Tendsto u atTop (𝓝 U)) (hv : Tendsto v atTop (𝓝 V))
    (h : ∀ n, ∀ᵐ y ∂ν, v n y = F y * u n y) :
    ∀ᵐ y ∂ν, V y = F y * U y := by
  obtain ⟨m,hm,he⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  obtain ⟨n,hn,hf⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hv.comp hm.tendsto_atTop)).exists_seq_tendsto_ae
  filter_upwards [he,hf,ae_all_iff.mpr h] with y hy hy' hg
  exact tendsto_nhds_unique hy'
    ((tendsto_const_nhds.mul (hy.comp hn.tendsto_atTop)).congr
      (fun i => (hg (m (n i))).symm))

namespace CyclicSpectrum

variable (D : CyclicSpectrum ρ e ν π)

lemma normalized :
    ∀ᵐ y ∂ν, D.transform ⟨e,cyclicSpace_generator ρ e⟩ y = 1 := by
  have he : orbit ρ e 1 = ⟨e,cyclicSpace_generator ρ e⟩ := by
    apply Subtype.ext
    change ρ 1 e = e
    rw [map_one,one_apply_eq_self]
  have h := D.formula 1
  rw [he] at h
  exact (ae_map_iff D.law.aemeasurable (p := fun y =>
      D.transform ⟨e,cyclicSpace_generator ρ e⟩ y = 1)
    (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable measurable_const)).mpr h
      |>.filter_mono (by rw [D.law.map_eq])

lemma orbit_action {f : C(X,ℂ)} {F : Y → ℂ} (hm : Measurable F)
    (h : (F ∘ π) =ᵐ[cyclicLaw ρ e] f) (g : C(X,ℂ)) :
    ∀ᵐ y ∂ν, D.transform (orbit ρ e (f*g)) y = F y * D.transform (orbit ρ e g) y := by
  let p (y : Y) := D.transform (orbit ρ e (f*g)) y = F y * D.transform (orbit ρ e g) y
  have hp : MeasurableSet {y | p y} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
      (hm.mul (Lp.stronglyMeasurable _).measurable)
  change ∀ᵐ y ∂ν, p y
  have he := ae_map_iff D.law.aemeasurable hp
  rw [D.law.map_eq] at he
  apply he.mpr
  filter_upwards [D.formula (f*g),D.formula g,h] with x hx hx' hf
  unfold p
  rw [hx,hx',show F (π x) = f x from hf]
  rfl

theorem action {f : C(X,ℂ)} {F : Y → ℂ} (hm : Measurable F)
    (h : (F ∘ π) =ᵐ[cyclicLaw ρ e] f) (v : cyclicSpace ρ e) :
    ∀ᵐ y ∂ν, D.transform ⟨ρ f v.val,cyclicSpace_invariant ρ e f _ v.2⟩ y =
      F y * D.transform v y := by
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp (orbit_dense ρ e v)
  let T (w : cyclicSpace ρ e) : cyclicSpace ρ e :=
    ⟨ρ f w.val,cyclicSpace_invariant ρ e f _ w.2⟩
  have hc : Continuous T := ((ρ f).continuous.comp continuous_subtype_val).subtype_mk _
  refine multiplier_limit (D.transform.continuous.continuousAt.tendsto.comp ht)
    ((D.transform.continuous.comp hc).continuousAt.tendsto.comp ht) (fun i => ?_)
  obtain ⟨g,hg⟩ := hs i
  have he : T (orbit ρ e g) = orbit ρ e (f*g) := by
    apply Subtype.ext
    change ρ f (ρ g e) = ρ (f*g) e
    rw [map_mul,mul_apply_eq_comp]
  simp only [Function.comp_apply,← hg,he]
  exact D.orbit_action hm h g

end CyclicSpectrum

end Kpz.Profile.Cut
