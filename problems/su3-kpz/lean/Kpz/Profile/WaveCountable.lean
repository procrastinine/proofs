module

public import Kpz.Profile.WaveState

/-!
# Countable coordinates for a cyclic spectral representation

The full character space need not be metrizable. Choose continuous
functions whose vectors form a dense sequence in the cyclic orbit.
Their evaluations determine every multiplier almost everywhere.
Choosing approximants by the first sufficiently close vector makes
the recovered multiplier jointly measurable in any parameter for
which the vector is strongly measurable.
-/
@[expose] public section

noncomputable section

open Filter Topology Set MeasureTheory WeakDual
open scoped ComplexConjugate InnerProductSpace CompactlySupported ENNReal

namespace Kpz.Profile.Cut

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]


variable {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}


section Countable

/-- A countable family of evaluations suffices on a separable orbit. -/
def DenseCoordinates (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) (a : ℕ → C(X,ℂ)) : Prop :=
  ∀ f : C(X,ℂ), ∀ ε > 0, ∃ i, dist (ρ f e) (ρ (a i) e) < ε

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem dense_coordinates [TopologicalSpace.SeparableSpace H]
    (ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)) (e : H) :
    ∃ a, DenseCoordinates ρ e a := by
  let W := Set.range fun f => ρ f e
  have : Nonempty W := ⟨_,0,rfl⟩
  obtain ⟨x,hx⟩ := TopologicalSpace.exists_dense_seq W
  choose a ha using (fun i => (x i).property)
  refine ⟨a,fun f ε hε => ?_⟩
  obtain ⟨i,hi⟩ := hx.exists_dist_lt ⟨_,f,rfl⟩ hε
  exact ⟨i,by rw [show ρ (a i) e = (x i).val from ha i]; exact hi⟩

def evaluations (a : ℕ → C(X,ℂ)) (x : X) : ℕ → ℂ := fun i => a i x

omit [CompactSpace X] [T2Space X] in
lemma measurable_evaluations (a : ℕ → C(X,ℂ)) : Measurable (evaluations a) :=
  Measurable.of_eval fun i => (a i).continuous.measurable

variable [IsProbabilityMeasure (cyclicLaw ρ e)]

lemma cyclicLaw_norm (f : C(X,ℂ)) :
    eLpNorm f 2 (cyclicLaw ρ e) = ENNReal.ofReal ‖ρ f e‖ := by
  have h := congrArg (RCLike.re (K := ℂ)) (cyclicLaw_inner ρ e f f)
  rw [← norm_sq_eq_re_inner,← norm_sq_eq_re_inner] at h
  have hn := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  rw [← hn,ofReal_norm,Lp.eNorm_def]
  exact (eLpNorm_congr_ae (ContinuousMap.coeFn_toLp _ f)).symm

lemma cyclicLaw_ae_limit {f : C(X,ℂ)} {g : ℕ → C(X,ℂ)}
    (h : ∀ n, dist (ρ f e) (ρ (g n) e) < (1/2:ℝ)^n) :
    ∀ᵐ x ∂cyclicLaw ρ e, Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  let F (n : ℕ) (x : X) := ‖g n x - f x‖ₑ
  have hm (n : ℕ) : Measurable (F n) :=
    (((g n).continuous.sub f.continuous).measurable).eNorm
  have hb (n : ℕ) : ∫⁻ x, F n x ∂cyclicLaw ρ e ≤ (ENNReal.ofReal (1/2))^n := by
    change (∫⁻ x, ‖(g n - f) x‖ₑ ∂cyclicLaw ρ e) ≤ _
    rw [← eLpNorm_one_eq_lintegral_eNorm (g n - f).continuous.aestronglyMeasurable]
    refine (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
    rw [cyclicLaw_norm,← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2),map_sub,
      sub_apply,← dist_eq_norm,dist_comm]
    exact ENNReal.ofReal_le_ofReal (h n).le
  have hi : (∫⁻ x, ∑' n, F n x ∂cyclicLaw ρ e) ≠ ∞ := by
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    refine ne_of_lt ((tsum_le_tsum hb).trans_lt ?_)
    rw [ENNReal.tsum_geometric,ENNReal.inv_lt_top]
    exact tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr (by norm_num : (1/2:ℝ) < 1))
  filter_upwards [ae_lt_top (Measurable.tsum hm) hi] with x hx
  exact tendsto_iff_eNorm_sub_tendsto_zero.mpr
    (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne)

variable {Y : Type*} [MeasurableSpace Y] {a : ℕ → C(X,ℂ)}

theorem DenseCoordinates.represent (ha : DenseCoordinates ρ e a)
    (f : Y → C(X,ℂ)) (hm : StronglyMeasurable fun y => ρ (f y) e) :
    ∃ F : (ℕ → ℂ) × Y → ℂ, Measurable F ∧
      ∀ y, ∀ᵐ x ∂cyclicLaw ρ e, F (evaluations a x,y) = f y x := by
  classical
  have h (n : ℕ) (y : Y) := ha (f y) ((1/2:ℝ)^n) (by positivity)
  let index (n : ℕ) (y : Y) := Nat.find (h n y)
  have hi (n : ℕ) : Measurable (index n) :=
    measurable_find (h n) fun i =>
      measurableSet_lt ((hm.dist stronglyMeasurable_const).measurable) measurable_const
  let g (n : ℕ) (p : (ℕ → ℂ) × Y) := p.1 (index n p.2)
  have hg (n : ℕ) : StronglyMeasurable (g n) := by
    have he : Measurable (fun p : (ℕ → ℂ) × ℕ => p.1 p.2) :=
      measurable_from_prod_countable_left measurable_pi_apply
    exact (he.comp (measurable_fst.prodMk ((hi n).comp measurable_snd))).stronglyMeasurable
  refine ⟨fun p => limUnder atTop (fun n => g n p),
    (StronglyMeasurable.limUnder hg).measurable,fun y => ?_⟩
  have hc := cyclicLaw_ae_limit (ρ := ρ) (e := e) (g := fun n => a (index n y))
    (f := f y) (fun n => Nat.find_spec (h n y))
  exact hc.mono fun x hx => hx.limUnder_eq

end Countable
end Kpz.Profile.Cut
