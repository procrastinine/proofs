import Kpz.ModeExclusion.VariationPair

/-!
# Decorrelation of fine quadratic variations

Joint absolute continuity on any fixed pair of compact intervals,
relative to independent Brownian paths, is sufficient. The proof
uses orthogonality for the reference law and only a fourth moment
bound for the actual coupling.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


section

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {P : Measure U} {Q : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ν : Measure (U × V)} [IsProbabilityMeasure ν]
    {p q : ℕ → ℕ} {G : ∀ n, Fin (p n) → U → ℝ} {J : ∀ n, Fin (q n) → V → ℝ}

theorem variation_independent_limit
    (hf : MeasurePreserving Prod.fst ν P) (hs : MeasurePreserving Prod.snd ν Q)
    (hd : ν ≪ P.prod Q)
    (hg : ∀ n, Standard P (G n)) (hj : ∀ n, Standard Q (J n))
    (ha : ∀ n m i j, JointNormal P (G n i) (G m j))
    (hb : ∀ n m i j, JointNormal Q (J n i) (J m j))
    (hp : Tendsto p atTop atTop) (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => ∫ z, variation (G n) z.1 * variation (J n) z.2 ∂ν)
      atTop (𝓝 0) := by
  let X := fun n => variation (G n) ∘ (Prod.fst : U × V → U)
  let Y := fun n => variation (J n) ∘ (Prod.snd : U × V → V)
  have h₁ (n) : SquareBound (P.prod Q) (X n) := (hg n).control.lift measurePreserving_fst
  have h₂ (n) : SquareBound (P.prod Q) (Y n) := (hj n).control.lift measurePreserving_snd
  have h₃ (n) : SquareBound ν (X n) := (hg n).control.lift hf
  have h₄ (n) : SquareBound ν (Y n) := (hj n).control.lift hs
  refine weak_density (V:=fun n => X n * Y n) (M:=60) hd
    (fun n => (h₁ n).product_lp (h₂ n)) (fun n => (h₃ n).product_lp (h₄ n))
    (fun n => (h₁ n).product_second (h₂ n)) (fun n => (h₃ n).product_second (h₄ n))
    (fun m => ?_)
  have ht := (small_variation hg (hg m) (fun n => ha n m) hp).mul
    (small_variation hj (hj m) (fun n => hb n m) hq)
  rw [zero_mul] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [← integral_prod_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    simp only [Pi.mul_apply,Function.comp_apply,X,Y]
    ring)

end

/-- A sequence of pairs of groups represented on the same two compact
path spaces. Both marginal meshes are allowed to move with n. Only
eventual equality is needed after rescaling to a fixed time. -/
def CompactGroups (p : ℕ → ℕ) (b : ℕ → ℝ) : Prop :=
  ∃ (U V : Type) (_ : MeasurableSpace U) (_ : MeasurableSpace V)
    (P : Measure U) (Q : Measure V) (ν : Measure (U × V))
    (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q) (_ : IsProbabilityMeasure ν)
    (G : ∀ n, Fin (p n) → U → ℝ) (J : ∀ n, Fin (p n) → V → ℝ),
      MeasurePreserving Prod.fst ν P ∧ MeasurePreserving Prod.snd ν Q ∧ ν ≪ P.prod Q ∧
      (∀ n, Standard P (G n)) ∧ (∀ n, Standard Q (J n)) ∧
      (∀ n m i j, JointNormal P (G n i) (G m j)) ∧
      (∀ n m i j, JointNormal Q (J n i) (J m j)) ∧
      ∀ᶠ n in atTop, b n = ∫ z, variation (G n) z.1 * variation (J n) z.2 ∂ν

theorem CompactGroups.vanish {p : ℕ → ℕ} {b : ℕ → ℝ}
    (h : CompactGroups p b) (hp : Tendsto p atTop atTop) :
    Tendsto b atTop (𝓝 0) := by
  obtain ⟨U,V,mU,mV,P,Q,ν,hP,hQ,hν,G,J,hf,hs,hd,hg,hj,ha,hb,he⟩ := h
  exact (variation_independent_limit hf hs hd hg hj ha hb hp hp).congr' (he.mono fun _ h => h.symm)

end Kpz.ModeExclusion
