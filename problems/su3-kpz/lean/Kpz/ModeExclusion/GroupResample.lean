import Kpz.ModeExclusion.Quadrangle

/-!
# Resampling a whole group at one cost

Resample only the initial noise on the reference group. A change
in the observed group requires a bad localization event in one
of the two copies. The fourth moments then give an inverse sixth
power estimate for the group covariance.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace Kpz.ModeExclusion

open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ}
variable {r : ℝ≥0}


namespace Growth

variable {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    {P : Measure U} {Q : Measure V} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {v : ℝ≥0} {p : ℕ} {x R a C : ℝ}

theorem resample_variation {X : U × V → ℝ} {Y : V → ℝ}
    (hx : SquareBound (P.prod Q) X) (hy : SquareBound Q Y)
    {E : Set (U × V)} (he : MeasurableSet E) {G : U × V → Prop}
    (hg : ∀ᵐ z ∂P.prod Q, z ∉ E → G z)
    (hs : ∀ (u : U) (i j : V), G (u,i) → G (u,j) → X (u,i) = X (u,j))
    (hc : R^12 * (P.prod Q).real E ≤ C) :
    R^6 * |∫ z, X z * Y z.2 ∂P.prod Q| ≤ 120 + 2*C := by
  let ν := (P.prod Q).prod Q
  let old : (U × V) × V → U × V := fun z => (z.1.1,z.2)
  let fresh : (U × V) × V → U × V := Prod.fst
  have ho : MeasurePreserving old ν (P.prod Q) :=
    (measurePreserving_fst (μ:=P) (ν:=Q)).prod (MeasurePreserving.id Q)
  have hf : MeasurePreserving fresh ν (P.prod Q) := measurePreserving_fst
  have hy' : MeasurePreserving (Prod.snd : (U × V) × V → V) ν Q := measurePreserving_snd
  let B := (old ⁻¹' E) ∪ (fresh ⁻¹' E)
  have hb := (ho.measurable he).union (hf.measurable he)
  have hB : R^12 * ν.real B ≤ 2*C := by
    have h₀ : ν.real B ≤ (P.prod Q).real E + (P.prod Q).real E := by
      refine (measureReal_union_le _ _).trans (le_of_eq ?_)
      simp only [measureReal_def,ho.measure_preimage he.nullMeasurableSet,
        hf.measure_preimage he.nullMeasurableSet]
    exact (mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ R^12)).trans (by linarith)
  let F := X * (Y ∘ Prod.snd)
  let W := (X ∘ fresh) * (Y ∘ Prod.snd)
  have ha : ∀ᵐ z ∂ν, z ∉ B → (F ∘ old) z = W z := by
    filter_upwards [ho.quasiMeasurePreserving.ae hg,hf.quasiMeasurePreserving.ae hg]
      with z hz hz' h
    exact congrArg (· * Y z.2)
      (hs _ _ _ (hz (fun h₁ => h (Or.inl h₁))) (hz' (fun h₂ => h (Or.inr h₂))))
  have h₁ : SquareBound (P.prod Q) (Y ∘ Prod.snd) := hy.lift measurePreserving_snd
  have h₂ : MemLp (F ∘ old) 2 ν := (hx.product_lp h₁).comp_measurePreserving ho
  have h₃ : MemLp W 2 ν := (hx.lift hf).product_lp (hy.lift hy')
  have h₄ : raw ν (F ∘ old) 2 ≤ 60 := (hx.lift ho).product_second (hy.lift hy')
  have h₅ : raw ν W 2 ≤ 60 := (hx.lift hf).product_second (hy.lift hy')
  have hp := raw_perturbation (n:=1) hb ha
    (by simpa only [pow_one] using h₂.integrable (by norm_num))
    (by simpa only [pow_one] using h₃.integrable (by norm_num))
    h₂.integrable_sq h₃.integrable_sq (R^3)
  have hF : HasLaw F ((P.prod Q).map F) (P.prod Q) :=
    ⟨(hx.product_lp h₁).aemeasurable,rfl⟩
  have h₆ : raw ν (F ∘ old) 1 = ∫ z, X z * Y z.2 ∂P.prod Q := by
    simpa only [raw,pow_one,F,Pi.mul_apply,Function.comp_apply] using
      ((hF.comp ho.hasLaw).identDistrib hF).integral_eq
  have h₇ : raw ν W 1 = 0 := by
    simp only [raw,pow_one,W,Pi.mul_apply,Function.comp_apply,fresh,ν,integral_prod_mul,hy.mean,mul_zero]
  rw [h₆,h₇,sub_zero,← pow_mul,← pow_mul,mul_one] at hp
  exact hp.trans ((add_le_add (add_le_add h₄ h₅) hB).trans (by norm_num))

/-- The physical interval occupied by the reference group is [0,r].
The other group is inside [x,x+r]. Arbitrary endpoint pairs suffice. -/
structure GroupSheet (P : Measure U) (Q : Measure V) (p : ℕ) (v : ℝ≥0)
    (x r C : ℝ) where
  initial : U × V → ℝ → ℝ
  landscape : U → ℝ → ℝ → ℝ
  height : U × V → ℝ → ℝ
  sample : Fin p → U × V → ℝ
  source : Fin p → V → ℝ
  input : Standard Q source
  output : Standard (P.prod Q) sample
  increments : ∀ i, ∃ a b : Set.Icc x (x+r), ∃ d : ℝ, ∀ ω,
    sample i ω = d * (height ω a - height ω b)
  outside : ∀ u i j, ∃ b c,
    (∀ y ≤ 0, initial (u,j) y = initial (u,i) y + b) ∧
    (∀ y ≥ r, initial (u,j) y = initial (u,i) y + c)
  formula : ∀ᵐ ω ∂P.prod Q,
    Transition (initial ω) (landscape ω.1) (height ω) x r ∧ Quadrangle (landscape ω.1)
  brownian : BrownianControl (P.prod Q)
    (fun ω s => initial ω (nearest x r+s) - initial ω (nearest x r)) v C
  airy : UnitControl (P.prod Q)
    (fun ω s => landscape ω.1 (nearest x r+s) (nearest x r) + s^2) C

namespace GroupSheet

variable {r : ℝ} (D : GroupSheet P Q p v x r C)

def pair (D : GroupSheet P Q p v x r C) :=
  ∫ z, variation D.sample z * variation D.source z.2 ∂P.prod Q

theorem remote (hx : 2*r ≤ |x|) (hd : 2*R ≤ |x|) (hc : 0 ≤ C) (hr : 1 ≤ R) :
    R^6 * |D.pair| ≤ 120 + 2*sheetCost v C := by
  obtain ⟨E,hE,he,h⟩ := local_middle (B:=D.initial) (L:=fun ω => D.landscape ω.1)
    (z:=nearest x r) hc hr D.brownian D.airy
  let G := fun ω : U × V =>
    (Transition (D.initial ω) (D.landscape ω.1) (D.height ω) x r ∧
      Quadrangle (D.landscape ω.1)) ∧
      middle (D.initial ω) (D.landscape ω.1) (nearest x r) R
  have hg : ∀ᵐ z ∂P.prod Q, z ∉ E → G z :=
    (D.formula.and h).mono fun _ hw he' => ⟨hw.1,hw.2 he'⟩
  refine resample_variation D.output.control D.input.control hE hg ?_ he
  intro u i j hi hj
  obtain ⟨c,hc'⟩ := group_transition hx hd hi.1.2 hi.1.1 hj.1.1
    (D.outside u i j) hi.2 hj.2
  have e (k) : D.sample k (u,i) = D.sample k (u,j) := by
    obtain ⟨a,b,d,hk⟩ := D.increments k
    rw [hk,hk,hc' _ a.property,hc' _ b.property]
    ring
  simp only [variation,Pi.smul_apply,Finset.sum_apply,Function.comp_apply,e]

end GroupSheet
end Growth
end Kpz.ModeExclusion
