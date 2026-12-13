module

public import Kpz.Profile.WaveUniformTrack
public import Kpz.Profile.WaveUniformDistance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# A fresh direction at a rank-one update

The squared length accumulated so far and the current orthonormal
frame may be dependent. Only the incoming line must be independent
of this pair. Computing two moments for a fixed frame then gives
the same identities after weighting by the previous squared length.
-/

@[expose] public section

noncomputable section

open Matrix Real ProbabilityTheory MeasureTheory Set

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} {n k : ℕ}

lemma independent_formula [IsFiniteMeasure ν] {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] {F : Ξ → Y} {X : Ξ → Z} (hf : Measurable F) (hx : Measurable X)
    (h : IndepFun F X ν) {G : Y × Z → ℝ} (hg : Measurable G)
    (hi : Integrable (fun ξ => G (F ξ,X ξ)) ν) :
    (∫ ξ, G (F ξ,X ξ) ∂ν) = ∫ ξ, ∫ η, G (F ξ,X η) ∂ν ∂ν := by
  have hm := (hf.prodMk hx).aemeasurable (μ := ν)
  have hh := h.map_prod_eq_prod_map_map hf.aemeasurable hx.aemeasurable
  have hi' := (integrable_map_measure hg.aestronglyMeasurable hm).mpr hi
  rw [← integral_map hm hg.aestronglyMeasurable,hh]
  rw [hh] at hi'
  rw [integral_prod G hi',integral_map hf.aemeasurable hi'.integral_prod_left.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  exact integral_map hx.aemeasurable
    (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

def rayOf (x : Fin n → ℂ) : Ray n := replicateCol (Fin 1) x

lemma rayOf_unit {x : Fin n → ℂ} (hx : (∑ i, ‖x i‖^2) = 1) :
    (rayOf x)ᴴ * rayOf x = 1 := by
  ext i j : 1
  rw [Matrix.mul_apply,Subsingleton.elim i j,Matrix.one_apply_eq]
  simpa only [rayOf,replicateCol_apply,conjTranspose_apply,dotProduct,Pi.star_apply,
    hx,Complex.ofReal_one] using vector_energy x

abbrev State (n k : ℕ) := ℝ × (Fin n → Fin (k+1) → ℂ)

def input (A : Ξ → ℝ) (V : Ξ → PairFrame n k) (ξ : Ξ) : State n k :=
  (A ξ,fun i j => V ξ i j)

def stepExtra (p : State n k × (Fin n → ℂ)) := coordinate (rayOf p.2) (Matrix.of p.1.2)

def stepPast (p : State n k × (Fin n → ℂ)) := mass (rayOf p.2) (lowerFrame (Matrix.of p.1.2))

lemma input_measurable {A : Ξ → ℝ} {V : Ξ → PairFrame n k} (ha : Measurable A)
    (hv : ∀ i j, Measurable (fun ξ => V ξ i j)) : Measurable (input A V) :=
  ha.prodMk (Measurable.of_eval fun _ => Measurable.of_eval fun _ => hv _ _)

private lemma state_entry (i : Fin n) (j : Fin (k+1)) :
    Measurable (fun p : State n k × (Fin n → ℂ) => p.1.2 i j) := by fun_prop

private lemma incoming_entry (k : ℕ) (i : Fin n) :
    Measurable (fun p : State n k × (Fin n → ℂ) => p.2 i) := by fun_prop

lemma stepExtra_measurable (n k : ℕ) : Measurable (stepExtra (n := n) (k := k)) := by
  unfold stepExtra coordinate rayOf
  simp only [Matrix.mul_apply,conjTranspose_apply,Matrix.of_apply,replicateCol_apply]
  exact Measurable.pow_const (Measurable.norm (Finset.measurable_sum _ fun i _ =>
    (continuous_star.measurable.comp (state_entry i _)).mul (incoming_entry k i))) _

lemma stepPast_measurable (n k : ℕ) : Measurable (stepPast (n := n) (k := k)) := by
  unfold stepPast mass lowerFrame rayOf
  simp only [Matrix.mul_apply,conjTranspose_apply,submatrix_apply,id_eq,Matrix.of_apply,
    replicateCol_apply]
  refine Finset.measurable_sum _ fun j _ => ?_
  exact Measurable.pow_const (Measurable.norm (Finset.measurable_sum _ fun i _ =>
    (continuous_star.measurable.comp (state_entry i _)).mul (incoming_entry k i))) _

variable {X : Ξ → Fin n → ℂ} {A : Ξ → ℝ} {V : Ξ → PairFrame n k}

lemma weighted_formula [IsFiniteMeasure ν] {Y Z : Type*} [MeasurableSpace Y]
    [MeasurableSpace Z] {F : Ξ → Y} {X : Ξ → Z} {A : Y → ℝ} {c : ℝ}
    (hf : Measurable F) (hx : Measurable X) (h : IndepFun F X ν) (ha : Measurable A)
    {G : Y × Z → ℝ} (hg : Measurable G)
    (hi : Integrable (fun ξ => A (F ξ) * G (F ξ,X ξ)) ν)
    (hm : ∀ᵐ ξ ∂ν, (∫ η, G (F ξ,X η) ∂ν) = c) :
    (∫ ξ, A (F ξ) * G (F ξ,X ξ) ∂ν) = c * ∫ ξ, A (F ξ) ∂ν := by
  refine (independent_formula hf hx h
    (G := fun p => A p.1 * G p) ((ha.comp measurable_fst).mul hg) hi).trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (hm.mono fun ξ hξ => ?_)
  dsimp only
  rw [integral_const_mul,hξ,mul_comm]

omit [MeasurableSpace Ξ] in
lemma extra_state (x : Fin n → ℂ) (ξ : Ξ) :
    stepExtra (input A V ξ,x) = coordinate (rayOf x) (V ξ) := rfl

omit [MeasurableSpace Ξ] in
lemma past_state (x : Fin n → ℂ) (ξ : Ξ) :
    stepPast (input A V ξ,x) = mass (rayOf x) (lowerFrame (V ξ)) := rfl

lemma independent_coordinates [IsProbabilityMeasure ν]
    {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] {F : Ξ → Y} {X : Ξ → Z}
    {U V : Y × Z → ℝ} {a : Y → ℝ} {p q : ℝ} (hf : Measurable F) (hx : Measurable X)
    (ha : Measurable a) (hi : Integrable (fun ξ => a (F ξ)) ν)
    (h : IndepFun F X ν) (hu : Measurable U) (hv : Measurable V)
    (hu' : ∀ᵐ ξ ∂ν, U (F ξ,X ξ) ∈ Icc (0:ℝ) 1)
    (hv' : ∀ᵐ ξ ∂ν, V (F ξ,X ξ) ∈ Icc (0:ℝ) 1)
    (hm : ∀ᵐ ξ ∂ν, (∫ η, U (F ξ,X η) ∂ν) = 1/p ∧
      (∫ η, U (F ξ,X η) * V (F ξ,X η) ∂ν) = q/(p*(p+1))) :
    Coordinates ν (fun ξ => a (F ξ)) (fun ξ => U (F ξ,X ξ)) (fun ξ => V (F ξ,X ξ)) p q := by
  have h₀ : Measurable (fun ξ => U (F ξ,X ξ)) := hu.comp (hf.prodMk hx)
  have h₁ : Measurable (fun ξ => V (F ξ,X ξ)) := hv.comp (hf.prodMk hx)
  have h₂ := bounded_mul hi h₀ hu'
  refine ⟨h₀,h₁,hu',hv',?_,?_⟩
  · have he := weighted_formula hf hx h ha hu h₂ (c := 1/p) (hm.mono fun _ he => he.1)
    rw [one_div,inv_mul_eq_div] at he
    exact he
  have h₃ : Integrable (fun ξ => a (F ξ) * (U (F ξ,X ξ) * V (F ξ,X ξ))) ν := by
    simp only [← mul_assoc]
    exact bounded_mul h₂ h₁ hv'
  have he := weighted_formula hf hx h ha (hu.mul hv) h₃ (c := q/(p*(p+1)))
    (hm.mono fun _ he => he.2)
  simpa only [Pi.mul_apply,← mul_assoc] using he

theorem Coordinates.independent [IsProbabilityMeasure ν] (ha : Measurable A)
    (hi : Integrable A ν) (hv : ∀ i j, Measurable (fun ξ => V ξ i j))
    (hw : ∀ᵐ ξ ∂ν, (V ξ)ᴴ * V ξ = 1) (hx : Measurable X)
    (hu : ∀ᵐ ξ ∂ν, ∑ i, ‖X ξ i‖^2 = 1)
    (hind : IndepFun (input A V) X ν)
    (hm : ∀ W : PairFrame n k, Wᴴ * W = 1 →
      (∫ ξ, coordinate (rayOf (X ξ)) W ∂ν) = 1/(n:ℝ) ∧
      (∫ ξ, coordinate (rayOf (X ξ)) W * mass (rayOf (X ξ)) (lowerFrame W) ∂ν)
        = k / ((n:ℝ)*(n+1))) :
    Coordinates ν A (fun ξ => coordinate (rayOf (X ξ)) (V ξ))
      (fun ξ => mass (rayOf (X ξ)) (lowerFrame (V ξ))) n k := by
  have h₀ : ∀ᵐ ξ ∂ν, stepExtra (input A V ξ,X ξ) ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hu,hw] with ξ hu hw
    rw [extra_state]
    exact coordinate_unit (rayOf_unit hu) hw
  have h₁ : ∀ᵐ ξ ∂ν, stepPast (input A V ξ,X ξ) ∈ Icc (0:ℝ) 1 := by
    filter_upwards [hu,hw] with ξ hu hw
    rw [past_state]
    exact ⟨mass_nonneg _ _,mass_le (rayOf_unit hu) (lowerFrame_iso hw)⟩
  have h₂ : ∀ᵐ ξ ∂ν, (∫ η, stepExtra (input A V ξ,X η) ∂ν) = 1/(n:ℝ) ∧
      (∫ η, stepExtra (input A V ξ,X η) * stepPast (input A V ξ,X η) ∂ν)
      = k/((n:ℝ)*(n+1)) := by
    simp only [extra_state,past_state]
    exact hw.mono fun ξ hξ => hm (V ξ) hξ
  have hi' : Integrable (fun ξ => (input A V ξ).1) ν := hi
  have he := independent_coordinates (input_measurable ha hv) hx
    (a := Prod.fst) (p := n) (q := k) measurable_fst hi' hind
    (stepExtra_measurable n k) (stepPast_measurable n k) h₀ h₁ h₂
  simp only [extra_state,past_state] at he
  exact he

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
