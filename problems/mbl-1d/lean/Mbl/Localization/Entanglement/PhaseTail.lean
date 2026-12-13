module

public import Mbl.Localization.Entanglement.PhaseSum
public import Mbl.LateTime.Density
public import Mbl.LateTime.Deleted

/-!
# Large singular values in a time-dependent phase sum

An independent phase law for the retained frequencies gives a bound
on the upper time density by averaging a continuous power of the norm.
The discarded terms may have arbitrarily correlated phases.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset MeasureTheory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology ComplexConjugate


namespace Moment

variable {I L R : Type*} [Fintype I] [Fintype L] [Fintype R]

/-- Evolution of a family of coefficient matrices at the indicated frequencies. -/
def wave (X : I → Matrix L R ℂ) (E : I → ℝ) (t : ℝ) :=
  ∑ i, phase (-(E i)) t • X i

omit [Fintype L] [Fintype R] in
lemma series_phases (X : I → Matrix L R ℂ) (E : I → ℝ) (t : ℝ) :
    series X (phases E t) = wave X E t := by
  simp only [series, wave, scalar_energy]

variable [DecidableEq L] [DecidableEq R] [Nonempty R]

/-- Independent frequencies transfer the phase moment estimate to an
upper-density tail. There is no time scale in this assertion. -/
theorem independent_tail (X : I → Matrix L R ℂ) (E : I → ℝ)
    (hi : ∀ c : I → ℤ, frequency E c = 0 → c = 0)
    {V : ℝ} (hv : 0 < V)
    (hl : ∑ i, X i * (X i)ᴴ ≤ V • (1 : Matrix L L ℂ))
    (hr : ∑ i, (X i)ᴴ * X i ≤ V • (1 : Matrix R R ℂ)) {q : ℕ} (hq : 0 < q) :
    upperDensity {t | Real.exp 1 * (2*(q:ℝ)*V) ≤ ‖wave X E t‖^2} ≤
      ((Fintype.card L : ℝ) + Fintype.card R) * Real.exp (-(q:ℝ)) := by
  classical
  let B := Real.exp 1 * (2*(q:ℝ)*V)
  let f := fun x => ‖series X x‖^(2*q) / B^q
  have hc : Continuous f := ((series_continuous X).norm.pow _).div_const _
  have hm := (free_phases E hi (Complex.continuous_ofReal.comp hc)).map Complex.reCLM
  simp only [Function.comp_apply, Complex.reCLM_apply, integral_complex_ofReal,
    Complex.ofReal_re] at hm
  have hz := hm.sub (HasMean.const (∫ x, f x ∂haar I))
  rw [sub_self] at hz
  have hb : 0 < B := by unfold B; positivity
  refine density_markov hm.continuous (fun t => div_nonneg (by positivity)
      (by positivity)) ?_ hz (fun _ => ?_)
  · intro t ht
    change B ≤ ‖wave X E t‖^2 at ht
    change 1 ≤ ‖series X (phases E t)‖^(2*q) / B^q
    rw [one_le_div (by positivity), series_phases, pow_mul]
    exact pow_le_pow_left₀ hb.le ht _
  · unfold f
    rw [integral_div]
    refine (div_le_div_of_nonneg_right (phase_moment X hv.le hl hr q) (by positivity)).trans_eq ?_
    rw [Real.exp_neg, show Real.exp (q:ℝ) = Real.exp 1 ^ q by
      simp]
    unfold B
    simp only [mul_pow]
    field_simp

/-- The cost of deleting levels depends only on the size of their sum.
In each occupied sector at least one level must be deleted. -/
theorem deleted_tail {κ : Type*} (X : I → Matrix L R ℂ) (E : I → ℝ)
    {s : I → κ} (h : Nonresonance.TraceRelations s E)
    (D : Finset I) (hd : ∀ i, ∃ j ∈ D, s i = s j) {V W : ℝ} (hv : 0 < V)
    (hl : ∑ i, X i * (X i)ᴴ ≤ V • (1 : Matrix L L ℂ))
    (hr : ∑ i, (X i)ᴴ * X i ≤ V • (1 : Matrix R R ℂ))
    (hw : ∀ t : ℝ, ‖∑ i ∈ D, phase (-(E i)) t • X i‖^2 ≤ W)
    {q : ℕ} (hq : 0 < q) :
    upperDensity {t | 2*(Real.exp 1 * (2*(q:ℝ)*V) + W) ≤ ‖wave X E t‖^2} ≤
      ((Fintype.card L : ℝ) + Fintype.card R) * Real.exp (-(q:ℝ)) := by
  classical
  let A := univ \ D
  let p : A ↪ I := ⟨Subtype.val, Subtype.val_injective⟩
  have hi := deleted_independent s E p h fun i => by
    obtain ⟨j,hj,hij⟩ := hd i
    refine ⟨j,hij,?_⟩
    rintro ⟨a,rfl⟩
    exact (mem_sdiff.mp a.property).2 hj
  have hL : ∑ i : A, X (p i) * (X (p i))ᴴ ≤ V • (1 : Matrix L L ℂ) := by
    rw [← sum_map (f := fun i => X i * (X i)ᴴ)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => (posSemidef_self_mul_conjTranspose _).nonneg)).trans hl
  have hR : ∑ i : A, (X (p i))ᴴ * X (p i) ≤ V • (1 : Matrix R R ℂ) := by
    rw [← sum_map (f := fun i => (X i)ᴴ * X i)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => (posSemidef_conjTranspose_mul_self _).nonneg)).trans hr
  refine (upperDensity_mono ?_).trans (independent_tail (X ∘ p) _ hi hv hL hR hq)
  intro t ht
  have he : wave X E t =
      wave (X ∘ p) (E ∘ p) t + ∑ i ∈ D, phase (-(E i)) t • X i := by
    symm
    exact (congrArg (· + ∑ i ∈ D, phase (-(E i)) t • X i)
      (sum_coe_sort A (fun i => phase (-(E i)) t • X i))).trans (sum_sdiff (subset_univ _))
  simp only [Set.mem_ofPred_eq] at ht ⊢
  rw [he] at ht
  have hb := ht.trans (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _)
  nlinarith [hw t, sq_nonneg (‖wave (X ∘ p) (E ∘ p) t‖ -
    ‖∑ i ∈ D, phase (-(E i)) t • X i‖)]

end Moment

end Mbl.Localization.Entanglement
