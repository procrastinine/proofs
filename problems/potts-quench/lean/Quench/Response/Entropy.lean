module

public import Mathlib.Combinatorics.SetFamily.FourFunctions
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Comparing preparations by the pressure of a single field

The reference law can be on a much larger set than the ordered variables.
For instance the ordered variables can be indicators of a favoured set of
Potts colours at selected times. The other preparation need not be ordered.
-/

@[expose] public section
noncomputable section
open Real Finset

namespace Quench.Preparation

variable {I B : Type*} [Fintype I]

structure Law (I : Type*) [Fintype I] where
  weight : I → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

def mean (μ : Law I) (X : I → ℝ) : ℝ := ∑ i, μ.weight i * X i

def relEntropy (ν μ : Law I) : ℝ :=
  ∑ i, ν.weight i * (log (ν.weight i) - log (μ.weight i))

def moment (μ : Law I) (X : I → ℝ) (t : ℝ) : ℝ :=
  ∑ i, μ.weight i * exp (t * X i)

def pressure (μ : Law I) (X : I → ℝ) (t : ℝ) : ℝ := log (moment μ X t)

theorem moment_pos (μ : Law I) (X : I → ℝ) (t : ℝ) : 0 < moment μ X t := by
  have hex : ∃ i, 0 < μ.weight i := by
    by_contra! h
    have := sum_nonpos (s := (univ : Finset I)) fun i _ => h i
    rw [μ.total] at this
    exact one_pos.not_ge this
  obtain ⟨i, hi⟩ := hex
  exact sum_pos' (fun j _ => mul_nonneg (μ.nonneg j) (exp_pos _).le)
    ⟨i,mem_univ _,mul_pos hi (exp_pos _)⟩

theorem relEntropy_self (μ : Law I) : relEntropy μ μ = 0 := by simp [relEntropy]

/-- The entropy inequality in a form valid when the trial state assigns
zero probability to some outcomes. -/
theorem entropy_bound (ν μ : Law I) (hμ : ∀ i, 0 < μ.weight i)
    (X : I → ℝ) (t : ℝ) :
    t * mean ν X ≤ relEntropy ν μ + pressure μ X t := by
  let Z := moment μ X t
  have hz : 0 < Z := moment_pos μ X t
  have hp (i : I) : t * (ν.weight i * X i) -
      ν.weight i * (log (ν.weight i) - log (μ.weight i)) -
      ν.weight i * log Z ≤ μ.weight i * exp (t * X i) / Z - ν.weight i := by
    rcases (ν.nonneg i).eq_or_lt with heq|ht
    · rw [← heq]
      simpa using (div_nonneg (mul_pos (hμ i) (exp_pos (t * X i))).le hz.le)
    have hm := hμ i
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (div_pos (mul_pos hm (exp_pos (t * X i))) (mul_pos hz ht))) ht.le
    rw [log_div (mul_pos hm (exp_pos _)).ne' (mul_pos hz ht).ne',
      log_mul hm.ne' (exp_pos _).ne', log_exp, log_mul hz.ne' ht.ne'] at h
    rw [mul_sub _ _ (1 : ℝ), mul_one, show ν.weight i * (μ.weight i * exp (t * X i) /
      (Z * ν.weight i)) = μ.weight i * exp (t * X i) / Z by field_simp] at h
    linarith
  have hs := sum_le_sum (s := (univ : Finset I)) (fun i _ => hp i)
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum,
    ← sum_mul, ν.total, one_mul] at hs
  simp only [div_eq_mul_inv, ← sum_mul] at hs
  rw [← div_eq_mul_inv] at hs
  change t * mean ν X - relEntropy ν μ - log Z ≤ Z / Z - 1 at hs
  rw [div_self hz.ne', sub_self] at hs
  change _ ≤ _ + log Z
  linarith

variable [DistribLattice B]

/-- The change of a statistic between ordered configurations is bounded
by the change of a common field. -/
def Controlled (S G : B → ℝ) : Prop := ∀ x y, x ≤ y → |G y - G x| ≤ S y - S x

theorem Controlled.cross {S G : B → ℝ} (hc : Controlled S G) (x y : B) :
    G x - G y ≤ S (x ⊔ y) - S (x ⊓ y) := by
  have h₁ := (abs_le.mp (hc (x ⊓ y) x inf_le_left)).2
  have h₂ := (abs_le.mp (hc (x ⊓ y) y inf_le_right)).1
  have h₃ := (abs_le.mp (hc x (x ⊔ y) le_sup_left)).1
  have h₄ := (abs_le.mp (hc y (x ⊔ y) le_sup_right)).2
  linarith

variable [Fintype B] [DecidableEq B]

def marginal (μ : Law I) (p : I → B) (x : B) : ℝ :=
  ∑ i ∈ univ.filter (fun i => p i = x), μ.weight i

def Associated (μ : Law I) (p : I → B) : Prop :=
  ∀ x y, marginal μ p x * marginal μ p y ≤ marginal μ p (x ⊓ y) * marginal μ p (x ⊔ y)

omit [DistribLattice B] in
theorem moment_marginal (μ : Law I) (p : I → B) (G : B → ℝ) (t : ℝ) :
    moment μ (G ∘ p) t = ∑ x, marginal μ p x * exp (t * G x) := by
  unfold moment marginal
  rw [← sum_fiberwise_of_maps_to (g := p) (t := univ) (fun i _ => mem_univ (p i))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [Function.comp_apply, (mem_filter.mp hi).2]

theorem Controlled.moment {μ : Law I} {p : I → B} (hμ : Associated μ p)
    {S G : B → ℝ} (hc : Controlled S G) {t : ℝ} (ht : 0 ≤ t) :
    moment μ (G ∘ p) t * moment μ (G ∘ p) (-t) ≤
      moment μ (S ∘ p) (-t) * moment μ (S ∘ p) t := by
  simp only [moment_marginal]
  have hn (x : B) : 0 ≤ marginal μ p x :=
    sum_nonneg fun i _ => μ.nonneg i
  apply four_functions_theorem_univ _ _ _ _
    (fun x => mul_nonneg (hn x) (exp_pos _).le)
    (fun x => mul_nonneg (hn x) (exp_pos _).le)
    (fun x => mul_nonneg (hn x) (exp_pos _).le)
    (fun x => mul_nonneg (hn x) (exp_pos _).le)
  intro x y
  rw [mul_mul_mul_comm, mul_mul_mul_comm (marginal μ p (x ⊓ y)), ← exp_add, ← exp_add]
  refine mul_le_mul (hμ x y) (exp_le_exp.mpr ?_) (exp_pos _).le
    (mul_nonneg (hn _) (hn _))
  linarith [mul_le_mul_of_nonneg_left (hc.cross x y) ht]

/-- One scalar pressure controls all statistics with the specified modulus.
Only the projection of the reference law must satisfy the lattice condition. -/
theorem Controlled.entropy {μ : Law I} {p : I → B} (hμ : Associated μ p)
    (hpos : ∀ i, 0 < μ.weight i) (ν : Law I) {S G : B → ℝ} (hc : Controlled S G)
    {t : ℝ} (ht : 0 ≤ t) :
    t * |mean ν (G ∘ p) - mean μ (G ∘ p)| ≤ relEntropy ν μ +
      pressure μ (S ∘ p) (-t) + pressure μ (S ∘ p) t := by
  have he := log_le_log (mul_pos (moment_pos _ _ _) (moment_pos _ _ _))
    (hc.moment hμ ht)
  rw [log_mul (moment_pos _ _ _).ne' (moment_pos _ _ _).ne',
    log_mul (moment_pos _ _ _).ne' (moment_pos _ _ _).ne'] at he
  change pressure μ (G ∘ p) t + pressure μ (G ∘ p) (-t) ≤
    pressure μ (S ∘ p) (-t) + pressure μ (S ∘ p) t at he
  have h₁ := entropy_bound ν μ hpos (G ∘ p) t
  have h₂ := entropy_bound ν μ hpos (G ∘ p) (-t)
  have h₃ := entropy_bound μ μ hpos (G ∘ p) t
  have h₄ := entropy_bound μ μ hpos (G ∘ p) (-t)
  rw [relEntropy_self] at h₃ h₄
  rcases le_total (mean ν (G ∘ p)) (mean μ (G ∘ p)) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith

end Quench.Preparation
