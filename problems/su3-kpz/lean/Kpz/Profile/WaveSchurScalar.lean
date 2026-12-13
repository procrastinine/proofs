module

public import Kpz.Profile.WaveSchurCoefficient
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Uniqueness and tails of the scalar Schur flow

A coefficient at distance `n` from the fixed boundary is bounded by
the `n`th exponential series term. Another comparison gives a quantitative
distance from either endpoint of the coefficient interval. Together
these estimates control the recursion on compact annuli.
-/

@[expose] public section

noncomputable section

open Filter Set Matrix
open scoped Topology

namespace Kpz.Profile.Schur

def velocity (b : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 - b (n+1)^2) * (b n - b (n+2))

/-- Index zero is the fixed boundary value one. -/
structure ScalarFlow (b : ℝ → ℕ → ℝ) : Prop where
  boundary : ∀ x, 0 ≤ x → b x 0 = 1
  initial : ∀ i, b 0 (i+1) = 0
  bounded : ∀ x, 0 ≤ x → ∀ i, |b x i| ≤ 1
  deriv : ∀ x, 0 ≤ x → ∀ i,
    HasDerivWithinAt (fun t => b t (i+1)) (velocity (b x) i) (Ici 0) x

namespace ScalarFlow

variable {b c : ℝ → ℕ → ℝ} (h : ScalarFlow b) {x : ℝ}

include h

lemma factor (hx : 0 ≤ x) (i : ℕ) : 0 ≤ 1 - b x i ^ 2 ∧ |1 - b x i ^ 2| ≤ 1 := by
  have h' := h.bounded x hx i
  have hm : 0 ≤ 1 - b x i ^ 2 := by nlinarith [sq_abs (b x i),abs_nonneg (b x i)]
  rw [abs_of_nonneg hm]
  exact ⟨hm,sub_le_self _ (sq_nonneg _)⟩

lemma adjacent (hx : 0 ≤ x) (i : ℕ) : |b x i - b x (i+2)| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (h.bounded x hx i) (h.bounded x hx (i+2))).trans_eq (by norm_num))

theorem factorial (hx : 0 ≤ x) (i : ℕ) : |b x i| ≤ (2*x)^i / i.factorial := by
  suffices hs : ∀ (m i : ℕ), m ≤ i → ∀ x, 0 ≤ x → |b x i| ≤ (2*x)^m / m.factorial by
    exact hs i i le_rfl x hx
  intro m
  induction m with
  | zero =>
    intro i _ x hx
    simpa using h.bounded x hx i
  | succ m ih =>
    intro i hi x hx
    obtain _|i := i
    · omega
    rw [← Real.norm_eq_abs,← mul_one ((2*x)^(m+1) / (m+1).factorial)]
    refine factorial_step (fun y hy => h.deriv y hy i) (h.initial i) ?_ hx
    intro y hy
    rw [Real.norm_eq_abs, velocity, abs_mul,mul_one]
    refine (mul_le_of_le_one_left (abs_nonneg _) (h.factor hy (i+1)).2).trans ?_
    exact (abs_sub _ _).trans ((add_le_add (ih i (by omega) y hy)
      (ih (i+2) (by omega) y hy)).trans_eq (by ring))

theorem gap (hx : 0 ≤ x) (i : ℕ) : Real.exp (-4*x) ≤ 1 - b x (i+1)^2 := by
  let f : ℝ → ℝ := fun t => (1 - b t (i+1)^2) * Real.exp (4*t)
  let f' : ℝ → ℝ := fun t => (1 - b t (i+1)^2) * Real.exp (4*t) *
    (4 - 2 * b t (i+1) * (b t i - b t (i+2)))
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t := by
    intro t ht
    have h₁ := ((h.deriv t ht i).pow 2).const_sub (1:ℝ)
    have h₂ := ((hasDerivAt_id' t).const_mul (4:ℝ)).exp
    refine (h₁.mul h₂.hasDerivWithinAt).congr_deriv ?_
    simp [f',velocity]
    ring
  have hm : MonotoneOn f (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).mono interior_subset) ?_
    intro t ht
    have ht' : 0 ≤ t := interior_subset ht
    have he := h.bounded t ht' (i+1)
    have hz := h.adjacent ht' i
    have hh := (abs_le.mp ((abs_mul (b t (i+1)) (b t i-b t (i+2))).le.trans
      (mul_le_mul he hz (abs_nonneg _) zero_le_one))).2
    exact mul_nonneg (mul_nonneg (h.factor ht' (i+1)).1 (Real.exp_pos _).le)
      (by linarith)
  have h' := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show x ∈ Ici 0 from hx) hx
  simp only [f,h.initial,zero_pow (by decide : 2 ≠ 0),sub_zero,mul_zero,Real.exp_zero,one_mul] at h'
  rw [neg_mul,Real.exp_neg,inv_eq_one_div]
  exact (div_le_iff₀ (Real.exp_pos _)).mpr h'

theorem strict (hx : 0 ≤ x) (i : ℕ) : |b x (i+1)| < 1 := by
  have h' := (Real.exp_pos _).trans_le (h.gap hx i)
  nlinarith [sq_abs (b x (i+1)),abs_nonneg (b x (i+1))]

private lemma diff (g : ScalarFlow c) (hx : 0 ≤ x) {D : ℝ}
    (hD : ∀ i, |b x i - c x i| ≤ D) (i : ℕ) :
    |velocity (b x) i - velocity (c x) i| ≤ 6*D := by
  have ha : |b x (i+1)+c x (i+1)| ≤ 2 :=
    (abs_add_le _ _).trans ((add_le_add (h.bounded x hx _) (g.bounded x hx _)).trans_eq (by norm_num))
  have hh := (abs_sub (b x i - c x i) (b x (i+2) - c x (i+2))).trans (add_le_add (hD i) (hD _))
  have he : velocity (b x) i - velocity (c x) i =
      (1 - b x (i+1)^2) * ((b x i - c x i) - (b x (i+2) - c x (i+2))) -
      (b x (i+1)-c x (i+1)) * (b x (i+1)+c x (i+1)) * (c x i - c x (i+2)) := by
    unfold velocity
    ring
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul]
  have hn := (abs_nonneg _).trans (hD (i+1))
  refine (add_le_add (mul_le_mul (h.factor hx (i+1)).2 hh (abs_nonneg _) zero_le_one)
    (mul_le_mul (mul_le_mul (hD _) ha (abs_nonneg _) hn) (g.adjacent hx i)
    (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem unique (g : ScalarFlow c) (hx : 0 ≤ x) : b x = c x := by
  have hs : ∀ (m i : ℕ) (x : ℝ), 0 ≤ x → |b x i - c x i| ≤ (6*x)^m / m.factorial * 2 := by
    intro m
    induction m with
    | zero =>
      intro i t ht
      exact (abs_sub _ _).trans ((add_le_add (h.bounded t ht i)
        (g.bounded t ht i)).trans_eq (by simp; norm_num))
    | succ m ih =>
      rintro (_|i) t ht
      · rw [h.boundary t ht, g.boundary t ht, sub_self,abs_zero]
        positivity
      rw [← Real.norm_eq_abs]
      refine factorial_step (fun u hu => (h.deriv u hu i).sub (g.deriv u hu i))
        (by simp [h.initial,g.initial]) ?_ ht
      intro y hy
      rw [Real.norm_eq_abs,mul_assoc]
      exact h.diff g hy (fun j => ih j y hy) i
  funext i
  have ht := (Real.summable_pow_div_factorial (6*x)).tendsto_atTop_zero.mul_const 2
  rw [zero_mul] at ht
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun m => hs m i x hx)))

end ScalarFlow

namespace Coordinates

variable {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Nontrivial H] (a : Coordinates G) (e : Splitting G H)
  {W : ℝ → Op H} {Z : Op H}

theorem scalar_flow (hZ : Z ∈ unitary (Op H))
    (hw : ∀ t, 0 ≤ t → W t ∈ unitary (Op H))
    (hz : ∀ t, 0 ≤ t → star (W t) * Z * W t = e.block (a.matrix t))
    (hd : ∀ t, 0 ≤ t → StrongDeriv W (W t * e.block (a.generator t)) t)
    (h₀ : ∀ i, a.b 0 (i+1) = 0) (h₁ : ∀ t, 0 ≤ t → a.b t 0 = 1) :
    ScalarFlow a.b where
  boundary := h₁
  initial := h₀
  bounded x hx i := by
    cases i with
    | zero => rw [h₁ x hx,abs_one]
    | succ i => exact a.bound hx (a.unitary_matrix e hw hz hZ hx) i
  deriv x hx i := a.derivative e hw hz hZ hx (hd x hx) i

end Coordinates

end Kpz.Profile.Schur
