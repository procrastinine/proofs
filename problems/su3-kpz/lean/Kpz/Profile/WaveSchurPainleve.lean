module

public import Kpz.Profile.WaveSchurScalar

/-!
# Discrete Painlevé II and positivity from the Schur flow

For the fixed boundary condition the discrepancy in the discrete
Painlevé equation evolves by a linear system. Its zero initial condition
forces the discrepancy to vanish at every length. The resulting equation
turns each coefficient, multiplied by a power of the length, into a
primitive of a positive function.
-/

@[expose] public section

noncomputable section

open Filter Set Matrix
open scoped Topology

namespace Kpz.Profile.Schur

namespace ScalarFlow

variable {b : ℝ → ℕ → ℝ} (h : ScalarFlow b) {x : ℝ}

private def residual (b : ℝ → ℕ → ℝ) (x : ℝ) (n : ℕ) :=
  (n:ℝ) * b x n - x * (1 - b x n ^ 2) * (b x (n-1) + b x (n+1))

private def weighted (b : ℝ → ℕ → ℝ) (x : ℝ) (n : ℕ) :=
  Real.exp (-4*x) * residual b x n

include h

private lemma flow_all (hx : 0 ≤ x) (n : ℕ) :
    HasDerivWithinAt (fun t => b t n) ((1 - b x n ^ 2) * (b x (n-1) - b x (n+1)))
      (Ici 0) x := by
  cases n with
  | zero =>
    simp only [h.boundary x hx,one_pow,sub_self,zero_mul]
    exact (hasDerivWithinAt_const x (Ici 0) (1:ℝ)).congr h.boundary (h.boundary x hx)
  | succ i => exact h.deriv x hx i

private lemma evolution (hx : 0 ≤ x) (i : ℕ) :
    HasDerivWithinAt (fun t => residual b t (i+1))
      ((1 - b x (i+1) ^ 2) * (residual b x i - residual b x (i+2))) (Ici 0) x := by
  have hm := h.flow_all hx (i+1)
  have hl := ((hasDerivAt_id' x).hasDerivWithinAt.mul ((hm.pow 2).const_sub 1)).mul
    ((h.flow_all hx i).add (h.flow_all hx (i+2)))
  refine ((hm.const_mul ((i+1:ℕ):ℝ)).sub hl).congr_deriv ?_
  simp [residual,show i+2-1=i+1 by omega]
  ring

private lemma weighted_evolution (hx : 0 ≤ x) (i : ℕ) :
    HasDerivWithinAt (fun t => weighted b t (i+1))
      ((1 - b x (i+1) ^ 2) * (weighted b x i - weighted b x (i+2)) -
        4 * weighted b x (i+1)) (Ici 0) x := by
  refine ((((hasDerivAt_id' x).const_mul (-4:ℝ)).exp.hasDerivWithinAt).mul
    (h.evolution hx i)).congr_deriv ?_
  unfold weighted
  ring

private lemma weighted_zero (hx : 0 ≤ x) : weighted b x 0 = 0 := by
  simp [weighted,residual,h.boundary x hx]

private lemma weighted_bound (hx : 0 ≤ x) (i : ℕ) : |weighted b x i| ≤ 2 := by
  obtain _|i := i
  · rw [h.weighted_zero hx,abs_zero]
    norm_num
  have h₁ : |((i+1:ℕ):ℝ) * b x (i+1)| ≤ (2*x) * Real.exp (2*x) := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ ((i+1:ℕ):ℝ))]
    refine (mul_le_mul_of_nonneg_left (h.factorial hx (i+1)) (by positivity)).trans ?_
    have he : ((i+1:ℕ):ℝ) * ((2*x)^(i+1) / ((i+1).factorial:ℝ)) =
        2*x * ((2*x)^i / i.factorial) := by
      rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
      field_simp
    rw [he]
    exact mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) i)
      (by positivity)
  have h₂ : |x * (1 - b x (i+1)^2) * (b x i + b x (i+2))| ≤ 2*x := by
    rw [abs_mul,abs_mul,abs_of_nonneg hx]
    refine (mul_le_mul (mul_le_of_le_one_right hx (h.factor hx (i+1)).2)
      ((abs_add_le _ _).trans (add_le_add (h.bounded x hx i) (h.bounded x hx (i+2))))
      (abs_nonneg _) hx).trans_eq ?_
    ring
  have he : 2*x ≤ Real.exp (2*x) := by linarith [Real.add_one_le_exp (2*x)]
  have hq : 2*x ≤ Real.exp (4*x) := by linarith [Real.add_one_le_exp (4*x)]
  have hs : (2*x) * Real.exp (2*x) ≤ Real.exp (4*x) := by
    rw [show 4*x = 2*x+2*x by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
  rw [weighted,abs_mul,abs_of_pos (Real.exp_pos _),neg_mul,Real.exp_neg,
    inv_mul_le_iff₀ (Real.exp_pos _)]
  refine (abs_sub _ _).trans ?_
  change |((i+1:ℕ):ℝ) * b x (i+1)| + |x * (1 - b x (i+1)^2) * (b x i + b x (i+2))| ≤ _
  linarith

private lemma weighted_vanishes (hx : 0 ≤ x) (i : ℕ) : weighted b x i = 0 := by
  have hs : ∀ (m i : ℕ) (x : ℝ), 0 ≤ x → |weighted b x i| ≤ (6*x)^m / m.factorial * 2 := by
    intro m
    induction m with
    | zero =>
      intro i t ht
      simpa using h.weighted_bound ht i
    | succ m ih =>
      rintro (_|i) t ht
      · rw [h.weighted_zero ht,abs_zero]
        positivity
      rw [← Real.norm_eq_abs]
      refine factorial_step (fun u hu => h.weighted_evolution hu i)
        (by simp [weighted,residual,h.initial]) ?_ ht
      intro y hy
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
      refine (add_le_add (mul_le_mul (h.factor hy _).2
        ((abs_sub _ _).trans (add_le_add (ih i y hy) (ih (i+2) y hy)))
        (abs_nonneg _) zero_le_one)
        (mul_le_mul_of_nonneg_left (ih (i+1) y hy) (by norm_num : (0:ℝ)≤4))).trans_eq ?_
      ring
  have ht := (Real.summable_pow_div_factorial (6*x)).tendsto_atTop_zero.mul_const 2
  rw [zero_mul] at ht
  exact abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun m => hs m i x hx))

theorem painleve (hx : 0 ≤ x) (i : ℕ) :
    (i:ℝ) * b x i = x * (1 - b x i ^ 2) * (b x (i-1) + b x (i+1)) := by
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h.weighted_vanishes hx i)).resolve_left
    (Real.exp_ne_zero _))

theorem weighted_derivative (hx : 0 ≤ x) (i : ℕ) :
    HasDerivWithinAt (fun t => t^(i+1) * b t (i+1))
      (2 * x^(i+1) * (1 - b x (i+1)^2) * b x i) (Ici 0) x := by
  refine (((hasDerivAt_pow (i+1) x).hasDerivWithinAt).mul (h.deriv x hx i)).congr_deriv ?_
  have he := h.painleve hx (i+1)
  simp only [velocity,Nat.add_sub_cancel] at he ⊢
  linear_combination x^i * he

theorem positive (hx : 0 < x) (i : ℕ) : 0 < b x i := by
  induction i generalizing x with
  | zero => rw [h.boundary x hx.le]; exact zero_lt_one
  | succ i ih =>
    let f := fun t : ℝ => t^(i+1) * b t (i+1)
    have hd := fun t ht => h.weighted_derivative (x := t) ht i
    have hm : StrictMonoOn f (Ici 0) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
        (fun t ht => (hd t ht).continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).mono interior_subset) ?_
      intro t ht
      rw [interior_Ici] at ht
      have hpos : 0 < t := ht
      have hg := (Real.exp_pos _).trans_le (h.gap hpos.le i)
      have hb := ih hpos
      positivity
    have h' := hm (show (0:ℝ) ∈ Ici 0 from le_rfl) (show x ∈ Ici 0 from hx.le) hx
    change (0:ℝ)^(i+1) * b 0 (i+1) < x^(i+1) * b x (i+1) at h'
    rw [h.initial,mul_zero] at h'
    exact pos_of_mul_pos_right h' (by positivity)

theorem decreasing (hx : 0 < x) : StrictAnti (b x) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  induction n with
  | zero => rw [h.boundary x hx.le]; exact (abs_lt.mp (h.strict hx.le 0)).2
  | succ n ih =>
    by_contra! hbad
    have hp := h.painleve hx.le (n+1)
    rw [Nat.add_sub_cancel] at hp
    have hg := (Real.exp_pos _).trans_le (h.gap hx.le n)
    have hstart : 2*x*(1 - b x (n+1)^2) ≤ ((n+1:ℕ):ℝ) := by
      apply le_of_mul_le_mul_right _ (h.positive hx (n+1))
      rw [hp,show 2*x*(1 - b x (n+1)^2)*b x (n+1) =
        x*(1 - b x (n+1)^2)*(b x (n+1)+b x (n+1)) by ring]
      exact mul_le_mul_of_nonneg_left (add_le_add ih.le hbad) (mul_pos hx hg).le
    have hm : ∀ m, n+1 ≤ m → b x (n+1) ≤ b x m ∧ b x m ≤ b x (m+1) ∧
        2*x*(1 - b x m^2) ≤ (m:ℝ) := by
      intro m hmn
      induction m, hmn using Nat.le_induction with
      | base => exact ⟨le_rfl,hbad,hstart⟩
      | succ k _ hk =>
        obtain ⟨hk₁,hk₂,hk₃⟩ := hk
        have ht : 2*x*(1 - b x (k+1)^2) ≤ ((k+1:ℕ):ℝ) := by
          have hs := pow_le_pow_left₀ (h.positive hx k).le hk₂ 2
          exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hs 1) (by positivity :
            (0:ℝ) ≤ 2*x)).trans (hk₃.trans (by simp))
        refine ⟨hk₁.trans hk₂,?_,ht⟩
        have hg' := (Real.exp_pos _).trans_le (h.gap hx.le k)
        have hk' := mul_le_mul_of_nonneg_right ht (h.positive hx (k+1)).le
        rw [h.painleve hx.le (k+1), Nat.add_sub_cancel,show 2*x*(1 - b x (k+1)^2)*b x (k+1) =
          x*(1 - b x (k+1)^2)*(b x (k+1)+b x (k+1)) by ring] at hk'
        linarith [le_of_mul_le_mul_left hk' (mul_pos hx hg')]
    have ht := (Real.summable_pow_div_factorial (2*x)).tendsto_atTop_zero
    obtain ⟨m,h₁,h₂⟩ := ((eventually_ge_atTop (n+1)).and
      (ht.eventually_lt_const (h.positive hx (n+1)))).exists
    exact h₂.not_ge ((hm m h₁).1.trans ((le_abs_self _).trans (h.factorial hx.le m)))

theorem increasing (i : ℕ) : StrictMonoOn (fun t => b t (i+1)) (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun t ht => (h.deriv t ht i).continuousWithinAt)
    (fun t ht => (h.deriv t (interior_subset ht) i).mono interior_subset) ?_
  intro t ht
  rw [interior_Ici] at ht
  exact mul_pos ((Real.exp_pos _).trans_le (h.gap (le_of_lt ht) i))
    (sub_pos.mpr (h.decreasing ht (by omega)))

end ScalarFlow

end Kpz.Profile.Schur
