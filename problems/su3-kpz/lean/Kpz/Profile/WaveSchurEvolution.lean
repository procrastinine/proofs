module

public import Kpz.Profile.WaveSchurPrimitive
public import Kpz.Profile.WaveSchurUnique
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Evolution of a moving basis by the time-ordered series
-/

@[expose] public section

noncomputable section

namespace Kpz.Profile.Schur.HalfLine

open Filter Set MeasureTheory Real
open scoped Topology

namespace Propagator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : ℝ → Op H} {x M : ℝ}


def term (S : ℝ → Op H) : ℕ → ℝ → Op H
  | 0, _ => 1
  | n+1, t => ∫ y in (0:ℝ)..t, term S n (max y 0) * S (max y 0)

def move (S : ℝ → Op H) (t : ℝ) := (∑' n : ℕ, term S (n+1) t) + 1

variable (hc : ContinuousOn S (Ici 0)) (hm : 0 ≤ M) (hb : ∀ t, 0 ≤ t → ‖S t‖ ≤ M)

include hc

lemma primitive_term {n : ℕ} (h : Continuous (term S n)) (t : ℝ) :
    HasDerivAt (term S (n+1)) (term S n (max t 0) * S (max t 0)) t := by
  have hc' : Continuous (fun t : ℝ => term S n (max t 0) * S (max t 0)) :=
    (h.continuousOn.mul hc).comp_continuous (continuous_id.max continuous_const)
      (fun _ => le_max_right _ _)
  exact intervalIntegral.integral_hasDerivAt_right (hc'.intervalIntegrable 0 t)
    hc'.stronglyMeasurable.stronglyMeasurableAtFilter hc'.continuousAt

lemma continuous_term (n : ℕ) : Continuous (term S n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_iff_continuousAt.mpr fun y => (primitive_term hc ih y).continuousAt

include hm hb

lemma norm_term (n : ℕ) (hx : 0 ≤ x) : ‖term S n x‖ ≤ (M*x)^n / n.factorial := by
  induction n generalizing x with
  | zero =>
    rw [term,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp)
  | succ n ih =>
    rw [← mul_one (_ / _)]
    refine factorial_step (m:=n) (C:=M) (B:=1)
      (fun t _ => (primitive_term hc (continuous_term hc n) t).hasDerivWithinAt)
      (by simp [term]) ?_ hx
    intro t ht
    rw [max_eq_left ht,mul_one,mul_comm M (_ / _)]
    exact (norm_mul_le _ _).trans (mul_le_mul (ih ht) (hb t ht) (norm_nonneg _) (by positivity))

lemma summable_term (hx : 0 ≤ x) : Summable (fun n => term S n x) :=
  .of_norm_bounded (summable_pow_div_factorial (M*x)) (fun n => norm_term hc hm hb n hx)

lemma series (hx : 0 ≤ x) : HasSum (fun n => term S n x) (move S x) := by
  have hs := summable_term hc hm hb hx
  rw [← show (∑' n, term S n x) = move S x from ?_]
  · exact hs.hasSum
  rw [← hs.sum_add_tsum_nat_add 1]
  rw [Finset.sum_range_one,term,add_comm]
  rfl

lemma term_majorant (n : ℕ) {t R : ℝ} (ht : t ∈ Ioo (-1) R) (hr : 0 < R) :
    ‖term S n (max t 0) * S (max t 0)‖ ≤ ((M*R)^n / n.factorial) * M := by
  have ht' : max t 0 ≤ R := max_le ht.2.le hr.le
  have hl : 0 ≤ max t 0 := le_max_right _ _
  have hu : ‖term S n (max t 0)‖ ≤ (M*R)^n / n.factorial :=
    (norm_term hc hm hb n hl).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hm hl)
        (mul_le_mul_of_nonneg_left ht' hm) n) (by positivity))
  exact (norm_mul_le _ _).trans (mul_le_mul hu (hb _ hl) (norm_nonneg _) (by positivity))

omit hc hm hb [CompleteSpace H] in
private lemma derive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : ℕ → ℝ} {f g : ℕ → ℝ → E} {R : ℝ} (hu : Summable u)
    (ht : x ∈ Ioo (-1) R) (hf : Summable (fun n => f n x))
    (hd : ∀ n t, HasDerivAt (f n) (g n t) t)
    (he : ∀ n t, t ∈ Ioo (-1) R → ‖g n t‖ ≤ u n) :
    HasDerivAt (fun y => ∑' n, f n y) (∑' n, g n x) x :=
  hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun n t _ => hd n t) he ht hf ht

omit hc hm hb [CompleteSpace H] in
private lemma tail_sum {E : Type*} [NormedAddCommGroup E] {f : ℕ → E}
    (h : Summable f) : Summable (fun n => f (n+1)) := (summable_nat_add_iff 1).mpr h

lemma summed_shift (hx : 0 ≤ x) : Summable (fun n : ℕ => term S (n+1) x) :=
  tail_sum (f:=fun n => term S n x) (summable_term hc hm hb hx)

omit hc hm hb in
private lemma summed_coeff (s c : ℝ) : Summable (fun n : ℕ => (c*s)^n / n.factorial * c) :=
  (summable_pow_div_factorial (c*s)).mul_right c

lemma series_deriv (hx : 0 ≤ x) :
    HasDerivAt (fun t => ∑' n : ℕ, term S (n+1) t)
      (∑' n, term S n (max x 0) * S (max x 0)) x := by
  let R := x+1
  have hR : 0 < R := by unfold R; linarith
  have h₂ : x ∈ Ioo (-1) R := by unfold R; constructor <;> linarith
  exact derive (E:=Op H) (x:=x) (R:=R) (u:=fun n => (M*R)^n / n.factorial * M)
    (f:=fun n => term S (n+1)) (g:=fun n t => term S n (max t 0) * S (max t 0))
    (summed_coeff R M) h₂ (summed_shift hc hm hb hx)
    (fun n => primitive_term hc (continuous_term hc n))
    (fun n _ ht => term_majorant hc hm hb n ht hR)

theorem derivative (hx : 0 ≤ x) : HasDerivAt (move S) (move S x * S x) x := by
  have hh := series_deriv hc hm hb hx
  rw [max_eq_left hx,((series hc hm hb hx).mul_right (S x)).tsum_eq] at hh
  exact hh.add_const (1 : Op H)

omit hc hm hb [CompleteSpace H] in
theorem initial (S : ℝ → Op H) : move S 0 = 1 := by simp [move,term]

end Propagator

end Kpz.Profile.Schur.HalfLine
