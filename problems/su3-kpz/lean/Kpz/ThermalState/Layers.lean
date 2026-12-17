import Kpz.ThermalState.Duhamel

/-!
# Imaginary-time locality from successive layers

An operator starts in a finite interval. At each step we allow the
Hamiltonian to act on a larger interval. In one dimension the new bonds
are bounded in number and commute with the operator evolved two steps
earlier. These two properties suffice for factorial decay of successive
differences at arbitrary imaginary time.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Interval
namespace Kpz.ThermalState
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The hypotheses on the increasing regions around an observable.
One may absorb the inverse temperature into `H`. -/
structure Layers (H : ℕ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) (K : ℝ) : Prop where
  step : ∀ n, 2 * ‖H n - H (n+1)‖ ≤ K
  outer : ∀ n, Commute (H (n+1) - H (n+2)) A
  inner : ∀ n, Commute (H n) (H (n+1) - H (n+2))

/-- The evolution on the preceding interval. At the initial step
the entire starting operator counts as a new contribution. -/
def previous (H : ℕ → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) : ℕ → ℝ → Matrix ι ι ℂ
  | 0, _ => 0
  | n+1, t => imaginary (H n) t A

namespace Layers

variable {H : ℕ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} {K : ℝ} (L : Layers H A K)

include L

theorem nonneg : 0 ≤ K := (by positivity : 0 ≤ 2 * ‖H 0 - H (0+1)‖).trans (L.step 0)

theorem size (n : ℕ) : 2 * ‖H n‖ ≤ 2 * ‖H 0‖ + n*K := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs := L.step n
    rw [norm_sub_rev] at hs
    have h := norm_le_norm_sub_add (H (n+1)) (H n)
    rw [Nat.cast_succ]
    linarith

theorem comm_previous (n : ℕ) (t : ℝ) :
    Commute (H n - H (n+1)) (previous H A n t) := by
  cases n with
  | zero => exact Commute.zero_right _
  | succ n =>
    have h := L.inner n
    exact ((commute_weight _ _ h).symm.mul_right (L.outer n)).mul_right
      (commute_weight _ _ h).symm

omit L in
private theorem integral_step (m J K s : ℝ) (n : ℕ) :
    (∫ t in (0:ℝ)..s,
      m * Real.exp ((J + ((n+1:ℕ):ℝ)*K) * s) * K^(n+1) / n.factorial * t^n) =
    m * Real.exp ((J + ((n+1:ℕ):ℝ)*K) * s) * K^(n+1) / (n+1).factorial * s^(n+1) := by
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_mul_eq_div_div]
  ring

omit L in
private theorem scalar_step {m J K s t a b e : ℝ} (n : ℕ) (hm : 0 ≤ m) (hK : 0 ≤ K)
    (ht : 0 ≤ t) (ht' : t ≤ s) (hb : 0 ≤ b) (he : 0 ≤ e)
    (ha : 2*a ≤ J + ((n+1:ℕ):ℝ)*K) (hb' : 2*b ≤ K)
    (he' : e ≤ m * Real.exp ((J + n*K)*t) * K^n / n.factorial * t^n) :
    Real.exp (2 * (s-t) * a) * (2*b*e) ≤
      m * Real.exp ((J + ((n+1:ℕ):ℝ)*K) * s) * K^(n+1) / n.factorial * t^n := by
  have hx : 2 * (s-t) * a ≤ (J + ((n+1:ℕ):ℝ)*K) * (s-t) := by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr ht')
  have hy : (J + n*K) * t ≤ (J + ((n+1:ℕ):ℝ)*K) * t := by
    gcongr
    exact n.le_succ
  calc
    _ ≤ Real.exp ((J + ((n+1:ℕ):ℝ)*K) * (s-t)) *
        (K * (m * Real.exp ((J + n*K)*t) * K^n / n.factorial * t^n)) := by
      exact mul_le_mul (Real.exp_le_exp.mpr hx) (mul_le_mul hb' he' he hK)
        (by positivity) (Real.exp_pos _).le
    _ ≤ Real.exp ((J + ((n+1:ℕ):ℝ)*K) * (s-t)) *
        (K * (m * Real.exp ((J + ((n+1:ℕ):ℝ)*K)*t) * K^n / n.factorial * t^n)) := by
      have he₁ := Real.exp_le_exp.mpr hy
      gcongr
    _ = _ := by
      rw [show (J + ((n+1:ℕ):ℝ)*K) * (s-t) = (J + ((n+1:ℕ):ℝ)*K)*s -
        (J + ((n+1:ℕ):ℝ)*K)*t by ring, Real.exp_sub, pow_succ]
      have hx₁ := (Real.exp_pos ((J + ((n+1:ℕ):ℝ)*K)*t)).ne'
      field_simp

variable [Nonempty ι]

/-- Factorial suppression in the number of layers. -/
theorem factorial (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ‖imaginary (H n) s A - previous H A n s‖ ≤
    ‖A‖ * Real.exp ((2 * ‖H 0‖ + n*K)*s) * K^n / n.factorial * s^n := by
  induction n generalizing s with
  | zero =>
    simp only [previous, sub_zero, Nat.cast_zero, zero_mul, add_zero, pow_zero,
      mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    simpa only [abs_of_nonneg hs, mul_right_comm (2:ℝ) s, mul_comm ‖A‖] using
      norm_imaginary (H 0) A s
  | succ n ih =>
    rw [previous, norm_sub_rev, ← integral_step]
    apply norm_imaginary_difference _ _ _ _ hs (previous H A n) (L.comm_previous n)
    · exact (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
    · intro t ht
      exact scalar_step n (norm_nonneg A) L.nonneg ht.1 ht.2 (norm_nonneg _) (norm_nonneg _)
        (L.size (n+1)) (L.step n) (ih ht.1)

/-- A fixed geometric majorant for the factorial estimate. -/
theorem geometric (n : ℕ) :
    ‖imaginary (H n) 1 A - previous H A n 1‖ ≤
      ‖A‖ * Real.exp (2 * ‖H 0‖ + 2*K*Real.exp K) * (1/2)^n := by
  refine (L.factorial n zero_le_one).trans ?_
  have hk := L.nonneg
  have hv := Real.pow_div_factorial_le_exp (2*K*Real.exp K) (by positivity) n
  rw [mul_one, one_pow, mul_one, Real.exp_add, Real.exp_nat_mul, Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le)
      (norm_nonneg A)) (by positivity))
  rw [mul_pow, mul_pow, one_div, inv_pow]
  field_simp
  exact le_rfl

/-- When only the first `r` layers are kept, the error is exponentially
small in `r`, independently of the number of remaining layers. -/
theorem truncation {r n : ℕ} (hrn : r ≤ n) :
    ‖imaginary (H n) 1 A - imaginary (H r) 1 A‖ ≤
      ‖A‖ * Real.exp (2 * ‖H 0‖ + 2*K*Real.exp K) * (1/2)^r := by
  let F (i : ℕ) := imaginary (H i) 1 A
  let c := ‖A‖ * Real.exp (2 * ‖H 0‖ + 2*K*Real.exp K)
  have hsum : F n - F r = ∑ i ∈ Finset.Ico r n, (F (i+1) - F i) := by
    rw [Finset.sum_Ico_eq_sub _ hrn, Finset.sum_range_sub, Finset.sum_range_sub,
      sub_sub_sub_cancel_right]
  change ‖F n - F r‖ ≤ c * (1/2)^r
  rw [hsum]
  calc
    _ ≤ ∑ i ∈ Finset.Ico r n, c * (1/2)^(i+1) :=
      norm_sum_le_of_le _ (fun i _ => L.geometric (i+1))
    _ = (c * (1/2)) * ∑ i ∈ Finset.Ico r n, (1/2:ℝ)^i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_succ]; ring
    _ ≤ (c * (1/2)) * ((1/2:ℝ)^r / (1-1/2)) :=
      mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num))
        (by unfold c; positivity)
    _ = _ := by ring

theorem bounded (n : ℕ) :
    ‖imaginary (H n) 1 A‖ ≤ 2 * (‖A‖ * Real.exp (2 * ‖H 0‖ + 2*K*Real.exp K)) := by
  rw [two_mul]
  exact (norm_le_norm_sub_add _ (imaginary (H 0) 1 A)).trans
    (add_le_add (by simpa using L.truncation (Nat.zero_le n))
      (by simpa [previous] using L.geometric 0))

end Layers
end Kpz.ThermalState
