module

public import Squeezing.DelayReduction
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# The timing error on the binomial spin wave

A single observation time works for every integer occupation. Both
the state discrepancy and the discrepancy after applying the conserved
spin are controlled by the lower-coefficient time budget.
-/

noncomputable section
namespace Squeezing.Delay
open ChainOperators Exchange GuardHilbert Conjecture ChargeWave SpinBath
open Real
open scoped InnerProductSpace
variable {N d : ℕ} {x y t h e p w : ℝ} {E b : ℕ → ℝ}


open Finset BinomialMoment

def loss (N d l : ℕ) (E : ℕ → ℝ) :=
  (d:ℝ) * ∑ j ∈ range d,
    (budget E j * |E j|)^2 * (C (j+1+l) * (N:ℝ)^(j+1+l))

def weighted (l : ℕ) (u : ℝ → ℂ) := fun m => ((m^l:ℝ):ℂ)*u m

theorem weighted_zero (u : ℝ → ℂ) : weighted 0 u = u := by
  funext m
  simp [weighted]

theorem weighted_one (u : ℝ → ℂ) :
    state N (weighted 1 u) = jz N (state N u) := by
  rw [z_state]
  congr 1
  funext m
  simp [weighted]

theorem subtract_state (N : ℕ) (u v : ℝ → ℂ) :
    state N u - state N v = state N (fun m => u m-v m) := by
  apply PiLp.ext
  intro c
  simp only [PiLp.sub_apply,apply_state,sub_mul]

theorem weighted_poly {R : ℕ → ℝ} (l : ℕ)
    (hr : ∀ j < d, |R j| ≤ budget E j*|E j|) (m : ℝ) :
    (|m|^l * |polynomial d R m|)^2 ≤
    d * ∑ j ∈ range d, (budget E j*|E j|)^2 * m^(2*(j+1+l)) := by
  rw [←abs_pow,←abs_mul,sq_abs,polynomial,Finset.mul_sum]
  have h := sq_sum_le_card_mul_sum_sq (s:=range d)
    (f:=fun i => m^l*(R i*m^(i+1)))
  rw [card_range] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (by positivity))
  rw [show m^l*(R j*m^(j+1)) = R j*m^(j+1+l) by rw [pow_add]; ring,mul_pow,
    mul_comm 2 _,pow_mul]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hr j (mem_range.mp hj)) 2)
    (sq_nonneg _)

theorem error_sq (hn : 0 < N) (ht : SetAt E b d t) (n l : ℕ) :
    ‖state N (weighted l (wave (polynomial d E) (n*t))) -
      state N (weighted l (wave (polynomial d b) n))‖^2 ≤ (n:ℝ)^2 * loss N d l E := by
  obtain ⟨R,hr,h⟩ := ht.residual
  rw [subtract_state,ChargeWave.norm_sq]
  let x := fun c : Config N => bathCharge c/2
  have hp (c : Config N) :
      ‖weighted l (wave (polynomial d E) (n*t)) (x c) -
        weighted l (wave (polynomial d b) n) (x c)‖^2 ≤
      (n:ℝ)^2 * (d * ∑ j ∈ range d, (budget E j*|E j|)^2 * (x c)^(2*(j+1+l))) := by
    rw [weighted,weighted,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_pow]
    refine le_trans (b:=((n:ℝ)*(|x c|^l*|polynomial d R (x c)|))^2) ?_ ?_
    · apply pow_le_pow_left₀ (by positivity)
      rw [mul_left_comm (n:ℝ)]
      exact mul_le_mul_of_nonneg_left (h N n c) (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (weighted_poly l hr _) (sq_nonneg _)
  refine (div_le_div_of_nonneg_right (sum_le_sum fun c _ => hp c)
    (by positivity : 0 ≤ (2:ℝ)^N)).trans ?_
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_comm,mul_div_assoc,mul_div_assoc,loss]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_div]
  refine sum_le_sum fun j _ => ?_
  rw [←Finset.mul_sum,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (even hn _) (sq_nonneg _)

theorem spin_timing (he : ∀ i < d, E i ≠ 0) (ht : t*E d = b d) :
    ∃ T : ℝ, t ≤ T ∧ T ≤ t+budget E d ∧
      ∀ N : ℕ, 0 < N → ∀ n : ℕ,
        let ψ := Protection.schrodinger (Axial.profile N (polynomial (d+1) E)) (n*T) (plusX N)
        let φ := Protection.schrodinger (Axial.profile N (polynomial (d+1) b)) n (plusX N)
        ‖ψ-φ‖^2 ≤ (n:ℝ)^2*loss N (d+1) 0 E ∧
        ‖jz N (ψ-φ)‖^2 ≤ (n:ℝ)^2*loss N (d+1) 1 E := by
  obtain ⟨T,h1,h2,h3⟩ := from_top he ht
  refine ⟨T,h1,h2,?_⟩
  intro N hn n
  dsimp only
  rw [evolution,evolution,map_sub]
  exact ⟨by simpa only [weighted_zero] using error_sq hn h3 n 0,
    by simpa only [weighted_one] using error_sq hn h3 n 1⟩

end Squeezing.Delay
