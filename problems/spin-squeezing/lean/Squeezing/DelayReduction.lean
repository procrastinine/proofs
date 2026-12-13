module

public import Squeezing.DelayTiming

@[expose] public section

/-!
# Residual phase on the actual charge lattice
-/

noncomputable section
namespace Squeezing.Delay
open ChainOperators Exchange GuardHilbert Conjecture ChargeWave SpinBath
open Real
open scoped InnerProductSpace
variable {N d : ℕ} {x y t h e p w : ℝ} {E b : ℕ → ℝ}


def polynomial (d : ℕ) (E : ℕ → ℝ) (x : ℝ) :=
  ∑ j ∈ Finset.range d, E j * x^(j+1)

theorem lattice (c : Config N) : ∃ k : ℤ, bathCharge c = (k:ℝ) := by
  refine ⟨∑ i, if c i then 1 else -1,?_⟩
  unfold bathCharge
  push_cast
  simp

theorem vanished (c : Config N) (j n : ℕ) (k : ℤ) :
    phase (-(n:ℝ)*(k*period j*(bathCharge c/2)^(j+1))) = 1 := by
  obtain ⟨v,hv⟩ := lattice c
  rw [hv,period,show -(n:ℝ)*((k:ℝ)*(2*π*2^(j+1))*((v:ℝ)/2)^(j+1)) =
      ((-(n:ℤ)*k*v^(j+1):ℤ):ℝ)*(2*π) by
        push_cast
        rw [div_pow]
        field_simp]
  exact QuarticReadout.integer_phase _

theorem sum_vanishes (c : Config N) (n d : ℕ) (k : ℕ → ℤ) :
    phase (-(n:ℝ)*polynomial d (fun j => k j*period j) (bathCharge c/2)) = 1 := by
  induction d with
  | zero => simp [polynomial,phase]
  | succ d ih =>
    rw [polynomial,Finset.sum_range_succ,←polynomial,mul_add,phase_add,ih,vanished,one_mul]

theorem subtract (E b : ℕ → ℝ) (t x : ℝ) (d : ℕ) :
    t * polynomial d E x - polynomial d b x =
      polynomial d (fun i => t*E i-b i) x := by
  simp only [polynomial,Finset.mul_sum,sub_mul,mul_assoc,Finset.sum_sub_distrib]

theorem compare (c : Config N) (n : ℕ) (k : ℕ → ℤ) :
    let R := fun j => t*E j - b j - k j*period j
    ‖wave (polynomial d E) (n*t) (bathCharge c/2) -
       wave (polynomial d b) n (bathCharge c/2)‖ ≤
      n * |polynomial d R (bathCharge c/2)| := by
  intro R
  let x := bathCharge c/2
  let K := fun j => (k j:ℝ)*period j
  have hm : polynomial d R x = t*polynomial d E x-polynomial d b x-polynomial d K x := by
    rw [subtract,←one_mul (polynomial d (fun i => t*E i-b i) x),subtract]
    simp only [R,K,one_mul]
  have hv : phase (-(n:ℝ)*polynomial d b x) =
      phase (-(n:ℝ)*polynomial d b x + -(n:ℝ)*polynomial d K x) := by
    rw [phase_add,sum_vanishes c n d k,mul_one]
  unfold wave
  rw [hv]
  refine (phase_lipschitz _ _).trans_eq ?_
  rw [hm,show -((n:ℝ)*t)*polynomial d E x -
    (-(n:ℝ)*polynomial d b x + -(n:ℝ)*polynomial d K x) =
    -(n:ℝ)*(t*polynomial d E x-polynomial d b x-polynomial d K x) by ring,
    abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg _)]

theorem SetAt.residual (s : SetAt E b d t) :
    ∃ R : ℕ → ℝ, (∀ i < d, |R i| ≤ budget E i*|E i|) ∧
    ∀ N n : ℕ, ∀ c : Config N,
      ‖wave (polynomial d E) (n*t) (bathCharge c/2) -
       wave (polynomial d b) n (bathCharge c/2)‖ ≤
        n * |polynomial d R (bathCharge c/2)| := by
  classical
  let k := fun i => if hi : i < d then Classical.choose (s i hi) else 0
  refine ⟨fun i => t*E i-b i - k i*period i, ?_, fun N n c => compare c n k⟩
  intro i hi
  simpa only [k,dite_eq_left hi] using Classical.choose_spec (s i hi)

theorem cost_small (j : ℕ) (hr : ∀ i < j, period i / |E i| * |E j| ≤ w) :
    budget E j * |E j| ≤ j*w := by
  rw [budget,Finset.sum_mul]
  refine (Finset.sum_le_sum fun i hi => hr i (Finset.mem_range.mp hi)).trans_eq ?_
  simp

end Squeezing.Delay
