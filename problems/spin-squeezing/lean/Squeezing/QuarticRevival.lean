module

public import Squeezing.QuarticReadout
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# The optimal power from a fixed quartic correction

On a volume N the charge has the form k − N/2. Consequently each
multiple of 2π in the quadratic phase changes the state by a scalar,
including when N is odd. Rounding the number of these revolutions
to an integer leaves an error within the tolerance of the quartic
readout estimate.
-/

noncomputable section
namespace Squeezing.QuarticReadout
open ChainOperators GuardHilbert Conjecture ChargeWave Exchange SpinBath
open QuarticThermal Axial Real

variable {N : ℕ} {K : Op N} {r : ℝ}

theorem charge_square (x : Config N) :
    ∃ k : ℤ, (bathCharge x/2)^2 = (N:ℝ)^2/4 + k := by
  let j : ℤ := ∑ i, if x i then (1:ℤ) else 0
  have he : bathCharge x = 2*(j:ℝ) - N := by
    unfold bathCharge j
    push_cast
    rw [Finset.mul_sum]
    have hn : (N:ℝ) = ∑ _ : Fin N, (1:ℝ) := by simp
    rw [hn,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    cases x i <;> norm_num
  refine ⟨j^2-j*N,?_⟩
  rw [he]
  push_cast
  ring

theorem integer_phase (k : ℤ) : phase (k*(2*π)) = 1 := by
  unfold phase
  rw [←Complex.exp_int_mul_two_pi_mul_I k]
  push_cast
  congr 1
  ring

def rounds (r : ℝ) : ℕ := ⌊r/(48*π)⌋₊

def duration (r : ℝ) := 2*π*rounds r + 1/(2*r^3)

theorem timing (hr : 1536 ≤ r) :
    r/48 ≤ duration r ∧ duration r ≤ r ∧ |duration r-r/24| ≤ 7 := by
  have hp : 0 < r := by linarith
  have h₁ : (rounds r : ℝ) ≤ r/(48*π) := Nat.floor_le (by positivity)
  have h₂ : r/(48*π) < (rounds r : ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : 1/(2*r^3) ≤ 1 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ)<2*r^3)]
    have hh := one_le_pow₀ (by linarith : 1≤r) (n:=3)
    linarith
  have h₄ : 0 < 1/(2*r^3) := by positivity
  rw [le_div_iff₀ (by positivity : (0:ℝ)<48*π)] at h₁
  rw [div_lt_iff₀ (by positivity : (0:ℝ)<48*π)] at h₂
  unfold duration
  rw [abs_le]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [Real.pi_lt_d2]

theorem reduction (hr : 0 < r) (hn : r^5=N) :
    state N (wave (potential N 1) (duration r*N)) =
      phase (-(2*π*rounds r)*((N:ℝ)^2/4)) •
        state N (wave (energy r (duration r)) 1) := by
  apply PiLp.ext; intro x
  let m := bathCharge x/2
  obtain ⟨k,hk⟩ := charge_square x
  have he : (-(duration r*N))*potential N 1 m =
      (-(2*π*rounds r)*((N:ℝ)^2/4) + -1*energy r (duration r) m) +
        ((-(rounds r:ℤ)*k : ℤ):ℝ)*(2*π) := by
    push_cast
    change m^2 = (N:ℝ)^2/4+k at hk
    unfold energy potential duration
    rw [←hn] at hk ⊢
    field_simp
    linear_combination - 16 * r^13 * π * (rounds r:ℝ) * hk
  simp only [apply_state,PiLp.smul_apply,smul_eq_mul,wave]
  rw [he,phase_add,integer_phase,mul_one,phase_add,mul_assoc]

theorem revived (hK : Rotational K) (hr : 1536 ≤ r) (hn : r^5=N) :
    let ψ := Protection.schrodinger (K + profile N (potential N 1))
      (duration r*N) (plusX N)
    (N:ℝ)/2 - 384*r^4 ≤ expval (jx N) ψ ∧ squeezeWitness ψ (10^6/r^4) := by
  have hp : 0 < r := by linarith
  have hN : 0 < N := Nat.cast_pos (α:=ℝ) |>.mp (by rw [←hn]; positivity)
  obtain ⟨hl,hu,hc⟩ := timing hr
  have hd : 0 ≤ duration r := by linarith
  have hh := readout hN hr hn hd hu hc
  have hcom := Rotational.commute_profile hK.z (potential N 1)
  dsimp only
  rw [hK.mean_x _ hcom,hK.witness _ hcom,evolution,reduction hp hn]
  simp only [squeezeWitness,ChainPhase.expval_phase _ _ _ (norm_phase _),
    ChainPhase.variance_phase _ _ _ (norm_phase _)]
  exact hh

end Squeezing.QuarticReadout
