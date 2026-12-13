module

public import Squeezing.GraphEnergySharpTransfer
public import Squeezing.GraphEnergySharpClassical

@[expose] public section

/-!
# Affine tests for the classical fluctuation bound

For each collection of guessed spin means we subtract a quadratic loss
from the quantum observable. The estimate on the original state then
provides a Gaussian decrease of the pressure in those guesses, with a
uniform floor of order inverse volume even in modes of zero stiffness.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι] {A : Single} {G σ : Op N}
  {v : ι → Fin N → ℝ} {k : ι → ℝ} {L D q : ℝ}

def precision (N : ℕ) (k : ι → ℝ) (i : ι) := max (k i) (N:ℝ)⁻¹ / 2

def debit (a t : ι → ℝ) := ∑ i, a i * t i ^ 2

omit [Fintype ι] in
theorem precision_pos (hn : 0 < N) (k : ι → ℝ) (i) : 0 < precision N k i :=
  div_pos (lt_max_of_lt_right (by positivity)) (by norm_num)

omit [Fintype ι] in
theorem precision_le (hn : 0 < N) (hu : ∀ i, k i ≤ 1) (i) :
    2*precision N k i ≤ 1 := by
  have hn' : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr hn
  rw [precision,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact max_le (hu i) (inv_le_one_of_one_le₀ hn')

theorem Frame.mean_sq (h : Frame v L) (d : Density σ) (ha : Axis A) (i) :
    mean σ (row A (v i))^2 ≤ (N:ℝ)/4 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v i) (mag σ A)
  rw [h.unit,one_mul] at hh
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun j _ => mag_sq d ha j
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hs
  rw [mean_row]
  linarith only [hh,hs]

omit [Fintype ι] in
theorem debit_le (hn : 0 < N) (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1)
    {x : ℝ} (hx : x^2 ≤ (N:ℝ)/4) (y : ℝ) (i : ι) :
    precision N k i * y^2 ≤ k i*x^2 + (x-y)^2 + 1/4 := by
  have h₁ := mul_le_mul_of_nonneg_left
    (show y^2 ≤ 2*x^2+2*(x-y)^2 by linarith only [sq_nonneg (2*x-y)])
    (precision_pos hn k i).le
  have h₂ := mul_le_mul_of_nonneg_right (precision_le hn (fun i => (hk i).2) i)
    (sq_nonneg (x-y))
  have h₃ : 2*precision N k i ≤ k i + (N:ℝ)⁻¹ := by
    have hm := max_le (le_add_of_nonneg_right (by positivity : 0 ≤ (N:ℝ)⁻¹))
      (le_add_of_nonneg_left (hk i).1)
    unfold precision
    linarith only [hm]
  have h₄ : (N:ℝ)⁻¹ * x^2 ≤ 1/4 := by
    have ht := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (N:ℝ)⁻¹)
    exact ht.trans_eq (by field_simp)
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h₃ (sq_nonneg x),h₄]

theorem Frame.affine (hv : Frame v L) (hn : 0 < N) (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1)
    (hD : 1 ≤ D) (d : Density σ) (ha : Axis A) (t : ι → ℝ) :
    debit (precision N k) t + D*fluct σ A v ≤
      charge σ A v k + D*mean σ (losses A v t) + Fintype.card ι/4 := by
  have hh (i) : precision N k i*t i^2 + D*cov σ (row A (v i)) (row A (v i)) ≤
      k i*mean σ (row A (v i))^2 + D*mean σ (deviation (row A (v i)) (t i)) + 1/4 := by
    rw [deviation_mean d]
    linarith only [debit_le hn hk (hv.mean_sq d ha i) (t i) i,
      mul_le_mul_of_nonneg_right hD (sq_nonneg (mean σ (row A (v i))-t i))]
  have ht := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hh i
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at ht
  rw [debit,fluct,charge,losses,mean_sum]
  linarith only [ht]

end Squeezing.GraphEnergy.Sharp
