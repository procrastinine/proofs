module

public import Squeezing.ChargeWave

@[expose] public section

/-!
# Mean square control of cubic charge errors

On the fully polarized product the axial spin has binomial weights. Both
the linear term and the cubic term divided by N have a mean square of
order N. This is the norm in which the spin readout needs to be accurate.
-/

noncomputable section
namespace Squeezing.ChargeWave
open ChainOperators Exchange SpinBath
open scoped InnerProductSpace

def envelope (N : ℕ) (m : ℝ) : ℝ := 1 + |m| + |m|^3/N

theorem envelope_pos (N : ℕ) (m : ℝ) : 0 < envelope N m := by
  unfold envelope; positivity

theorem charge_le (N : ℕ) (m : ℝ) : |m| ≤ envelope N m := by
  unfold envelope
  linarith [show 0 ≤ |m|^3/(N:ℝ) by positivity]

theorem cubic_le {N : ℕ} (hn : 1 ≤ (N:ℝ)) (m : ℝ) :
    (1+|m|^3)/N ≤ envelope N m := by
  have hh : 1/(N:ℝ) ≤ 1 := by rw [div_le_iff₀ (by linarith : 0 < (N:ℝ))]; linarith
  rw [add_div,envelope]
  linarith [abs_nonneg m]

theorem envelope_sq (N : ℕ) (m : ℝ) :
    envelope N m ^ 2 ≤ 3 * (1 + m^2 + m^6/(N:ℝ)^2) := by
  have step (x y : ℝ) : (1+x+y)^2 ≤ 3*(1+x^2+y^2) := by
    linarith only [sq_nonneg (x-y),sq_nonneg (x-1),sq_nonneg (y-1)]
  apply (step |m| (|m|^3/N)).trans
  rw [div_pow,←pow_mul,sq_abs,show (3:ℕ)*2=6 by decide,
    show |m|^6=m^6 by rw [←show (2:ℕ)*3=6 by decide,pow_mul,sq_abs,pow_mul]]

variable {N : ℕ}

theorem envelope_sum (hN : 0 < N) :
    (∑ x : Config N, envelope N (bathCharge x/2)^2) ≤ (2:ℝ)^N * (6*N) := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have h6 : (∑ x : Config N, (bathCharge x / 2)^6)/(2:ℝ)^N ≤ (15/64)*(N:ℝ)^3 := by
    have hh := BinomialMoment.even hN 3
    norm_num [BinomialMoment.C] at hh
    exact hh
  have h2 := BinomialMoment.second N
  have hz : (0:ℝ)<2^N := by positivity
  have h6' : (∑ x : Config N, (bathCharge x / 2)^6)/(N:ℝ)^2 ≤ (15/64)*(N:ℝ)*2^N := by
    rw [div_le_iff₀ (by positivity : 0 < (N:ℝ)^2)]
    linarith only [(div_le_iff₀ hz).mp h6]
  apply (Finset.sum_le_sum (s:=Finset.univ)
    (fun x : Config N => fun _ => envelope_sq N (bathCharge x/2))).trans
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.sum_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [show Fintype.card (Config N) = 2^N by simp [Config]]
  push_cast
  linarith only [h6',(div_eq_iff hz.ne').mp h2,mul_le_mul_of_nonneg_right hn hz.le,
    mul_nonneg hp.le hz.le]

theorem norm_from_coordinates {v : Space N} (hN : 0<N) {D : ℝ}
    (h : ∀ x, ‖v x‖ ≤ D * envelope N (bathCharge x/2) * ‖plusX N x‖) :
    ‖v‖^2 ≤ 6*D^2*N := by
  have hc (x : Config N) : ‖plusX N x‖^2 = 1/(2:ℝ)^N := by
    change ‖(((Real.sqrt (Fintype.card (Config N):ℝ))⁻¹:ℝ):ℂ)‖^2 = _
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,inv_pow,Real.sq_sqrt (by positivity)]
    simp [Config]
  rw [PiLp.norm_sq_eq_of_L2]
  apply (Finset.sum_le_sum (fun x _ => pow_le_pow_left₀ (norm_nonneg _) (h x) 2)).trans
  simp only [mul_pow,hc,←Finset.sum_mul,←Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (envelope_sum hN) (sq_nonneg D)) (by positivity)).trans
  exact le_of_eq (by field_simp)

theorem norm_from_envelope (hN : 0<N) {D : ℝ} {u : ℝ → ℂ}
    (h : ∀ m, ‖u m‖ ≤ D * envelope N m) : ‖state N u‖^2 ≤ 6*D^2*N := by
  apply norm_from_coordinates hN
  intro x
  rw [apply_state,norm_mul]
  exact mul_le_mul_of_nonneg_right (h _) (norm_nonneg _)

end Squeezing.ChargeWave
