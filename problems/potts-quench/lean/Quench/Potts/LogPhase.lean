module

public import Quench.Potts.LogBounds
public import Quench.Potts.RowMomentum

/-!
# Determining the momentum branch and the sharp harmonic coefficient
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.RowLine.LogRow

open Real Set

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l Y : ℝ}
  {L : RowLine C (finRotate n)} {P : Bulk l} {z : ℂ}

variable (R : L.LogRow P Y)

open Interpolation

variable {T B : ℝ}

theorem compact_tube (hb : B < Y) : compact B ⊆ tube Y := by
  rintro w ⟨hl,hr,hi⟩
  exact ⟨by linarith,by linarith,abs_lt.mp (hi.trans_lt hb)⟩

theorem error_estimate (h₁ : 1/16 ≤ B) (h₂ : B+1 ≤ T) (h₃ : T+1 ≤ Y)
    (hz : z ∈ compact B) :
    ‖error R.g z‖ ≤ 160120*150000*exp (π*B)^4 / exp (π*T)^3 :=
  projection h₁ h₂ (fun _ hw => R.analytic _ (compact_tube (by linarith : B < Y) hw))
    (fun _ ha => R.data ha (by linarith) h₃) hz

theorem zero_bound (ht : 1 ≤ T) (hy : T+1 ≤ Y) :
    ‖R.g 0‖ ≤ 300000 / exp (π*T) + 2401800000 / exp (π*T)^3 := by
  have h := (R.data (a := 0) (by norm_num) ht hy).sample_le 0
  have he := Interpolation.recover (T := T) (fun _ ha => R.data ha ht hy)
    (compact_zero (by norm_num : (0:ℝ) ≤ 0)) (by linarith)
  norm_num at he h
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add he h).trans_eq (by ring))

theorem zero_small (hy : 21 ≤ Y) : ‖R.g 0‖ ≤ 1 := by
  have he : (1000000:ℝ) ≤ exp (π*20) := by
    have hu : 3 ≤ exp π := by linarith [two_le_pi,add_one_le_exp π]
    have hv := pow_le_pow_left₀ (by norm_num) hu 20
    rw [← exp_nat_mul,Nat.cast_ofNat,mul_comm] at hv
    exact le_trans (by norm_num) hv
  refine (R.zero_bound (T := 20) (by norm_num) (by linarith)).trans ?_
  exact (add_le_add (div_le_div_of_nonneg_left (by norm_num) (by norm_num) he)
    (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (pow_le_pow_left₀ (by norm_num) he 3))).trans (by norm_num)

/-- The logarithm chosen at the centre has no extra winding at the endpoint. -/
theorem zero_value (hy : 21 ≤ Y) : R.g 0 = -((L.momentum:ℂ) * Complex.I) := by
  apply neg_eq_iff_eq_neg.mp
  have hu := (Complex.abs_im_le_norm (R.g 0)).trans (R.zero_small hy)
  have hx : |(-R.g 0).im| < π := by
    rw [Complex.neg_im,abs_neg]
    linarith [two_le_pi]
  refine Complex.exp_inj_of_neg_pi_lt_of_le_pi (abs_lt.mp hx).1 (abs_lt.mp hx).2.le
    (by simpa using L.momentum_mem.1) (by simpa using L.momentum_mem.2) ?_
  rw [Complex.exp_neg,R.value_zero,L.shift_exp,Complex.exp_neg,inv_inv]

theorem principal_value (hy : 21 ≤ Y) (w : ℂ) :
    Interpolation.principal R.g w =
      -(L.rate P : ℂ) * stripSin w - ((L.momentum:ℂ)*Complex.I) * stripCos w := by
  unfold Interpolation.principal harmonic
  rw [R.zero_value hy,R.endpoint_deriv.deriv]
  push_cast
  field_simp
  ring

/-- Uniform cubic accuracy for a single unnormalized row pair, with
the leading bulk pressure removed. -/
theorem phase (h₀ : 21 ≤ Y) (h₁ : 1/16 ≤ B) (h₂ : B+1 ≤ T) (h₃ : T+1 ≤ Y)
    (hz : z ∈ compact B) :
    ‖R.g z - (-(L.rate P : ℂ)*stripSin z - ((L.momentum:ℂ)*Complex.I)*stripCos z)‖ ≤
      160120*150000*exp (π*B)^4 / exp (π*T)^3 := by
  rw [← R.principal_value h₀]
  exact R.error_estimate h₁ h₂ h₃ hz

end Quench.Potts.RowLine.LogRow
end
