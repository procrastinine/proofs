module

public import Quench.Potts.Pressure.VacuumPolynomial

/-!
# An extensive lower bound wherever inversion has small error
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pressure

open Real Matrix Inversion

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l ε : ℝ}
  {P : Bulk l} (Ω : Vacuum (finRotate n) C) {z w : ℂ}

theorem amplitude_floor (hl : 0 ≤ l) (hl' : l < π/2) (hz : z ∈ Inversion.strip) :
    1/4 ≤ ‖amplitude l (1-z)‖^2 := by
  have he := congrArg norm (amplitude_identity hl hl' z)
  rw [norm_one] at he
  have hv : ‖amplitude l z‖ ≤ ‖amplitude l (1-z)‖ := by
    rw [amplitude,amplitude,norm_div,norm_div]
    exact div_le_div_of_nonneg_right (wave_le hl hl' hz) (norm_nonneg _)
  have hc := Inversion.cos_pos hl hl'
  have hm : ‖2 * (cos l:ℂ) * amplitude l (1-z) * amplitude l z‖ ≤
      2 * ‖amplitude l (1-z)‖^2 := by
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_of_nonneg hc.le,sq,← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num)
      (cos_le_one _)) (norm_nonneg _)) hv (norm_nonneg _) (by positivity)
  have ha := (norm_add_le _ _).trans (add_le_add
    (norm_add_le (amplitude l (1-z)^2) (amplitude l z^2)) hm)
  rw [he,norm_pow,norm_pow] at ha
  linarith [pow_le_pow_left₀ (norm_nonneg _) hv 2]

omit [DecidableEq C] in
theorem weight_one (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z ∈ Inversion.strip) : ‖weight l z‖ ≤ 1 := by
  have hc : 1 ≤ 2*cos l := by
    have hh := Inversion.cos_pos hl hl'
    nlinarith [one_le_q (C := C)]
  exact (le_mul_of_one_le_left (norm_nonneg _) hc).trans (weight_norm hl hl' hz)

omit [Nonempty C] in
theorem entry {r : ℂ} (hc : q C ≤ 4) (hr : ‖r‖ ≤ 1) (b a : Fin n → C) :
    ‖transfer C (finRotate n) r b a‖ ≤ (10:ℝ)^n := by
  have hd (x y : C) : ‖(if x=y then 1 else 0 : ℂ)‖ ≤ 1 := by
    split <;> simp
  rw [transfer,Matrix.of_apply,norm_prod]
  have h₁ (x y : C) : ‖(if x=y then 1 else 0 : ℂ)+r‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith [hd x y])
  have h₂ (x y : C) : ‖1 + (Fintype.card C : ℂ) * r * (if x=y then 1 else 0 : ℂ)‖ ≤ 5 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one,norm_mul,norm_mul,Complex.norm_natCast]
    unfold q at hc
    linarith [mul_le_of_le_one_right (by positivity : 0 ≤ Fintype.card C * ‖r‖) (hd x y),
      mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Fintype.card C)) hr]
  refine le_trans (b := ∏ _i : Fin n, (2:ℝ)*5) ?_ (by simp;norm_num)
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (h₁ _ _) (h₂ _ _) (norm_nonneg _) (by norm_num)

theorem value {r : ℂ} (L : RowLine C (finRotate n)) (hc : q C ≤ 4) (hr : ‖r‖ ≤ 1) :
    ‖L.value (transfer C (finRotate n) r)‖ ≤ (40:ℝ)^n := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun a => ‖L.v a‖) univ_nonempty
  have hp : 0 < ‖L.v i‖ := (norm_pos_iff.mpr L.pivot_ne).trans_le (hi L.pivot (mem_univ _))
  rw [← mul_le_mul_iff_left₀ hp,← norm_mul,← smul_eq_mul,← Pi.smul_apply,← L.transfer_eigen]
  rw [mulVec,dotProduct]
  refine (norm_sum_le _ _).trans ((sum_le_sum (s := Finset.univ) (fun j _ =>
    show ‖transfer C (finRotate n) r i j * L.v j‖ ≤ (10:ℝ)^n * ‖L.v i‖ by
      rw [norm_mul]
      exact mul_le_mul (entry hc hr _ _) (hi j (mem_univ _)) (norm_nonneg _) (by positivity))).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,← mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by unfold q at hc;linarith) n) (norm_nonneg _)

theorem entire_floor (L : RowLine C (finRotate n)) (hn : 0 < n)
    (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hz : z ∈ Inversion.strip) (hh : (q C-1) * ‖scale z‖^(2*n) ≤ 1/2) :
    exp (-320*n) ≤ ‖L.entireValue l z‖ := by
  have h := (L.norm_value_le (L.remainder_eigen (weight l (-z)) (weight l z))).trans
    ((strip_inversion hn hq hl hl' hz).trans hh)
  have h₁ := norm_sub_norm_le 1
    (star (L.value (transfer C (finRotate n) (star (weight l (-z))))) *
      L.value (transfer C (finRotate n) (weight l z)))
  rw [norm_sub_rev,norm_one,norm_mul,norm_star] at h₁
  have h₂ := value L (q_le hq)
    (r := star (weight l (-z))) (by rw [norm_star];exact weight_one hq hl hl' (strip_neg hz))
  have he : 1/2 ≤ 40^n * ‖L.value (transfer C (finRotate n) (weight l z))‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
    linarith
  have hm : 1/2 ≤ 160^n * ‖L.entireValue l z‖ := by
    rw [L.entire_eq hl hl' hz,norm_mul,norm_pow,Fintype.card_fin,← mul_assoc,pow_mul,← mul_pow]
    exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
      (by linarith [amplitude_floor hl hl' hz]) n) (norm_nonneg _))
  have hu : 2*160^n ≤ exp (320*n) := by
    rw [mul_comm (320:ℝ),exp_nat_mul]
    refine le_trans (b := (2*160:ℝ)^n) ?_ (pow_le_pow_left₀ (by norm_num)
      (by linarith [add_one_le_exp 320]) n)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hn.ne') (by positivity)
  rw [neg_mul,exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
  linarith [mul_le_mul_of_nonneg_right hu (norm_nonneg (L.entireValue l z))]

end Quench.Potts.Pressure
end
