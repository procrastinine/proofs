module

public import Quench.Thermal.Towers.Expansion

/-!
# Evaluation of the chiral kernel

The polynomial recurrence reduces the coefficients to a gamma ratio
and one Cauchy denominator. For the frequency where the two offsets
sum to B, the apparent pole instead gives a single nonzero coefficient.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

namespace Offsets

variable (o : Offsets) {x : ℝ}

theorem kernel_eq (hx : NonPole x) (hu : NonPole (x+o.B-1)) (j : ℕ) :
    o.kernel j x = R o.B 1 j * Gamma x / Gamma (x+o.B-1) / (j+(x+o.B-1)) := by
  have hγ := Gamma_pos_of_pos o.B_mem.1
  have he : Gamma (x+o.B) = (x+o.B-1) * Gamma (x+o.B-1) :=
    by simpa only [sub_add_cancel] using Gamma_add_one hu.ne
  have hp := hu.ne
  have hg := hu.gamma
  induction j generalizing x with
  | zero =>
    rw [kernel,he]
    simp only [R,G,Nat.cast_zero,zero_add,Gamma_one,div_one,div_div,mul_comm (x+o.B-1)]
  | succ j ih =>
    have hh : x+1+o.B-1 = (x+o.B-1)+1 := by ring
    have hk : NonPole (x+1+o.B-1) := hh.symm ▸ hu.succ
    have hr := hu.succ j
    have hi := J_pos j
    have hi' : Gamma (x+1+o.B) = (x+1+o.B-1)*Gamma (x+1+o.B-1) :=
      by simpa only [sub_add_cancel] using Gamma_add_one hk.ne
    rw [kernel,ih hx.succ hk hi' hk.ne hk.gamma,hh,Gamma_add_one hx.ne,Gamma_add_one hu.ne,he,
      factorAt,R_succ o.B_mem.1 zero_lt_one,Nat.cast_succ,
      show (j:ℝ)+1+(x+o.B-1) = j+(x+o.B-1+1) by ring,J]
    field_simp
    ring

private theorem kernel_origin (j : ℕ) :
    o.kernel (j+1) (1-o.B) = 0 := by
  have hp := o.B_mem.1
  have hh : 0 < 1-o.B := o.beta_range.1
  have hu : 1-o.B+1+o.B-1 = 1 := by ring
  have hq : NonPole (1-o.B+1+o.B-1) := by rw [hu];exact nonPole_pos zero_lt_one
  have he : 1-o.B+o.B = 1 := by ring
  rw [kernel,o.kernel_eq (nonPole_pos (by linarith)) hq,hu,he,Gamma_one,
    Gamma_add_one hh.ne',factorAt,J]
  have hg := Gamma_pos_of_pos hp
  field_simp
  ring

theorem kernel_delta (j i : ℕ) :
    sin (π*o.B)/π * o.kernel j (1-o.B-i) = spike j i := by
  have hB := sine_pos o.B_mem
  have hπ := pi_pos
  induction j generalizing i with
  | zero =>
    cases i with
    | zero =>
      rw [kernel,Nat.cast_zero,sub_zero,sub_add_cancel,Gamma_one,div_one,
        Gamma_mul_Gamma_one_sub,spike,ite_eq_left rfl]
      field_simp
    | succ i =>
      rw [kernel,Nat.cast_succ,show 1-o.B-((i:ℝ)+1)+o.B = -i by ring,
        Gamma_neg_nat_eq_zero,div_zero,mul_zero]
      simp [spike]
  | succ j ih =>
    cases i with
    | zero =>
      rw [Nat.cast_zero,sub_zero,o.kernel_origin,mul_zero]
      simp [spike]
    | succ i =>
      rw [kernel,Nat.cast_succ,show 1-o.B-((i:ℝ)+1)+o.B = -i by ring,
        Gamma_neg_nat_eq_zero,div_zero,mul_zero,add_zero,
        show 1-o.B-((i:ℝ)+1)+1 = 1-o.B-i by ring,ih]
      simp [spike]

theorem trial_zero (a : ℝ) (j : ℕ) (z : ℝ) :
    o.trial a 0 j z = sin (π*(1-a+z))/π * o.kernel j (1-a+z) := by
  rw [trial,Nat.cast_zero,add_zero]

theorem plus_trial (a l : ℝ) (j i : ℕ) :
    plus (o.trial a 0 j) l i = sin (π*(1-a+l))/π * o.kernel j (i+(1-a+l)) := by
  rw [plus,o.trial_zero,show 1-a+((i:ℝ)+l) = i+(1-a+l) by ring,
    show π*((i:ℝ)+(1-a+l)) = π*(1-a+l) + i*π by ring,sin_add_nat_mul_pi]
  have he : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  rw [← mul_assoc,← mul_div_assoc,← mul_assoc,he,one_mul]

theorem minus_trial (a l : ℝ) (j i : ℕ) :
    minus (o.trial a 0 j) l i = sin (π*(a+l))/π * o.kernel j (1-(a+l)-i) := by
  rw [minus,o.trial_zero,show 1-a+-((i:ℝ)+l) = 1-(a+l)-i by ring,
    show π*(1-(a+l)-i) = π-(π*(a+l) + i*π) by ring,sin_pi_sub,sin_add_nat_mul_pi]
  have he : (-1:ℝ)^i * (-1:ℝ)^i = 1 := by rw [← mul_pow,neg_mul_neg,one_mul,one_pow]
  rw [← mul_assoc,← mul_div_assoc,← mul_assoc,he,one_mul]

theorem plus_same (a : ℝ) (j : ℕ) : plus (o.trial a 0 j) a = fun _ => 0 := by
  funext i
  rw [o.plus_trial,sub_add_cancel,mul_one,sin_pi,zero_div,zero_mul]

theorem minus_cross {a l : ℝ} (ha : a+l = o.B) (j : ℕ) :
    minus (o.trial a 0 j) l = spike j := by
  funext i
  rw [o.minus_trial,ha,o.kernel_delta]

end Offsets

end Quench.Tower
end
