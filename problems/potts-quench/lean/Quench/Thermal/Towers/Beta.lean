module

public import Quench.Thermal.Towers.Gamma

/-!
# The beta sum for the chiral Fourier coefficients

A telescoping difference determines the recurrence of the sum, and a
second one fixes its value at one. Its monotonicity on the positive
axis removes the periodic ambiguity in the recurrence. This also
evaluates the sums at negative arguments needed for the signed matrix.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

def NonPole (a : ℝ) : Prop := ∀ i : ℕ, (i:ℝ)+a ≠ 0

variable {a b d : ℝ}

theorem nonPole_pos (ha : 0 < a) : NonPole a := fun _ => by positivity

theorem NonPole.ne (ha : NonPole a) : a ≠ 0 := by simpa using ha 0

theorem NonPole.succ (ha : NonPole a) : NonPole (a+1) := by
  intro i
  rw [← add_assoc, add_right_comm,← Nat.cast_succ]
  exact ha _

theorem NonPole.gamma (ha : NonPole a) : Gamma a ≠ 0 :=
  Gamma_ne_zero fun i h => ha i (by rw [h,add_neg_cancel])

def betaTerm (d a : ℝ) (i : ℕ) := R d 1 i / (i+a)
def betaSeries (d a : ℝ) := ∑' i, betaTerm d a i

variable (hd : d ∈ Ioo 0 1)
include hd

theorem betaTerm_sum (a : ℝ) : Summable (betaTerm d a) := by
  have hs : Summable (betaTerm d 1) :=
    ((R_power hd.1 zero_lt_one).div (power_add zero_lt_one)).sum (by linarith [hd.2])
  refine (hs.mul_left (2:ℝ)).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
    (1-2*a))] with i hi
  have hu : 0 < (i:ℝ) + a := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hv := R_pos hd.1 zero_lt_one i
  rw [betaTerm,betaTerm,Real.norm_of_nonneg (div_pos hv hu).le, ← mul_div_assoc]
  rw [div_le_div_iff₀ hu (by positivity)]
  nlinarith

theorem betaSeries_hasSum (a : ℝ) : HasSum (betaTerm d a) (betaSeries d a) :=
  (betaTerm_sum hd a).hasSum

theorem betaSeries_one : (1-d) * betaSeries d 1 = Gamma d := by
  have ht := ((betaSeries_hasSum hd 1).mul_left (1-d)).tendsto_sum_nat
  have hh := ((R_power hd.1 zero_lt_one).decay (by linarith [hd.2])).const_sub (R d 1 0)
  rw [sub_zero,show R d 1 0 = Gamma d by simp [R,G]] at hh
  refine tendsto_nhds_unique ht (hh.congr fun n => ?_)
  rw [← show R d 1 0 = Gamma d by simp [R,G],← Finset.sum_range_sub']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [R_succ hd.1 zero_lt_one,betaTerm]
  field_simp
  ring

theorem betaSeries_shift (ha : NonPole a) :
    a * betaSeries d a = (a+1-d) * betaSeries d (a+1) := by
  let u (i : ℕ) := (i:ℝ) / (i+a) * R d 1 i
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (tendsto_natCast_div_add_atTop a).mul
      ((R_power hd.1 zero_lt_one).decay (by linarith [hd.2]))
  have ht := (((betaSeries_hasSum hd (a+1)).mul_left (a+1-d)).sub
    ((betaSeries_hasSum hd a).mul_left a)).tendsto_sum_nat
  apply Eq.symm
  apply sub_eq_zero.mp
  have hh := hu.neg
  rw [neg_zero] at hh
  refine tendsto_nhds_unique ht (hh.congr fun n => ?_)
  have hstep (i : ℕ) : (a+1-d)*betaTerm d (a+1) i - a*betaTerm d a i = u i - u (i+1) := by
    have hn := ha i
    have hp := ha.succ i
    unfold betaTerm u
    rw [R_succ hd.1 zero_lt_one, Nat.cast_succ, add_assoc (i:ℝ) 1 a,add_comm 1 a]
    field_simp
    ring
  simp_rw [hstep]
  rw [Finset.sum_range_sub',show u 0 = 0 by simp [u],zero_sub]

omit hd in
private def scale (d a : ℝ) := betaSeries d a * Gamma (a+1-d) / Gamma a

private theorem scale_shift (ha : 0 < a) : scale d (a+1) = scale d a := by
  have hp : 0 < a+1-d := by linarith [hd.2]
  unfold scale
  rw [show a+1+1-d = a+1-d+1 by ring,Gamma_add_one hp.ne',Gamma_add_one ha.ne']
  have hm := Gamma_pos_of_pos ha
  have hu := betaSeries_shift hd (nonPole_pos ha)
  rw [← mul_assoc,mul_comm (betaSeries d (a+1)),← hu]
  field_simp

private theorem scale_nat (ha : 0 < a) (n : ℕ) : scale d (n+a) = scale d a := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ,add_right_comm,scale_shift hd (by positivity),ih]

private theorem scale_limit (ha : 0 < a) :
    Tendsto (fun n : ℕ => betaSeries d (n+a) / J n ^ (d-1)) atTop (𝓝 (scale d a)) := by
  have hp : 0 < a+1-d := by linarith [hd.2]
  have hu := ((R_power ha hp).2).const_mul (scale d a)
  rw [show a-(a+1-d) = d-1 by ring,mul_one] at hu
  refine hu.congr fun n => ?_
  rw [← scale_nat hd ha n,scale,R,G,G,show (n:ℝ)+(a+1-d)=n+a+1-d by ring]
  have h1 := Gamma_pos_of_pos (by positivity : 0 < (n:ℝ)+a)
  have h2 := Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 < (n:ℝ)+a+1-d)
  field_simp

private theorem scale_anti (ha : 0 < a) (hab : a ≤ b) : scale d b ≤ scale d a := by
  refine le_of_tendsto_of_tendsto (scale_limit hd (ha.trans_le hab)) (scale_limit hd ha)
    (.of_forall fun n => div_le_div_of_nonneg_right ?_ (rpow_pos_of_pos (J_pos _) _).le)
  apply (betaTerm_sum hd _).tsum_le_tsum _ (betaTerm_sum hd _)
  intro i
  exact div_le_div_of_nonneg_left (R_pos hd.1 zero_lt_one i).le (by positivity) (by gcongr)

private theorem scale_le (ha : 0 < a) (hb : 0 < b) : scale d b ≤ scale d a := by
  obtain ⟨n,hn⟩ := exists_nat_gt a
  rw [← scale_nat hd hb n]
  exact scale_anti hd ha (by linarith)

private theorem betaSeries_pos_eq (ha : 0 < a) :
    betaSeries d a = Gamma d * Gamma (1-d) * Gamma a / Gamma (a+1-d) := by
  have hv : 0 < 1-d := by linarith [hd.2]
  have hp : 0 < a+1-d := by linarith
  have hs : scale d a = scale d 1 :=
    le_antisymm (scale_le hd zero_lt_one ha) (scale_le hd ha zero_lt_one)
  unfold scale at hs
  rw [Gamma_one,div_one, show 1+1-d = 1-d+1 by ring,Gamma_add_one hv.ne',
    ← mul_assoc,mul_comm (betaSeries d 1),betaSeries_one hd] at hs
  have he := Gamma_pos_of_pos ha
  have hh := Gamma_pos_of_pos hp
  rw [eq_div_iff hh.ne',← hs]
  field_simp

private theorem betaSeries_down (ha : NonPole a) (n : ℕ) (hn : 0 < (n:ℝ)+a) :
    betaSeries d a = Gamma d * Gamma (1-d) * Gamma a / Gamma (a+1-d) := by
  induction n generalizing a with
  | zero => exact betaSeries_pos_eq hd (by simpa using hn)
  | succ n ih =>
    have hm : 0 < (n:ℝ)+(a+1) := by rw [Nat.cast_succ] at hn; linarith
    apply mul_left_cancel₀ ha.ne
    rw [betaSeries_shift hd ha,ih ha.succ hm,Gamma_add_one ha.ne,
      show a+1+1-d = a+1-d+1 by ring]
    by_cases he : a+1-d = 0
    · simp [he]
    rw [Gamma_add_one he]
    field_simp

theorem betaSeries_eq (ha : NonPole a) :
    betaSeries d a = Gamma d * Gamma (1-d) * Gamma a / Gamma (a+1-d) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-a)
  exact betaSeries_down hd ha n (by linarith)

theorem beta_hasSum (ha : NonPole a) :
    HasSum (betaTerm d a) (π / sin (π*d) * Gamma a / Gamma (a+1-d)) := by
  rw [← Gamma_mul_Gamma_one_sub,← betaSeries_eq hd ha]
  exact betaSeries_hasSum hd _

end Quench.Tower
end
