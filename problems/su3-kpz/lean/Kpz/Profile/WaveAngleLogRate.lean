module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Logarithmic factors in the angular estimate

The distance to the boundary and the integral row width enter the
estimate through two logarithms. This file makes their dependence
explicit for arbitrary widths at least one.
-/

@[expose] public section
noncomputable section
open Real

namespace Kpz.Profile.Cut.Angle

variable {s T A B D U : ℝ}

lemma log_half_two : (1:ℝ)/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  linarith

lemma log_scale (hs : 1 ≤ s) : (1:ℝ)/2 ≤ log (2*s) ∧ 1 + log s ≤ 3 * log (2*s) := by
  have hs' : 0 < s := by linarith
  rw [log_mul (by norm_num) hs'.ne']
  constructor <;> linarith [log_nonneg hs,log_half_two]

lemma log_distance (hs : 1 ≤ s) (hT : 0 ≤ T) (hT' : T < 1) :
    let L := log (2*s/(1-T))
    0 ≤ -log (1-T) ∧ -log (1-T) ≤ L ∧ log (2*s) ≤ L ∧
    log (s^2/(1-T)) + 2 ≤ 6*L := by
  have hd : 0 < 1-T := by linarith
  have hn : log (1-T) ≤ 0 := log_nonpos hd.le (by linarith)
  have hs' : 0 < s := by linarith
  dsimp only
  rw [log_div (by positivity) hd.ne',log_div (by positivity) hd.ne',log_pow,
    log_mul (by norm_num) hs'.ne']
  push_cast
  refine ⟨by linarith,?_,by linarith,?_⟩ <;> linarith [log_nonneg hs,log_half_two]

lemma lift_rate (hs : 1 ≤ s) (hT : 0 ≤ T) (hT' : T < 1) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    8 * ((log (s^2/(1-T)) + 2)*(A*D^2*U^2*(1+log s)) +
        16*(2*B*D^2*s^2)*U^2/s^2) * (-log (1-T)) ≤
      (8*(18*A + 128*B)) * D^2 * U^2 * log (2*s) * (log (2*s/(1-T)))^2 := by
  let L := log (2*s/(1-T))
  obtain ⟨hl,hs'⟩ := log_scale hs
  obtain ⟨hd,hd',hL,hL'⟩ := log_distance hs hT hT'
  have hl₀ : 0 < log (2*s) := by linarith
  have hL₀ : 0 < L := hl₀.trans_le hL
  have hg : 0 ≤ log s := log_nonneg hs
  have he : 16*(2*B*D^2*s^2)*U^2/s^2 = 32*B*D^2*U^2 := by
    have hp : 0 < s := by linarith
    field_simp
    ring
  rw [he]
  have hB' : 32*B*D^2*U^2 ≤ 128*B*D^2*U^2 * log (2*s) * L := by
    have h : 1 ≤ 4 * log (2*s) * L := by
      change log (2*s) ≤ L at hL
      nlinarith
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ 32*B*D^2*U^2) h).trans_eq (by ring)
  calc
    _ ≤ 8 * ((6*L) * (A*D^2*U^2 * (3*log (2*s))) +
        128*B*D^2*U^2 * log (2*s) * L) * L := by
      gcongr
    _ = _ := by unfold L; ring

lemma weighted_constants {c : ℝ} (hs : 1 ≤ s) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let K := (2+A*(1+log s)^4)/c
    let C := 8*(18*((2+A)/c)+128*B)*3^4
    3*K ≤ C*log (2*s)^4 ∧ 8*(18*K + 128*B) ≤ C*log (2*s)^4 := by
  intro K C
  have hl := log_nonneg hs
  have hp : 1 ≤ 1+log s := by linarith
  have hr := (log_scale hs).2
  have hr' : 1 ≤ (3*log (2*s))^4 := one_le_pow₀ (hp.trans hr)
  have he : K ≤ (2+A)/c * (3*log (2*s))^4 := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hc.le
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by norm_num) hr')
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hr 4) hA)
  have hf : 8*(18*K+128*B) ≤ C*log (2*s)^4 := by
    calc
      _ ≤ 8*(18*((2+A)/c * (3*log (2*s))^4) + 128*B*(3*log (2*s))^4) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
          (le_mul_of_one_le_right (by positivity) hr')) (by norm_num)
      _ = _ := by unfold C; ring
  have hK : 0 ≤ K := by unfold K; positivity
  exact ⟨by linarith,hf⟩

end Kpz.Profile.Cut.Angle
