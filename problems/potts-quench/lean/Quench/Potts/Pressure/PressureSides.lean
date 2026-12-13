module

public import Quench.Potts.Pressure.PressureInterior

/-!
# Lower bounds on three sides of the rectangle
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pressure

open Real Matrix Inversion

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l ε : ℝ}
  {P : Bulk l} (Ω : Vacuum (finRotate n) C) {z w : ℂ}

variable {δ T : ℝ}

theorem profile_left (P : Bulk l) (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) (hne : 1 ≤ (n:ℝ)*ε)
    (hg : good C n δ T) (hz : z ∈ region δ T) (hx : z.re = 0) :
    1 ≤ ‖profile Ω P ε z‖ := by
  have hs : z ∈ Inversion.strip := by simp [Inversion.strip,hx]
  have hp := norm_pos_iff.mpr (amplitude_ne hl hl' hs)
  have hh := abs_le.mp ((imaginary_bound Ω.line hn hq hl hl' hx).trans (hg _ hz))
  have hc : 1/2 ≤ ‖Ω.line.value (transfer C (finRotate n) (weight l z))‖ := by
    nlinarith [hh.1,norm_nonneg (Ω.line.value (transfer C (finRotate n) (weight l z)))]
  have he : 2 ≤ exp ((n:ℝ)*ε*(barrier z).re) := by
    refine le_trans ?_ (add_one_le_exp _)
    have hb : 1 ≤ (barrier z).re := by rw [barrier_re,hx];nlinarith [sq_nonneg z.im]
    linarith [one_le_mul_of_one_le_of_one_le hne hb]
  have heq : exp (n*multiplier P ε z) = exp (n*ε*(barrier z).re) /
      ‖amplitude l (1-z)‖^(2*n) := by
    rw [multiplier,P.edge _ hx,mul_sub,← mul_assoc,exp_sub,← mul_assoc,mul_comm (n:ℝ) 2,
      ← Nat.cast_ofNat (R := ℝ) (n := 2),← Nat.cast_mul,exp_nat_mul,exp_log hp]
  rw [profile_norm,heq,Ω.line.entire_eq hl hl' hs,norm_mul,norm_pow,Fintype.card_fin,
    ← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc,one_mul]
  exact le_mul_of_one_le_right (by positivity)
    (by nlinarith [mul_le_mul hc he (by norm_num) (norm_nonneg _)])

theorem height (P : Bulk l) (hε : 0 < ε) : ∃ T : ℝ, 0 < T ∧
    ∀ z ∈ band, |z.im| = T → 320 ≤ multiplier P ε z := by
  obtain ⟨B,hb,hB⟩ := P.growth
  let T := max 1 (2*(320+2*B)/ε)
  have ht : 1 ≤ T := le_max_left _ _
  have hm : 2*(320+2*B) ≤ T*ε := (div_le_iff₀ hε).mp (le_max_right _ _)
  refine ⟨T,by linarith,?_⟩
  intro z hz hy
  have h := hB _ hz
  rw [hy] at h
  have hh : z.im^2 = T^2 := by rw [← hy,sq_abs]
  have hu : T^2/2 ≤ (barrier z).re := by
    rw [barrier_re,hh]
    nlinarith [show 0 ≤ z.re from hz.1, show z.re ≤ 1 from hz.2]
  rw [multiplier]
  linarith [mul_le_mul_of_nonneg_left hu hε.le,mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ T),
    le_mul_of_one_le_right hb ht]

theorem profile_horizontal (hn : 0 < n) (hq : q C = (2*cos l)^2)
    (hl : 0 ≤ l) (hl' : l < π/2) (hd : 0 < δ) (hg : good C n δ T)
    (hz : z ∈ region δ T) (hm : 320 ≤ multiplier P ε z) : 1 ≤ ‖profile Ω P ε z‖ := by
  rw [profile_norm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (entire_floor Ω.line hn hq hl hl'
    (region_interior hd hz).le (hg _ hz)) (exp_pos _).le)
  rw [← exp_add,one_le_exp_iff]
  linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg n)]

end Quench.Potts.Pressure
end
