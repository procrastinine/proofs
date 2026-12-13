module

public import Squeezing.GraphSpinAngleIncrement

@[expose] public section

/-!
# The change of the radial matrix element relative to its value at maximal spin
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}


open GraphEnergy.Gaussian.Balance (site_next)
open scoped Real
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site

def slope (N : ℕ) := 2/((N:ℝ)+1)
def factor (N l : ℕ) := 1-slope N*l

theorem slope_pos (N : ℕ) : 0 < slope N := by
  unfold slope
  positivity

theorem slope_small (N : ℕ) : slope N*N ≤ 2 := by
  rw [slope,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (N:ℝ)+1)]
  linarith

theorem factor_range (N l : ℕ) (h : l ≤ N) : |factor N l| ≤ 1 ∧ factor N l ≤ 1 := by
  have hu := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (slope_pos N).le
  unfold factor
  have he := mul_nonneg (slope_pos N).le (Nat.cast_nonneg (α:=ℝ) l)
  constructor
  · exact abs_le.mpr ⟨by linarith [slope_small N],by linarith⟩
  linarith

theorem factor_high (hl : 4*l ≤ N) : 1/2 ≤ factor N l := by
  have hl' : 4*(l:ℝ) ≤ N := by exact_mod_cast hl
  unfold factor
  linarith only [slope_small N,mul_le_mul_of_nonneg_left hl' (slope_pos N).le]

theorem factor_squared (hl : 4*l ≤ N) :
    0 ≤ 1-factor N l^2 ∧ N*(1-factor N l^2) ≤ 4*(l:ℝ) := by
  obtain ⟨h₁,h₂⟩ := factor_range N l (by omega)
  have hs := slope_small N
  constructor
  · simpa only [sq_abs,one_pow] using
      sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h₁ 2)
  have he : 1-factor N l^2 ≤ 2*(slope N*l) := by
    unfold factor
    nlinarith [sq_nonneg (slope N*l)]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg N),
    mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) l)]

theorem top_step (hn : 16 ≤ N) (hj : central N j) :
    0 ≤ step (spin N 0) (chargeAt N j) ∧ step (spin N 0) (chargeAt N j) ≤ N := by
  obtain ⟨hs,hN,hq,_,_⟩ := central_range hn (show 4*0 ≤ N by omega) hj
  obtain ⟨h₀,h₁⟩ := abs_le.mp hq
  refine ⟨Real.sqrt_nonneg _,le_of_sq_le_sq ?_ (Nat.cast_nonneg _)⟩
  rw [step_sq (by linarith : -spin N 0-1 ≤ chargeAt N j) (by linarith)]
  simp only [spin,Nat.cast_zero,sub_zero] at hs ⊢
  nlinarith only [sq_nonneg (chargeAt N j+1/2),mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg N),hs]

theorem high_step (hn : 16 ≤ N) (hl : 4*l ≤ N) (hj : central N j) :
    (N:ℝ)/8 ≤ step (spin N l) (chargeAt N j) := by
  obtain ⟨hs,hN,hq,_,_⟩ := central_range hn hl hj
  obtain ⟨h₀,h₁⟩ := abs_le.mp hq
  apply le_of_sq_le_sq _ (show 0 ≤ step (spin N l) (chargeAt N j) from Real.sqrt_nonneg _)
  rw [step_sq (by linarith : -spin N l-1 ≤ chargeAt N j) (by linarith),sq]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)

theorem factor_scale (N l : ℕ) :
    spin N l+1/2 = factor N l*(spin N 0+1/2) := by
  rw [spin,spin,factor,slope,Nat.cast_zero]
  field_simp
  ring

theorem step_square (hn : 16 ≤ N) (hl : 4*l ≤ N) (hj : central N j) :
    step (spin N l) (chargeAt N j)^2 =
      (spin N l+1/2)^2-(chargeAt N j+1/2)^2 := by
  obtain ⟨hs,_,hq,_,_⟩ := central_range hn hl hj
  obtain ⟨h₀,h₁⟩ := abs_le.mp hq
  rw [step_sq (by linarith) (by linarith)]
  ring

theorem radial_step (hn : 16 ≤ N) (hl : 4*l ≤ N) (hj : central N j) :
    |step (spin N l) (chargeAt N j) - factor N l*step (spin N 0) (chargeAt N j)| ≤
      (32*(1+|chargeAt N j|)/N)*l := by
  let A := step (spin N l) (chargeAt N j)
  let B := factor N l * step (spin N 0) (chargeAt N j)
  have ha : (N:ℝ)/8 ≤ A := high_step hn hl hj
  have hn' : (16:ℝ) ≤ N := by exact_mod_cast hn
  have hb : 0 ≤ B := mul_nonneg (by linarith [factor_high hl]) (top_step hn hj).1
  have he : (A-B)*(A+B) = -((1-factor N l^2)*(chargeAt N j+1/2)^2) := by
    rw [mul_comm,←sq_sub_sq]
    dsimp only [A,B]
    rw [mul_pow,step_square hn hl hj,step_square hn (by omega) hj,factor_scale N l]
    ring
  have hq : (chargeAt N j+1/2)^2 ≤ N*(1+|chargeAt N j|) := by
    unfold central at hj
    have hd : |chargeAt N j+1/2| ≤ 1+|chargeAt N j| := by
      linarith [abs_add_le (chargeAt N j) (1/2),abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    rw [←sq_abs,sq]
    exact mul_le_mul (by linarith) hd (abs_nonneg _) (by positivity)
  obtain ⟨h₁,h₂⟩ := factor_squared hl
  have ht : |A-B| * ((N:ℝ)/8) ≤ 4*(1+|chargeAt N j|)*l := by
    calc
      _ ≤ |A-B| * |A+B| := mul_le_mul_of_nonneg_left
        ((by linarith : (N:ℝ)/8 ≤ A+B).trans (le_abs_self _)) (abs_nonneg _)
      _ = (1-factor N l^2)*(chargeAt N j+1/2)^2 := by
        rw [←abs_mul,he,abs_neg,abs_of_nonneg (mul_nonneg h₁ (sq_nonneg _))]
      _ ≤ _ := by
        linarith only [mul_le_mul_of_nonneg_left hq h₁,
          mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 1+|chargeAt N j| by positivity)]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : (0:ℝ) < N)]
  change |A-B| * N ≤ _
  linarith only [ht]

end Squeezing.GraphSpin.Angle
