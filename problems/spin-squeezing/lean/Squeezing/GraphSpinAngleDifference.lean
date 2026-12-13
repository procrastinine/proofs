module

public import Squeezing.GraphSpinAngleFormula
public import Squeezing.GraphSpinAngleBound

@[expose] public section

/-!
# A first-difference bound for physical rank-two blocks
-/

noncomputable section
namespace Squeezing.GraphSpin.Angle
variable {S q a b : ℝ} {d i j k l N : ℕ}

open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture
  GraphEnergy GraphEnergy.Sharp SpinTraces OAT Mixed
open Complex (I)
open scoped InnerProductSpace
variable {H T L R : Op N} {A B : Single} {W : Mat N}

open ProductEnergy (raising)
open GibbsSymmetry
open GraphEnergy.Gaussian.Balance (site_next site_injective)
open GraphEnergy.Gaussian.Balance.Packet (C C_star C_idem C_charge P_star P_C D edge Ladders)
local notation "chargeAt" => GraphEnergy.Gaussian.Balance.site
variable (s : Ladders N)

theorem record_diff (hT : RankTwo T) (hn : 0 < N) (hk : k+d=l)
    (hd : d ≤ 2) (hs : 4 ≤ spin N l) :
    ∃ A : ℝ, 0 ≤ A ∧
      (∀ i, l ≤ i → i ≤ N-l →
        ‖record s T i k l‖ = |shape d (spin N l) (chargeAt N i)| * A) ∧
      ∀ j, l ≤ j → j+1 ≤ N-l →
        ‖record s T (j+1) k l - record s T j k l‖ =
        |shape d (spin N l) (chargeAt N j + 1)-shape d (spin N l) (chargeAt N j)| * A := by
  obtain ⟨Z,hz⟩ := hT.evaluate s hn hk hd (by linarith)
  have he (x : ℝ) : x • Z = (x:ℂ) • Z := by
    apply ContinuousLinearMap.ext
    intro v
    rw [smul_apply,smul_apply,Complex.coe_smul]
  refine ⟨‖Z‖,norm_nonneg _,?_,?_⟩
  · intro i ha hb
    rw [hz i ha hb,he,norm_smul,Complex.norm_real,Real.norm_eq_abs]
  intro j ha hb
  have hh (a b : ℝ) : (a:ℂ) • Z - (b:ℂ) • Z = ((a-b:ℝ):ℂ) • Z := by
    rw [Complex.ofReal_sub]
    module
  rw [hz _ (by omega) hb,hz j ha (by omega),site_next,he,he,
    hh,norm_smul,Complex.norm_real,Real.norm_eq_abs]

theorem middle (N : ℕ) : |chargeAt N (N/2)| ≤ 1 := by
  obtain ⟨h,h'⟩ := GraphEnergy.Gaussian.Balance.site_offset N
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem even_diff (hT : RankTwo T) (hn : 0 < N) (hk : k+d=l)
    (hd : d=0 ∨ d=2) (hs : 4 ≤ spin N l)
    (h₀ : l ≤ j) (h₁ : j+1 ≤ N-l) (hq : |chargeAt N j| ≤ spin N l/4) :
    spin N l^2 * ‖record s T (j+1) k l - record s T j k l‖ ≤
      48*(1+|chargeAt N j|)*‖record s T (N/2) k l‖ := by
  obtain ⟨A,ha,hh,he⟩ := record_diff s hT hn hk (by omega) hs
  rw [he j h₀ h₁,hh _ (by omega) (by omega)]
  have hr := even_center hd hs (middle N)
  have hm :
      |shape d (spin N l) (chargeAt N j+1)-shape d (spin N l) (chargeAt N j)| ≤
        12*(1+|chargeAt N j|) := by
    rcases hd with rfl|rfl
    · exact flat _ _
    exact two_steps hs hq
  linarith only [mul_le_mul_of_nonneg_right hr
    (show 0 ≤ (1+|chargeAt N j|)*A by positivity),
    mul_le_mul_of_nonneg_right hm (show 0 ≤ (spin N l)^2 * A by positivity)]

theorem top_coord (hl : l ≤ N) : chargeAt N (N-l) = spin N l := by
  rw [GraphEnergy.Gaussian.Balance.site,Nat.cast_sub hl,spin]
  ring

theorem odd_diff (hT : RankTwo T) (hn : 0 < N) (hk : k+1=l)
    (hs : 4 ≤ spin N l) (h₀ : l ≤ j) (h₁ : j+1 ≤ N-l)
    (hq : |chargeAt N j| ≤ spin N l/4) :
    spin N l * ‖record s T (j+1) k l - record s T j k l‖ ≤
      4*step (spin N l+1) (spin N l)*‖record s T (N-l) k l‖ := by
  obtain ⟨A,ha,hh,he⟩ := record_diff s hT hn hk (by norm_num) hs
  rw [he j h₀ h₁,hh _ (by omega) le_rfl,top_coord (by omega),
    abs_of_pos (shape_top (by decide : 1 ≤ 2) (by linarith))]
  linarith only [mul_le_mul_of_nonneg_right (top_intensity hs) ha,
    mul_le_mul_of_nonneg_right (one_step hs hq)
      (mul_nonneg (show 0 ≤ spin N l by linarith) ha)]

end Squeezing.GraphSpin.Angle
