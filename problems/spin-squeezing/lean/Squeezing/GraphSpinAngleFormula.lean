module

public import Squeezing.GraphSpinAngleBlock

@[expose] public section

/-!
# Charge dependence on every pair of nonzero high-spin sectors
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

def table (T : Op N) (k l i : ℕ) := record s T (N-l-i) k l

theorem length (N l : ℕ) (hi : (i:ℝ) ≤ 2*spin N l) : 2*l+i ≤ N := by
  have h : 2*(l:ℝ)+i ≤ N := by unfold spin at hi; linarith
  exact_mod_cast h

theorem coord (N l : ℕ) (hi : (i:ℝ) ≤ 2*spin N l) :
    chargeAt N (N-l-i) = spin N l-i := by
  have hx := length N l hi
  rw [GraphEnergy.Gaussian.Balance.site,Nat.cast_sub (by omega : i ≤ N-l),
    Nat.cast_sub (by omega : l ≤ N),spin]
  ring

theorem increment (hk : k+d=l) : spin N k = spin N l+d := by
  rw [←hk,spin,spin,Nat.cast_add]
  ring

theorem RankTwo.recurs (h : RankTwo T) (hn : 0 < N) (hk : k+d=l) :
    Recurs d (spin N l) (table s T k l) := by
  intro i hi
  have ha := length N l hi.le
  have hp : 2*l+i < N := by
    have h' : 2*(l:ℝ)+i < N := by unfold spin at hi; linarith
    exact_mod_cast h'
  have he := h.equal s hn (l:=l) (l':=k) (by omega) (by omega) (N-l-i-1)
  dsimp only at he
  rw [show N-l-i-1+1=N-l-i by omega,coord N l hi.le,increment hk] at he
  have hs (a : ℝ) (A : Op N) : (a:ℂ) • A = a • A := by
    apply ContinuousLinearMap.ext
    intro v
    rw [smul_apply,smul_apply,Complex.coe_smul]
  simp only [hs] at he
  rw [center,add_comm (_*(_+1)) (_*(_+1)),pair,pair,table,table,table]
  rw [he,show N-l-(i+1)=N-l-i-1 by omega]
  by_cases hi₀ : i=0
  · subst i
    simp [step]
    apply ContinuousLinearMap.ext
    intro v
    simp only [smul_apply,zero_smul]
  rw [show N-l-i-1+2=N-l-(i-1) by omega]

theorem RankTwo.evaluate (h : RankTwo T) (hn : 0 < N) (hk : k+d=l)
    (hd : d ≤ 2) (hl : 1 ≤ spin N l) :
    ∃ Z : Op N, ∀ j, l ≤ j → j ≤ N-l →
      record s T j k l = shape d (spin N l) (chargeAt N j) • Z := by
  obtain ⟨Z,hz⟩ := (h.recurs s hn hk).matrix hd hl
  refine ⟨Z,fun j ha hb => ?_⟩
  have hi : ((N-l-j:ℕ):ℝ) ≤ 2*spin N l := by
    rw [Nat.cast_sub hb,Nat.cast_sub (by omega : l ≤ N),spin]
    linarith only [Nat.cast_le (α:=ℝ) |>.mpr ha]
  have he := hz (N-l-j) hi
  rw [table,←coord N l hi,show N-l-(N-l-j)=j by omega] at he
  exact he

end Squeezing.GraphSpin.Angle
