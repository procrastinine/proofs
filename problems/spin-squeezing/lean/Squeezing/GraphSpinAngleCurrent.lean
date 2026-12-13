module

public import Squeezing.GraphSpinAngleVelocity
public import Squeezing.GraphDynamicsBandAction

@[expose] public section

/-!
# The commutator with one angular step on the retained spin levels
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

open GraphDynamics
open RotationSpectrum.Magnet (star_norm)
variable {p : Parameters} {K : Op N} {x z : Mat N} {r c : ℝ}

local notation "g" => generator K p.J x z
local notation "r₀" => GraphEnergy.cost x x z

variable {m u v : ℕ}

def adjacent (j u v : ℕ) := (u=j+1 ∧ v=j) ∨ (u=j ∧ v=j+1)

theorem current_band (h : Band 2 T) (u v : ℕ) :
    Band 2 (T*shift s u v - shift s u v*T) := by
  intro k l hk
  rw [mul_sub,sub_mul,←mul_assoc,←mul_assoc,(P_shift s u v k).eq,
    mul_assoc (P N k*T),←(P_shift s u v l).eq,←mul_assoc,h hk,zero_mul,
    mul_assoc (shift s u v),mul_assoc (shift s u v),
    h hk,mul_zero,sub_zero]

theorem cut_charge (hc : Commute T (jz N)) (m : ℕ) : Commute (jz N) (restrict T m) := by
  have he := (cut_commute m (spin_invariant N).2.2).symm
  exact (he.mul_right hc.symm).mul_right he

theorem shift_block (h : Admissible p K x z) (hn : 16 ≤ N) (hm : 4*m ≤ N)
    (hj : central N j) (hu : adjacent j u v) (k l : ℕ) (hkl : k ≤ l+2) (hlk : l ≤ k+2) :
    ‖P N k*(restrict g m*shift s u v - shift s u v*restrict g m)*P N l‖ ≤
      frequency p (z-x) r₀ j * ((l:ℝ)+r₀)^2 := by
  apply (read_current s (cut_charge (generator_charge h.exchange.rotation p.J x z) m) u v k l).trans
  have he := increment_cut s h hn hm hkl hlk hj
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact he
  rwa [norm_sub_rev]

theorem square_weight (N : ℕ) (r : ℝ) (v : Space N) :
    weight N (fun l => ((l:ℝ)+r)^2) v = shifted N r (shifted N r v) := by
  apply GraphDynamics.P_ext
  intro l
  rw [shifted,P_weight,P_weight,P_weight,Complex.ofReal_pow,smul_smul,sq]

theorem shift_current (h : Admissible p K x z) (hn : 16 ≤ N) (hm : 4*m ≤ N)
    (hj : central N j) (hu : adjacent j u v) (y : Space N) :
    ‖(restrict g m*shift s u v - shift s u v*restrict g m) y‖ ≤
      5*frequency p (z-x) r₀ j * ‖shifted N r₀ (shifted N r₀ y)‖ := by
  rw [←square_weight]
  exact band_action (current_band s (h.controlled.compress m).band u v)
    (frequency_nonneg _ _ (cost_pos _ _ _).le _) (shift_block s h hn hm hj hu) y

end Squeezing.GraphSpin.Angle
