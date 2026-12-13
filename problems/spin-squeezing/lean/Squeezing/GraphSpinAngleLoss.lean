module

public import Squeezing.GraphSpinAngleCurrent
public import Squeezing.GraphDynamicsMomentFlow
public import Squeezing.GraphDynamicsComparison

@[expose] public section

/-!
# Growth of the spin deficit from the maximal spin space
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

open Velocity
variable {m u v : ℕ} {y : Space N}
local notation "F" => restrict g m

theorem loss_zero (hy : Below 0 y) : loss N y = 0 := by
  apply GraphDynamics.P_ext
  intro k
  rw [loss,P_weight,map_zero]
  cases k with
  | zero => simp
  | succ k => rw [hy _ (by omega),smul_zero]

theorem pair_loss (T : Op N) (x y : Space N) (b : ℕ × ℕ) (hb : b ∈ pairs N) :
    |entry T x (loss N y) b.1 b.2 - entry T (loss N x) y b.1 b.2| ≤
      2*|entry T x y b.1 b.2| := by
  obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp hb
  simp only [GraphDynamics.entry,loss,P_weight,map_smul,re_smul_left,re_smul]
  rw [←sub_mul,abs_mul]
  refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_,?_⟩) (abs_nonneg _)
  · linarith only [show (b.1:ℝ) ≤ b.2+2 by exact_mod_cast h₁]
  linarith only [show (b.2:ℝ) ≤ b.1+2 by exact_mod_cast h₂]

theorem loss_commutator (h : Controlled T r c) (y : Space N) :
    ‖(T*loss N-loss N*T) y‖ ≤ 20*c*‖shifted N r y‖ := by
  let u := (T*loss N-loss N*T) y
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (pair_loss T u y))
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,h.entries,h.entries] at hh
  have hs : (loss N).toLinearMap.IsSymmetric := weight_symm _ _
  rw [hs.apply_clm,←Complex.sub_re,←inner_sub_right] at hh
  change |(⟪u,u⟫_ℂ).re| ≤ _ at hh
  rw [Ward.norm_square,abs_of_nonneg (sq_nonneg _)] at hh
  have hd := hh.trans (mul_le_mul_of_nonneg_left (h.absolute u y) (by norm_num))
  have hc := h.scale
  change ‖u‖ ≤ _
  by_cases hu : u=0
  · rw [hu,norm_zero]; positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hu)
  linarith only [hd]

def radialScale (p : Parameters) :=
  (1 + 20*p.formScale) * prefactor p.formScale p.slope p.slack

theorem prefactor_pos (p : Parameters) : 0 < prefactor p.formScale p.slope p.slack := by
  have := p.form_pos
  have := p.slope_pos
  have := p.slack_pos
  unfold prefactor
  positivity

theorem radialScale_pos (p : Parameters) : 0 < radialScale p := by
  have := prefactor_pos p
  have := p.form_pos
  unfold radialScale
  positivity

def retained (p : Parameters) (N m : ℕ) := m ≤ ⌊p.radius*N⌋₊ ∧ 4*m ≤ N

theorem held (h : Admissible p K x z) (hm : retained p N m) :
    Coercive g m r₀ p.slope p.slack :=
  fun _ hy => h.coercive _ (hy.mono hm.1)

theorem early_loss (h : Admissible p K x z) (hm : retained p N m) (hy : Below 0 y) (t : ℝ) :
    ‖loss N (propagator F t y)‖ ≤
      |t| * (20*p.formScale*(prefactor p.formScale p.slope p.slack*r₀*‖y‖)) := by
  have hs := h.controlled.compress m
  have hv (b : ℝ) := (loss_commutator hs (propagator F b y)).trans
    (mul_le_mul_of_nonneg_left
      (h.controlled.truncated (held h hm) p.slope_pos p.slack_pos.le hy b)
      (mul_nonneg (by norm_num) p.form_pos.le))
  simpa only [loss_zero hy,map_zero,sub_zero] using duhamel hs.symm F (loss N) t hv

theorem loss_bound (h : Admissible p K x z) (hm : retained p N m) (hy : Below 0 y) (t : ℝ) :
    ‖loss N (propagator F t y)‖ ≤ min 1 |t| * radialScale p * r₀ * ‖y‖ := by
  have hf := p.form_pos
  have hp := prefactor_pos p
  have hr := cost_pos x x z
  rw [radialScale]
  rcases le_total 1 |t| with h₁|h₁
  · rw [min_eq_left h₁]
    refine ((loss_le hr.le _).trans
      (h.controlled.truncated (held h hm) p.slope_pos p.slack_pos.le hy t)).trans ?_
    linarith only [show 0 ≤ p.formScale*prefactor p.formScale p.slope p.slack*r₀*‖y‖ by positivity]
  rw [min_eq_right h₁]
  refine (early_loss h hm hy t).trans ?_
  linarith only [show 0 ≤ |t| * prefactor p.formScale p.slope p.slack*r₀*‖y‖ by positivity]

end Squeezing.GraphSpin.Angle
