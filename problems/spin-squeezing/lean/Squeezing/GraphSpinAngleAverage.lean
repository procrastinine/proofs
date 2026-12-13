module

public import Squeezing.GraphSpinAngleLocal
public import Squeezing.GraphSpinAngleResolution

@[expose] public section

/-!
# From a cost at one charge to a cost on the polarized product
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

open Finset

theorem local_square (W : Mat N) (hn : 0 < N) (hr : 0 ≤ r) (v : ℕ) :
    (localError W r v)^2 ≤ (Sparse.error W r)^2 * (8+2*chargeAt N v^2/N) := by
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < N := by positivity
  have hs := Real.sqrt_pos_of_pos hn₀
  have he := Sparse.error_nonneg W hr
  have h₁ : r/N ≤ Sparse.error W r :=
    (div_le_div_of_nonneg_left hr hs (Real.sqrt_le_self_iff.mpr (Or.inr hn'))).trans
      (le_add_of_nonneg_left (Sparse.gamma_nonneg W r))
  have h₂ : r/N ≤ Sparse.error W r / Real.sqrt N := by
    have h : r/Real.sqrt N ≤ Sparse.error W r := le_add_of_nonneg_left (Sparse.gamma_nonneg W r)
    have he' := div_le_div_of_nonneg_right h hs.le
    rwa [div_div,←sq,Real.sq_sqrt hn₀.le] at he'
  have h₃ : Sparse.gamma W r ≤ Sparse.error W r :=
    le_add_of_nonneg_right (by positivity)
  have hh : localError W r v ≤ Sparse.error W r * (2+|chargeAt N v| / Real.sqrt N) := by
    unfold localError
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_left h₂ (abs_nonneg (chargeAt N v))]
  refine (pow_le_pow_left₀ (localError_nonneg W hr v) hh 2).trans ?_
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hd : (|chargeAt N v| / Real.sqrt N)^2 = chargeAt N v^2/N := by
    rw [div_pow,sq_abs,Real.sq_sqrt hn₀.le]
  rw [mul_div_assoc,←hd]
  nlinarith only [sq_nonneg (2-|chargeAt N v|/Real.sqrt N)]

theorem charge_average (y : Space N) (hn : 0 < N) (hy : ‖y‖=1) (hz : ‖jz N y‖^2=N/4) :
    (∑ v ∈ range (N+1), (8+2*chargeAt N v^2/N)*‖C N v y‖^2) ≤ 9 := by
  have he (v : ℕ) : (8+2*chargeAt N v^2/N)*‖C N v y‖^2 =
      8 * ‖C N v y‖^2 + (2/(N:ℝ))*(chargeAt N v^2*‖C N v y‖^2) := by ring
  simp only [he,sum_add_distrib,←mul_sum,charge_parseval,charge_moment,hz,hy]
  have hN : (0:ℝ) < N := by positivity
  field_simp
  linarith

theorem ladder_average (ht : ladder T) (h : Admissible p K x z)
    (hn : 32 ≤ N) (hm : retained p N m) (hy : Below 0 y) (h₁ : ‖y‖=1)
    (hz : ‖jz N y‖^2=N/4) (t : ℝ) :
    ‖deviation F t T y‖ ≤ |t| * (3*localScale p*Sparse.error (z-x) r₀) := by
  have hr := GraphEnergy.cost_pos x x z
  have he := Sparse.error_nonneg (z-x) hr.le
  have hp := localScale_pos p
  have hc := deviation_neutral ht
    (cut_charge (generator_charge h.exchange.rotation p.J x z) m) t
  apply le_of_sq_le_sq _ (by positivity)
  rw [←neutral_sum hc]
  calc
    _ ≤ ∑ v ∈ range (N+1), (|t| * localScale p*Sparse.error (z-x) r₀)^2*
        ((8+2*chargeAt N v^2/N)*‖C N v y‖^2) := by
      apply sum_le_sum
      intro v _
      have hc' : C N v (C N v y) = C N v y := DFunLike.congr_fun (C_idem N v) y
      have hv : Below 0 (C N v y) := by
        intro l hl
        rw [←mul_apply_eq_comp,(P_C N l v).eq,mul_apply_eq_comp,hy _ hl,map_zero]
      have hx := ladder_local ht h hn hm hv hc' t
      refine (pow_le_pow_left₀ (norm_nonneg _) hx 2).trans ?_
      have hu := mul_le_mul_of_nonneg_right (local_square (z-x) h.size hr.le v)
        (sq_nonneg (|t| * localScale p * ‖C N v y‖))
      linarith only [hu]
    _ ≤ (|t| * localScale p*Sparse.error (z-x) r₀)^2*9 := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (charge_average y h.size h₁ hz) (sq_nonneg _)
    _ = _ := by ring

theorem deviation_x (H : Op N) (t : ℝ) (y : Space N) :
    deviation H t (raising N) y + deviation H t (star (raising N)) y =
      (2:ℂ) • deviation H t (jx N) y := by
  have h : jx N-I • jy N=jx N+(-I) • jy N := by module
  rw [adjoint_raising,h,raising,deviation_sum,deviation_sum,
    add_apply,add_apply,smul_apply,smul_apply]
  module

theorem deviation_y (H : Op N) (t : ℝ) (y : Space N) :
    deviation H t (raising N) y - deviation H t (star (raising N)) y =
      ((2:ℂ)*I) • deviation H t (jy N) y := by
  have h : jx N-I • jy N=jx N+(-I) • jy N := by module
  rw [adjoint_raising,h,raising,deviation_sum,deviation_sum,
    add_apply,add_apply,smul_apply,smul_apply]
  module

theorem deviation_pair (h : Admissible p K x z)
    (hn : 32 ≤ N) (hm : retained p N m) (hy : Below 0 y) (h₁ : ‖y‖=1)
    (hz : ‖jz N y‖^2=N/4) (t : ℝ) :
    ‖deviation F t (jx N) y‖ ≤ |t| * (3*localScale p*Sparse.error (z-x) r₀) ∧
    ‖deviation F t (jy N) y‖ ≤ |t| * (3*localScale p*Sparse.error (z-x) r₀) := by
  have ha := ladder_average (show ladder (raising N) from Or.inl rfl) h hn hm hy h₁ hz t
  have hb := ladder_average (show ladder (star (raising N)) from Or.inr rfl) h hn hm hy h₁ hz t
  have hx := (norm_add_le _ _).trans (add_le_add ha hb)
  have hY := (norm_sub_le _ _).trans (add_le_add ha hb)
  rw [deviation_x,norm_smul,Complex.norm_ofNat] at hx
  rw [deviation_y,norm_smul,norm_mul,Complex.norm_ofNat,Complex.norm_I] at hY
  constructor <;> linarith only [hx,hY]

end Squeezing.GraphSpin.Angle
