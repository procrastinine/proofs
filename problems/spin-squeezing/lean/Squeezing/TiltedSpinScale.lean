module

public import Squeezing.TiltedSpinEquilibrium

@[expose] public section

/-!
# Spin fluctuations in square-root units

With the same scaling on each letter, every product of fixed degree
has bounded root mean square, and the elementary Lie brackets contain
only the magnetization density and the inverse square-root scale.
-/

noncomputable section
namespace Squeezing.TiltedSpin

open ChainOperators Conjecture GuardHilbert HybridCasimir HybridGibbs
open Mixed MixedNoise GraphEnergy.Thermal ProductEnergy ProductEnergy.Collective
open GibbsSymmetry TowerIdentity
open Velocity hiding rms
open GraphCost hiding initial
open Finset
open Complex (I)
open scoped InnerProductSpace

variable {N k l : ℕ} {K T U V σ : Op N} {β J m A a p : ℝ}

def ε (N : ℕ) := (Real.sqrt N)⁻¹

def dx (N : ℕ) (m : ℝ) := (ε N:ℂ) • deviationX N (2*m)

def dy (N : ℕ) := (ε N:ℂ) • jy N

def dz (N : ℕ) := (ε N:ℂ) • jz N

theorem eps_nonneg (N : ℕ) : 0 ≤ ε N := by unfold ε; positivity

theorem eps_pos (hn : 0 < N) : 0 < ε N := by unfold ε; positivity

theorem eps_le (hn : 0 < N) : ε N ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact Real.one_le_sqrt.mpr (by exact_mod_cast hn)

theorem eps_cancel (hn : 0 < N) : ε N * Real.sqrt N = 1 :=
  inv_mul_cancel₀ (by positivity)

theorem eps_sq (N : ℕ) : ε N ^ 2 = (N:ℝ)⁻¹ := by
  rw [ε,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem eps_sq_mul (hn : 0 < N) : ε N ^ 2 * N = 1 := by
  rw [eps_sq,inv_mul_cancel₀ (by positivity)]

theorem dx_star (N : ℕ) (m : ℝ) : star (dx N m) = dx N m := by
  rw [dx,star_smul (ε N:ℂ),Complex.star_def,Complex.conj_ofReal,starD]

theorem dy_star (N : ℕ) : star (dy N) = dy N := by
  rw [dy,star_smul (ε N:ℂ),Complex.star_def,Complex.conj_ofReal,starY]

theorem dz_star (N : ℕ) : star (dz N) = dz N := by
  rw [dz,star_smul (ε N:ℂ),Complex.star_def,Complex.conj_ofReal,starZ]

theorem pole (hn : 0 < N) (m : ℝ) :
    (((N:ℝ)⁻¹:ℝ):ℂ) • jx N = (m:ℂ) • (1:Op N) + (ε N:ℂ) • dx N m := by
  rw [dx,deviationX,show (N:ℝ)*(2*m)/2=N*m by ring,smul_smul,←sq,
    ←Complex.ofReal_pow,eps_sq,scalar_sub,smul_smul,←Complex.ofReal_mul,
    inv_mul_cancel_left₀ (show (N:ℝ) ≠ 0 by positivity)]
  abel

theorem scaled_star {T : Op N} (ht : star T = T) (z : ℝ) :
    star ((z:ℂ) • T) = (z:ℂ) • T := by
  rw [star_smul (z:ℂ),Complex.star_def,Complex.conj_ofReal,ht]

def Monomial (m : ℝ) (k : ℕ) (T : Op N) :=
  ∃ U : Op N, Word m k U ∧ T = ((ε N ^ k:ℝ):ℂ) • U

theorem mono_x (N : ℕ) (m : ℝ) : Monomial m 1 (dx N m) :=
  ⟨_,Letter.x.word,by rw [pow_one]; rfl⟩

theorem mono_y (N : ℕ) (m : ℝ) : Monomial m 1 (dy N) :=
  ⟨_,Letter.y.word,by rw [pow_one]; rfl⟩

theorem dz_power (N k : ℕ) : dz N ^ k = ((ε N ^ k:ℝ):ℂ) • (jz N ^ k) := by
  rw [dz,Complex.ofReal_pow]
  induction k with
  | zero => rw [pow_zero,pow_zero,pow_zero,one_smul]
  | succ k ih =>
    rw [pow_succ,ih,pow_succ,pow_succ,scalar_mul,mul_scalar,smul_smul]

theorem mono_z (N : ℕ) (m : ℝ) (k : ℕ) : Monomial m k (dz N^k) :=
  ⟨_,Letter.z.pow k,dz_power N k⟩

theorem Monomial.mul (h : Monomial m k U) (j : Monomial m l V) :
    Monomial m (k+l) (U*V) := by
  obtain ⟨X,hx,rfl⟩ := h
  obtain ⟨Y,hy,rfl⟩ := j
  exact ⟨_,hx.append hy,by rw [scalar_mul,mul_scalar,smul_smul,pow_add,Complex.ofReal_mul]⟩

variable {B : ℕ → ℝ}

theorem Localized.bound (d : Localized σ m B) (hn : 0 < N) (h : Monomial m k T) :
    rms σ T ≤ B k := by
  obtain ⟨U,hU,rfl⟩ := h
  rw [rms,Ward.prepared_smul d.positive,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (eps_nonneg _) _)]
  refine (mul_le_mul_of_nonneg_left (d.moment hU) (pow_nonneg (eps_nonneg _) _)).trans_eq ?_
  rw [mul_left_comm,←mul_pow,eps_cancel hn,one_pow,mul_one]

theorem Localized.mean_bound (d : Localized σ m B) (hn : 0 < N) (h : Monomial m k T) :
    |mean σ T| ≤ B k :=
  (Ward.prepared_mean d.positive d.trace).trans (d.bound hn h)

end Squeezing.TiltedSpin
