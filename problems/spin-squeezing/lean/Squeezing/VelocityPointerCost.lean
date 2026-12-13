module

public import Squeezing.VelocityPointerWord
public import Squeezing.WardRootEntropy
public import Squeezing.VelocityCross

@[expose] public section

/-!
# Bounded energy change from spatial averages

On an interaction with bounded support and bounded per-site strength,
a single pulse from a spatial average costs order inverse square root
of the volume in thermal norm. The commutator of this change with a
second pulse costs order inverse volume in operator norm.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

variable {N k n : ℕ} {H A B : Op N} {K C R β : ℝ}

def Local (k : ℕ) (C R : ℝ) (A : Op N) :=
  Average A k C (R^2) ∧ Average (star A) k C (R^2)

theorem local_self (a : Average A k C (R^2)) (h : star A = A) : Local k C R A := by
  exact ⟨a,by rw [h]; exact a⟩

theorem local_thermal (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K (K*N))
    (a : Local k C R A) (hr : 0 < R) (hβ : 0 < β) :
    thermal H (comm H A) β ≤ speedCost k K (2*C) β / R := by
  have ht := (complex_speed h e a.1 a.2 hr hβ 0).size
  rw [velocity,translate_zero,thermal_smul h,Complex.norm_I,one_mul,comm_scalar,thermal_smul h,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at ht
  exact (le_div_iff₀' hr).mpr ht

theorem local_root (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K (K*N))
    (a : Local k C R A) (hr : 0 < R) (hβ : 0 < β) :
    hs (comm A (gibbsRoot H β)) ≤ Real.sqrt (β/4 * bracketRate k K C) / R := by
  have ht := a.1.root a.2 h e hβ.le
  rw [←mul_div_assoc] at ht
  apply (le_div_iff₀ hr).mpr
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow]
  exact (le_div_iff₀ (sq_pos_of_pos hr)).mp ht

def pulseCost (k : ℕ) (K C β : ℝ) :=
  2 * (speedCost k K (2*C) β + localRate k K C * Real.sqrt (β/4 * bracketRate k K C))

def pairCost (k : ℕ) (K C : ℝ) :=
  4 * bracketRate k K C + 8 * (2*k*C*C) * localRate k K C

theorem pulse_energy (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K (K*N))
    (a : Pulse (Local k C R) A) (hr : 0 < R) (hβ : 0 < β) :
    thermal H (comm H A) β ≤ pulseCost k K C β / R := by
  obtain ⟨B,b,p,rfl⟩ := a
  refine (p.thermal_cost h _).trans ?_
  have he := mul_le_mul (Expansion.norm (b.1.deriv e)) (local_root h e b hr hβ)
    hs_nonneg (Expansion.bound (b.1.deriv e))
  refine (mul_le_mul_of_nonneg_left (add_le_add (local_thermal h e b hr hβ) he)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold pulseCost localRate
  ring

theorem pulse_pair (e : Expansion H k K (K*N)) (a : Pulse (Local k C R) A)
    (b : Pulse (Local k C R) B) : ‖comm B (comm H A)‖ ≤ pairCost k K C / R^2 := by
  obtain ⟨X,x,p,rfl⟩ := a
  obtain ⟨Y,y,s,rfl⟩ := b
  refine (p.double_meter s H).trans ?_
  have he := mul_le_mul (y.1.small x.1) (Expansion.norm (x.1.deriv e)) (norm_nonneg _)
    ((norm_nonneg _).trans (y.1.small x.1))
  rw [mul_assoc (8:ℝ)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (y.1.small (x.1.deriv e))
    (by norm_num : (0:ℝ) ≤ 4)) (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 8))).trans_eq ?_
  unfold pairCost bracketRate localRate
  ring

def circuitCost (k : ℕ) (K C β t : ℝ) :=
  t * pulseCost k K C β + t^2 * pairCost k K C

theorem circuit_energy (h : H.toLinearMap.IsSymmetric) (e : Expansion H k K (K*N))
    (a : Local k C R A) (c : Word (Pulse (Local k C R)) n B)
    (hr : 0 < R) (hβ : 0 < β) {t : ℝ} (ht : n ≤ t*R) :
    thermal H (comm H B) β ≤ circuitCost k K C β t := by
  have hk := e.positive
  have hc := a.1.positive
  have hp := (complex_speed h e a.1 a.2 hr hβ 0).positive
  have h₁ : 0 ≤ pulseCost k K C β := by unfold pulseCost localRate; positivity
  have h₂ : 0 ≤ pairCost k K C := by unfold pairCost bracketRate localRate; positivity
  have hh := Word.energy (pulse_unit _) c h
    (fun _ p => pulse_energy h e p hr hβ) (fun _ _ p s => pulse_pair e p s)
    (by positivity : 0 ≤ pairCost k K C / R^2)
  refine hh.trans ((add_le_add
    (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ pulseCost k K C β / R))
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ht 2)
      (by positivity : 0 ≤ pairCost k K C / R^2))).trans_eq ?_)
  unfold circuitCost
  field_simp

end Squeezing.Velocity.Pointer
