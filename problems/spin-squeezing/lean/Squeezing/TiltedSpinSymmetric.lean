module

public import Squeezing.TiltedSpinLimits

@[expose] public section

/-!
# Iterating the anticommutator with the charge

Repeated anticommutators increase the degree of each word by one.
For time-dependent bounds we will also use a second expression
involving the commutator and multiplication on the right.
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

open GraphEnergy (ad ad_eq)

def sym (N : ℕ) : Module.End ℂ (Op N) where
  toFun T := dz N*T+T*dz N
  map_add' U V := by rw [mul_add,add_mul]; abel
  map_smul' z T := by
    change dz N*(z • T)+(z • T)*dz N = z • (dz N*T+T*dz N)
    rw [mul_scalar,scalar_mul,smul_add]

def tower (N k : ℕ) := (sym N)^k

theorem sym_eq (T : Op N) : sym N T = dz N*T+T*dz N := rfl

theorem tower_zero (T : Op N) : tower N 0 T = T := by rw [tower,pow_zero]; rfl

theorem tower_succ (T : Op N) (k : ℕ) : tower N (k+1) T = sym N (tower N k T) := by
  rw [tower,pow_succ',tower]
  rfl

theorem tower_inner (T : Op N) (k : ℕ) :
    tower N (k+1) T = tower N k (dz N*T) + tower N k (T*dz N) := by
  rw [tower,pow_succ,mul_apply_eq_comp,sym_eq,map_add,tower]

theorem tower_right (T : Op N) (k : ℕ) : tower N k (T*dz N) = tower N k T * dz N := by
  induction k with
  | zero => rw [tower_zero,tower_zero]
  | succ k ih =>
    rw [tower_succ,tower_succ,ih,sym_eq,sym_eq,add_mul,mul_assoc (dz N)]

theorem tower_normal (T : Op N) (k : ℕ) :
    tower N (k+1) T =
      tower N k (ad (dz N) T) + tower N k T*dz N + tower N k T*dz N := by
  rw [tower_inner,ad_eq,map_sub,tower_right]
  abel

theorem Localized.tower_bound {B : ℕ → ℝ} (d : Localized σ m B) (hn : 0 < N)
    (k : ℕ) (h : Monomial m l T) : rms σ (tower N k T) ≤ 2^k * B (l+k) := by
  induction k generalizing T l with
  | zero => simpa only [pow_zero,one_mul,Nat.add_zero,tower_zero] using d.bound hn h
  | succ k ih =>
    have hz : Monomial m 1 (dz N) := by simpa only [pow_one] using mono_z N m 1
    rw [tower_inner]
    refine (Ward.prepared_add d.positive).trans ((add_le_add (ih (hz.mul h))
      (ih (h.mul hz))).trans_eq ?_)
    rw [show 1+l+k=l+(k+1) by omega,show l+1+k=l+(k+1) by omega,pow_succ]
    ring

end Squeezing.TiltedSpin
