module

public import Squeezing.TiltedSpinSymmetric

@[expose] public section

/-!
# Uniform bounds after evolution by a charge-preserving Hamiltonian

The commutator with the normalized charge keeps a transverse spin
density in a norm-bounded family. Pushing all other factors of charge
to the right therefore gives bounds in the initial state, regardless
of time.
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

def sx (N : ℕ) := (((N:ℝ)⁻¹:ℝ):ℂ) • jx N
def sy (N : ℕ) := (((N:ℝ)⁻¹:ℝ):ℂ) • jy N

theorem sy_eq (N : ℕ) : sy N = (ε N:ℂ) • dy N := by
  rw [sy,dy,smul_smul,←sq,←Complex.ofReal_pow,eps_sq]

inductive Transverse : Op N → Prop where
  | x : Transverse (sx N)
  | y : Transverse (sy N)
  | scale {z : ℂ} {T : Op N} : ‖z‖ ≤ 1 → Transverse T → Transverse (z • T)

theorem Transverse.norm (h : Transverse T) (hn : 0 < N) : ‖T‖ ≤ 1 := by
  induction h with
  | x =>
    rw [sx,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (inv_mul_le_iff₀ (show 0 < (N:ℝ) by positivity)).mpr
    exact (jx_norm N).trans (by linarith)
  | y =>
    rw [sy,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply (inv_mul_le_iff₀ (show 0 < (N:ℝ) by positivity)).mpr
    exact (transverse_norm N 1 0 (by norm_num)).trans (by linarith)
  | scale hz _ ih =>
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans ih

theorem Transverse.derivative (h : Transverse T) (hn : 0 < N) :
    Transverse (ad (dz N) T) := by
  have hp : ‖(ε N:ℂ)*I‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (eps_nonneg N)]
    exact eps_le hn
  induction h with
  | x =>
    have hz : jz N*jx N - jx N*jz N = I • jy N := (spin_algebra N).2.2
    have he : ad (dz N) (sx N) = ((ε N:ℂ)*I) • sy N := by
      rw [ad_eq,sx,sy,dz,scalar_mul,mul_scalar,scalar_mul,mul_scalar,sub_eq_iff_eq_add.mp hz,
        smul_add]
      module
    rw [he]
    exact .scale hp .y
  | y =>
    have hz : jy N*jz N - jz N*jy N = I • jx N := (spin_algebra N).2.1
    have he : ad (dz N) (sy N) = (-((ε N:ℂ)*I)) • sx N := by
      rw [ad_eq,sx,sy,dz,scalar_mul,mul_scalar,scalar_mul,mul_scalar,sub_eq_iff_eq_add.mp hz,
        smul_add]
      module
    rw [he]
    exact .scale ((norm_neg _).le.trans hp) .x
  | scale hz _ ih =>
    rw [map_smul]
    exact .scale hz ih

def towerCost (B : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, l => B l
  | k+1, l => towerCost B k l + towerCost B k (l+1) + towerCost B k (l+1)

theorem Localized.translated {B : ℕ → ℝ} (d : Localized σ m B) (hn : 0 < N)
    {H : Op N} (hs : H.toLinearMap.IsSymmetric) (hc : Commute H (jz N)) (t : ℝ)
    (k l : ℕ) (h : Transverse T) :
    rms σ (translate H (tower N k T) t * dz N^l) ≤ towerCost B k l := by
  induction k generalizing T l with
  | zero =>
    rw [tower_zero,towerCost]
    exact (Ward.prepared_mul d.positive).trans
      ((mul_le_of_le_one_left Ward.prepared_nonneg ((translate_norm hs).trans
        (h.norm hn))).trans (d.bound hn (mono_z N m l)))
  | succ k ih =>
    have hz : Commute H (dz N) := (HybridQuench.commute_scalar hc.symm _).symm
    rw [towerCost,tower_normal,GraphEnergy.rotate_add,GraphEnergy.rotate_add,
      translate_mul hs,translate_unchanged hs hz,add_mul,add_mul,mul_assoc,←pow_succ']
    exact (Ward.prepared_add d.positive).trans (add_le_add
      ((Ward.prepared_add d.positive).trans (add_le_add (ih l (h.derivative hn)) (ih (l+1) h)))
      (ih (l+1) h))

theorem Localized.plane {B : ℕ → ℝ} (d : Localized σ m B) (hn : 0 < N)
    (a t : ℝ) (k : ℕ) (h : Transverse T) :
    rms σ (translate (ideal N a) (tower N k T) t) ≤ towerCost B k 0 := by
  simpa only [pow_zero,mul_one] using
    d.translated hn (ideal_symmetric N a) (ideal_charge N a) t k 0 h

end Squeezing.TiltedSpin
