module

public import Squeezing.GraphEnergyGaussianRotor
public import Squeezing.DiffuseXXZ

@[expose] public section

/-!
# Spatial bounds for the error in the raising frequency

All estimates on repeated commutators are in operator norm. They use
only the stochastic row bound, independently of any spin-sector or
energy cutoff.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open RotationSpectrum TowerIdentity Ward GraphDynamics
variable {N : ℕ} {P : Mat N} {J Jz m a : ℝ}

def probe (J Jz m : ℝ) (P : Mat N) :=
  Spin.raw (xxz 0 J Jz P) (ferro_symm J Jz P) (conserved J Jz P) m

def interactionCost (J Jz : ℝ) := 2*|J| + |J-Jz|

theorem expansion (h : Regular P 0) (J Jz : ℝ) :
    Expansion (xxz 0 J Jz P) 2 (interactionCost J Jz) (interactionCost J Jz*N) := by
  rw [DiffuseSpin.ferro_system,interactionCost,add_mul]
  exact DiffuseSpin.system_expansion (DiffuseSpin.iso_expansion h J)
    (DiffuseSpin.regular_bonds h (J-Jz))

theorem mean_charge (hn : 0 < N) (J Jz m a : ℝ) (P : Mat N) :
    Average (bias (probe J Jz m P) a) 1 (|a|/2) N := by
  change Average (((a/N:ℝ):ℂ) • jz N) 1 _ _
  rw [z_halfSpin]
  have hh := (Spin.pauli FieldGround.Layers.z_pauli N).smul ((a/N:ℝ):ℂ)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N)] at hh
  exact hh.grow le_rfl (le_of_eq (by ring)) (le_of_eq (by field_simp))

def driftCost (J Jz m a : ℝ) :=
  4*(2:ℝ)*interactionCost J Jz*m⁻¹ + 2*m⁻¹*(|a|/2)

theorem local_drift (h : Regular P 0) (hn : 0 < N) (hm : 0 < m) (a : ℝ) :
    Average (driftError (probe J Jz m P) a) 4 (driftCost J Jz m a) N := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast hn
  have ha := (Spin.plane_local hn hm).1
  have hd := (ha.larger (l:=2) (by decide) le_rfl hn').deriv (expansion h J Jz)
  have he := ((ha.mul (mean_charge hn J Jz m a P)).larger (l:=4)
    (by decide) le_rfl hn').smul (-1:ℂ)
  rw [Spin.scalar_neg,one_smul,norm_neg,norm_one,one_mul] at he
  have ht := hd.add he
  rw [←sub_eq_add_neg,Nat.cast_ofNat] at ht
  exact ht

theorem plane_scale (N : ℕ) (m : ℝ) :
    Spin.plane N m = ((((m*N:ℝ)⁻¹:ℝ):ℂ)) • ProductEnergy.raising N := by
  rw [Spin.plane,Complex.ofReal_inv]
  rfl

theorem frequency_eq (J Jz m a : ℝ) (P : Mat N) :
    ProductEnergy.frequency N a 1 = bias (probe J Jz m P) a +
      ((a/(2*N):ℝ):ℂ) • (1 : Op N) := by
  change _ = ((a/N:ℝ):ℂ) • jz N + _
  rw [ProductEnergy.frequency,Complex.ofReal_one,one_smul,one_smul,
    show a/(N:ℝ) = a/(2*N)+a/(2*N) by ring,Complex.ofReal_add]
  module

theorem spin_error (J Jz m : ℝ) (P : Mat N) :
    driftError (probe J Jz m P) (J-Jz) =
      ((((m*N:ℝ)⁻¹:ℝ):ℂ)) • residue J Jz P +
      (((J-Jz)/(2*N):ℝ):ℂ) • Spin.plane N m := by
  have he := residue_eq J Jz P
  rw [frequency_eq J Jz m] at he
  change xxz 0 J Jz P * Spin.plane N m - Spin.plane N m * xxz 0 J Jz P -
    Spin.plane N m * bias (probe J Jz m P) (J-Jz) = _
  rw [he,plane_scale,Magnet.deriv,show (system J Jz P).H = xxz 0 J Jz P from rfl,
    Radius.smul_right,Radius.smul_left,Radius.smul_left,mul_add,Radius.smul_right,mul_one]
  module

end Squeezing.GraphEnergy.Gaussian
