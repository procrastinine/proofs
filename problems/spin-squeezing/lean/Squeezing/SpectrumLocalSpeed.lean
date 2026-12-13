module

public import Squeezing.SpectrumSpeed
public import Squeezing.SpectrumAverages

@[expose] public section

/-!
# Thermal speed from bounded support and per-site strength
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open ChainOperators GuardHilbert Conjecture HybridGibbs
open scoped InnerProductSpace
variable {N : ℕ} {r ε β : ℝ}

namespace Magnet

variable (m : Magnet N)

open Ward TowerIdentity

variable {k : ℕ} {V C K T U : ℝ}

theorem first_bound {A : Op N} (a : Average A k C V) (b : Average (star A) k C V)
    (h : Expansion m.H k K T) :
    ‖m.curvature A‖ ≤ (2*(2*k:ℕ)*C*(4*k*K*C))/V :=
  b.small (a.deriv h)

theorem adj_deriv (A : Op N) : star (m.deriv A) = -m.deriv (star A) := by
  have he : star m.H = m.H := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr m.hH
  rw [deriv,Radius.star_minus,star_mul,star_mul,he,deriv,neg_sub]

theorem third_bound (a : Average m.A k C V) (b : Average (star m.A) k C V)
    (h : Expansion m.H k K T) :
    ‖m.curvature m.D‖ ≤
      (2*(2*(2*k):ℕ)*(4*k*K*C)*(4*(2*k:ℕ)*K*(4*k*K*C)))/V := by
  have hd : Average m.D (2*k) (4*k*K*C) V := a.deriv h
  have hd' : Average (star m.D) (2*k) (4*k*K*C) V := by
    rw [D,m.adj_deriv]
    have ht := (b.deriv h).smul (-1:ℂ)
    rw [Spin.scalar_neg,one_smul] at ht
    simpa using! ht
  exact m.first_bound hd hd' (h.grow (by omega) le_rfl le_rfl)

/-- A volume-independent upper bound on V times the thermal speed squared. -/
def speedLimit (k : ℕ) (K C β : ℝ) :=
  (1+2/β)*(2*(2*k:ℕ)*C*(4*k*K*C)) +
    2*(2*(2*k):ℕ)*(4*k*K*C)*(4*(2*k:ℕ)*K*(4*k*K*C))

theorem speedLimit_nonneg (k : ℕ) (hk : 0 ≤ K) (hc : 0 ≤ C) (hβ : 0 < β) :
    0 ≤ speedLimit k K C β := by unfold speedLimit; positivity

theorem local_speed (a : Average m.A k C V) (b : Average (star m.A) k C V)
    (h : Expansion m.H k K T) (hβ : 0 < β) :
    m.gapMoment β ≤ speedLimit k K C β / V := by
  apply (m.speed hβ).trans
  rw [speedLimit,add_div,mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (m.first_bound a b h) (by positivity))
    (m.third_bound a b h)

end Magnet

end Squeezing.RotationSpectrum
