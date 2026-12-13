module

public import Squeezing.GraphEnergyGaussianBalancePacketFactor

@[expose] public section

/-!
# Trace distance of the whole packet

The comparison retains the exact marginal on the common space. It
allows arbitrary coherences between distinct lengths in that space
and arbitrary phases on the charge register.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius
open Finset
open GraphSpin (P P_commute P_idem P_hermitian P_mul casimir_P spin)
namespace Packet

variable {N j k l : ℕ}

variable {T A X Y B : Op N} {w : Magnet N} {β a z : ℝ}

variable {K : ℕ → ℕ → Op N}
variable {d : ℕ → ℂ} {θ : ℝ}


def strongError (θ : ℝ) (X : ℕ → Op N) :=
  sqNorm (fun i => centered θ X i * W N)

def inverseMass (X : ℕ → Op N) := sqNorm (fun i => X i*inverseW N)

theorem inverseMass_nonneg (X : ℕ → Op N) : 0 ≤ inverseMass X := sqNorm_nonneg _

theorem strongError_nonneg (θ : ℝ) (X : ℕ → Op N) : 0 ≤ strongError θ X := sqNorm_nonneg _

theorem kernel_sub (K : ℕ → ℕ → Op N) (d : ℕ → ℂ) (θ : ℝ) (X : ℕ → Op N) :
    let B := spread θ (average θ X)
    let Z := centered θ X
    read K (sample d X) - read K (sample d B) =
      read K (pair (dress d Z) (dress d X)) + read K (pair (dress d B) (dress d Z)) := by
  simp only [read,sample,pair,dress,centered,remainder,spread,GibbsSymmetry.scalar_sub,
    Ladders.op_star_sub,sub_mul,mul_sub,trace_sub,sum_sub_distrib]
  abel

theorem inverse_spread (hn : 0 < N) (ht : 0 < θ) (X : ℕ → Op N) :
    inverseMass (spread θ (average θ X)) ≤ (1+momentBound θ 1) * inverseMass X := by
  have he : (fun j => spread θ (average θ X) j * inverseW N) =
      spread θ (average θ (fun j => X j*inverseW N)) := by
    funext j
    rw [spread,spread,avg_right,GibbsSymmetry.scalar_mul]
  rw [inverseMass,he]
  exact (spread_norm hn ht _).trans
    (mul_le_mul_of_nonneg_left (avg_weight _ _) (gaussian_mass_pos ht).le)

theorem kernel_bound (hd : Weight N d) (h : Contracts K) (hn : 0 < N)
    (ht : 0 < θ) (X : ℕ → Op N) :
    ‖read K (sample d X) - read K (sample d (spread θ (average θ X)))‖ ≤
      (1+Real.sqrt (1+momentBound θ 1)) *
        Real.sqrt (strongError θ X * inverseMass X) := by
  have h₁ : W N * star (inverseW N) = 1 := by rw [show star (inverseW N) = inverseW N from
    scale_star _ _,W_inv]
  have h₂ : inverseW N * star (W N) = 1 := by rw [show star (W N) = W N from
    scale_star _ _,inv_W]
  rw [kernel_sub,add_mul,one_mul]
  apply (norm_add_le _ _).trans
  refine add_le_add (weighted_read hd h _ _ _ _ h₁)
    ((weighted_read hd h _ _ _ _ h₂).trans ?_)
  rw [←Real.sqrt_mul (gaussian_mass_pos ht).le]
  apply Real.sqrt_le_sqrt
  apply (mul_le_mul_of_nonneg_right (inverse_spread hn ht X)
    (strongError_nonneg θ X)).trans_eq
  ring

theorem distance_bound (hd : Weight N d) (h : Contracts K) (hn : 0 < N)
    (ht : 0 < θ) (X : ℕ → Op N) :
    deviation K d θ X ≤ (2+momentBound θ 1+Real.sqrt (1+momentBound θ 1)) *
        Real.sqrt (strongError θ X * inverseMass X) := by
  unfold deviation
  apply (norm_sub_le_norm_sub_add_norm_sub _ (read K (sample d (spread θ (average θ X)))) _).trans
  rw [norm_sub_rev (read K (sample d (spread θ (average θ X))))]
  apply (add_le_add (kernel_bound hd h hn ht X) (marginal_error_bound hd h hn ht X)).trans_eq
  unfold strongError inverseMass
  ring

theorem Ladders.packet (s : Ladders N) (hd : Weight N d) (h : Contracts K)
    (hn : 0 < N) (hβ : 0 < β) (ha : 0 < a) (hq : w.Q = jz N)
    (hA : w.A = Spin.plane N 1) (hc : Commute (jz N) T) :
    deviation K d (β*a) (s.block T) ≤
      (2+momentBound (β*a) 1+Real.sqrt (1+momentBound (β*a) 1)) *
        Real.sqrt (packetCost w β a T * inverseMass (s.block T)) := by
  have ht := mul_pos hβ ha
  apply (distance_bound hd h hn ht _).trans
  have hh := gaussian_mass_pos ht
  apply mul_le_mul_of_nonneg_left _ (by linarith only [hh,Real.sqrt_nonneg (1+momentBound (β*a) 1)])
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (s.fit_right hn hβ ha hq hA hc)
    (inverseMass_nonneg _))

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
