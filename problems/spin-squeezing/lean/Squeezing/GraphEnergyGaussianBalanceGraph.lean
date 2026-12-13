module

public import Squeezing.GraphEnergyGaussianBalanceTransport
public import Squeezing.HomogeneousStability

@[expose] public section

/-!
# Square-root transport on easy-plane graphs

The half-step cancels the explicit finite-volume term in the drift.
Only the thermal torque produced by the nonuniform couplings remains.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius

variable {N : ℕ} {w : Magnet N} {β a D : ℝ}


variable {P : Mat N} {J Jz c m z : ℝ}

theorem graph_remainder (J Jz m : ℝ) (P : Mat N) :
    remainder (probe J Jz m P) (J-Jz) =
      ((((m*N:ℝ)⁻¹:ℝ):ℂ)) • residue J Jz P := by
  rw [remainder,spin_error,show (probe J Jz m P).A = Spin.plane N m from rfl,
    add_sub_cancel_right]

def graphPrice (J Jz β c m : ℝ) :=
  price β (J-Jz) * (4 * torqueCost J Jz β c * m⁻¹)

theorem graph_charge (P : Mat N) (J Jz m : ℝ) : ‖(probe J Jz m P).Q‖ ≤ (N:ℝ)/2 :=
  Homogeneous.Stability.norm_z N

theorem graph_transport (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) z) (h₀ : 0 < m) :
    hs (error (probe J Jz m P) β (J-Jz)) ≤ graphPrice J Jz β c m * rate P/N := by
  let w := probe J Jz m P
  have ha : 0 < J-Jz := sub_pos.mpr hj
  have hp : 0 ≤ price β (J-Jz) := by unfold price; positivity
  have hd (i : w.frame.ι) : shift N (J-Jz) (w.frame.charge i) ≤ J-Jz :=
    (le_abs_self _).trans ((shift_bound hn (charge_bound w.frame
      (graph_charge P J Jz m) i) _).trans_eq (abs_of_pos ha))
  have ht := WeightedTorque.thermal h hg hc hz hj hβ hm hn
  have d := gibbs_density (ferro_symm J Jz P) β
  obtain ⟨hx,hy⟩ := WeightedTorque.cartesian d.positive ht.1 ht.2
  have hs : prepared (base (xxz 0 J Jz P) β) (star (residue J Jz P)) ≤
      2*(torqueCost J Jz β c * rate P) := by
    rw [residue_star,←neg_one_smul ℂ,prepared_smul d.positive,norm_neg,norm_one,one_mul]
    exact hy
  apply (transport_bound w.frame hβ.le ha.le hd).trans
  change price β (J-Jz) *
    (thermal (xxz 0 J Jz P) (remainder (probe J Jz m P) (J-Jz)) β +
      thermal (xxz 0 J Jz P) (star (remainder (probe J Jz m P) (J-Jz))) β) ≤ _
  have eq (T : Op N) : thermal (xxz 0 J Jz P) T β = prepared (base (xxz 0 J Jz P) β) T := by
    rw [thermal,prepared,base_mean (ferro_symm _ _ _)]
  rw [graph_remainder,star_const,Complex.star_def,Complex.conj_ofReal,eq,eq,
    prepared_smul d.positive,prepared_smul d.positive,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < ((m*N:ℝ)⁻¹)),←mul_add]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add hx hs) (by positivity : 0 ≤ (m*N:ℝ)⁻¹)) hp).trans_eq
  rw [graphPrice,torqueCost]
  field_simp
  ring


end Squeezing.GraphEnergy.Gaussian.Balance
