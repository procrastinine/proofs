module

public import Squeezing.GraphEnergyGaussianBalanceJointLaw

@[expose] public section

/-!
# Joint distribution of total spin and axial charge

Spin length need not be conserved by a nonuniform graph Hamiltonian.
Every Casimir projector nevertheless commutes with the collective spin
algebra, so its actual joint law with the charge obeys the same bound.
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
open Finset
variable {m : ℝ}
variable {P : Mat N} {J Jz c : ℝ}


theorem casimir_raise (N : ℕ) (m : ℝ) : Commute (casimir N) (Spin.plane N m) := by
  obtain ⟨h₁,h₂,h₃⟩ := spin_algebra N
  obtain ⟨hx,hy,_⟩ := Protection.spin_casimir _ _ _ h₁ h₂ h₃
  exact (HybridQuench.commute_scalar
    (hx.add_right (HybridQuench.commute_scalar hy.symm _).symm).symm _).symm

theorem casimir_charge (N : ℕ) : Commute (casimir N) (jz N) := by
  obtain ⟨h₁,h₂,h₃⟩ := spin_algebra N
  exact (Protection.spin_casimir _ _ _ h₁ h₂ h₃).2.2

def spinLength (w : Magnet N) (m : ℝ) (hQ : w.Q = jz N) (hA : w.A = Spin.plane N m) :
    Resolution w (Fin (N+1)) where
  op l := GraphSpin.P N l.val
  self l := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (GraphSpin.P_hermitian N l.val)
  complete := by
    simp only [GraphSpin.P_idem]
    rw [Fin.sum_univ_eq_sum_range (GraphSpin.P N),GraphSpin.P_sum]
  charge l := by
    rw [hQ]
    exact (GraphSpin.P_commute _ (casimir_charge N)).symm
  raise l := by
    rw [hA]
    exact (GraphSpin.P_commute _ (casimir_raise N m)).symm

def graphLength (J Jz : ℝ) (P : Mat N) :=
  spinLength (system J Jz P) 1 rfl rfl

theorem spin_length_hellinger (f : (system J Jz P).Frame)
    (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hβ : 0 < β) (hz : 0 ≤ Jz) (hj : Jz < J) (hm : Phase (β*J/2) m) (h₀ : 0 < m) :
    let p := fun (l : Fin (N+1)) (i : ℕ) =>
      gibbs (xxz 0 J Jz P) (GraphSpin.P N l.val * slice f (site N i)) β
    let v := fun (l : Fin (N+1)) => gibbs (xxz 0 J Jz P) (GraphSpin.P N l.val) β
    (∑ l, ∑ i ∈ range (N+1), (Real.sqrt (p l i) -
      Real.sqrt (v l * gaussian N (β*(J-Jz)) i ^2))^2) ≤
        graphConstant J Jz β c m * (rate P ^ 2 / N) := by
  simpa only [Resolution.law,Resolution.weight,graphLength,spinLength,GraphSpin.P_idem,
    show (system J Jz P).H = xxz 0 J Jz P from rfl]
    using joint_graph_hellinger (graphLength J Jz P) f h hg hn hc hβ hz hj hm h₀


end Squeezing.GraphEnergy.Gaussian.Balance
