import Kpz.ThermalCells.TwoSides

/-!
# Microscopic charges of a blocked bond

Only the sum of the spin components inside the cell needs to be
conserved. The current at momentum zero comes from a fixed two-cell
matrix, with coefficients determined by the positions of the spins.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState Kpz.Yangian
open scoped InnerProductSpace Kronecker

namespace Kpz.ThermalTransport

variable {d m : ℕ} [NeZero d] {η : Bond d} {h : Two d} {β : ℝ}

omit [NeZero d] in
theorem endpoints (h : Two d) (q : Fin m → One d)
    (hi : Commute h (total (∑ i, q i))) :
    (∑ i, incoming h (q i)) = ∑ i, outgoing h (q i) := by
  have hz : adM h (total (∑ i, q i)) = 0 := by rw [ad_apply,hi.eq,sub_self]
  change adM h (((∑ i, q i) ⊗ₖ (1:One d)) + (1:One d) ⊗ₖ (∑ i, q i)) = 0 at hz
  rw [map_add,add_eq_zero_iff_neg_eq] at hz
  unfold incoming outgoing
  rw [← Finset.smul_sum,← Finset.smul_sum,← map_sum,← map_sum,
    ← sum_kron,← kron_sum,← hz,smul_neg,neg_smul]

def cellFlux (h : Two d) (q : Fin m → One d) :=
  ∑ i, (i.val • incoming h (q i) + (m-i.val) • outgoing h (q i))

namespace GibbsLimit

variable {f : One d} (G : GibbsLimit η β f) (he : η.h = toCfg h)
    (q : Fin m → One d) (hi : Commute h (total (∑ i, q i)))

def components (he : η.h = toCfg h) (q : Fin m → One d) (hi : Commute h (total (∑ i, q i))) :
    G.equilibrium.Balance m where
  q i := G.form.embed (spinDensity (q i))
  a i := G.probe (incoming h (q i))
  b i := G.probe (outgoing h (q i))
  spin _ := G.embed_local _
  incoming _ := G.probe_mem _
  outgoing _ := G.probe_mem _
  equal := by rw [← map_sum,← map_sum,endpoints h q hi]
  equation i := G.spin_derivative he (q i)

theorem sum_components :
    (∑ i, (G.components he q hi).q i) =
      G.probe ((∑ i, q i) ⊗ₖ (1 : One d)) := by
  rw [sum_kron,map_sum]
  exact Finset.sum_congr rfl fun i _ => (G.probe_left (q i)).symm

theorem sum_flux :
    (G.components he q hi).totalCurrent = G.probe (cellFlux h q) := by
  simp only [Equilibrium.Balance.totalCurrent,cellFlux,map_sum,map_add,map_nsmul]
  rfl

variable [NeZero m]
    (hp : 0 < (G.equilibrium.phi (G.probe ((∑ i, q i) ⊗ₖ 1))
      (G.probe ((∑ i, q i) ⊗ₖ 1)) 0 0).re)

def componentCharge (he : η.h = toCfg h) (q : Fin m → One d) (hi : Commute h (total (∑ i, q i)))
    (hp : 0 < (G.equilibrium.phi (G.probe ((∑ i, q i) ⊗ₖ 1))
      (G.probe ((∑ i, q i) ⊗ₖ 1)) 0 0).re) : Charge (G.equilibrium.induced m) :=
  (G.components he q hi).charge (by rw [G.sum_components]; exact hp)

theorem component_current (t : ℝ) :
    (G.equilibrium.induced m).phi (G.componentCharge he q hi hp).j
      (G.componentCharge he q hi hp).j 0 t =
      G.equilibrium.phi (G.probe (cellFlux h q)) (G.probe (cellFlux h q)) 0 t / m := by
  rw [componentCharge,Equilibrium.Balance.total_pair,G.sum_flux]

theorem component_susceptibility :
    (G.componentCharge he q hi hp).correlation.χ =
      (G.equilibrium.phi (G.probe ((∑ i, q i) ⊗ₖ 1))
        (G.probe ((∑ i, q i) ⊗ₖ 1)) 0 0).re / m := by
  rw [componentCharge,Equilibrium.Balance.susceptibility,G.sum_components]

end GibbsLimit
end Kpz.ThermalTransport
