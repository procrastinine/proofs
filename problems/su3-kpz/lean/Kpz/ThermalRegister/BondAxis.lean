import Kpz.ThermalRegister.BondProbeLimit
import Kpz.ThermalFlow.PeriodicPair
import Kpz.ThermalFlow.HierarchyUpper

/-!
# The nearest-neighbor interaction inside a rational hierarchy

The two-site classification fixes a multiple of the exchange flow
and a scalar per bond. On a ring this scalar only shifts all energies
by the same amount. Thus the upper bound proved with grouped sites
applies to the original spin spectrum without changing either space
or time units.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.ThermalHierarchy
open scoped Topology InnerProductSpace Kronecker Fin.CommRing

namespace Kpz.Yangian

open Cells Periodic

variable {N d m L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {η : Bond d} {h : Two d} {β t : ℝ} {c : Flows} {v y : Fin N → ℝ}

namespace Periodic

lemma width_exchange (a : ℝ) : width (a • axis 0) + 1 ≤ 3 := by
  apply Nat.succ_le_succ
  rw [width_le,smul_axis]
  intro i hi
  have he : i = 0 := by
    by_contra h
    exact Finsupp.mem_support_iff.mp hi (Finsupp.single_eq_of_ne h)
  omega

omit [NeZero d] in
lemma link_left [NeZero L] (hL : 4 ≤ L) (q : One d) (i : Fin L) :
    link hL (q ⊗ₖ 1) i = loc i q := by
  rw [link,pair_kron,loc_one,mul_one]

end Periodic

namespace RationalSquare

variable (Q : RationalSquare V) {σ μ : ℝ}

lemma ring_interaction [NeZero L] (hL : 4 ≤ L) (σ μ : ℝ) :
    hamiltonian hL (Q.interaction σ μ) =
      Q.flow L ((σ/2) • axis 0) - (-(L:ℂ) * μ) • 1 := by
  rw [map_smul,Q.flow_axis,Q.chargeAt_zero hL,neg_mul,neg_smul,sub_neg_eq_add]
  simp only [hamiltonian,link,interaction,map_add,map_smul,map_one,sum_add_distrib,
    ← Finset.smul_sum,sum_const,card_univ,Fintype.card_fin,← Complex.coe_smul]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,mul_comm (μ:ℂ)]

lemma ring_interaction_pair (σ μ : ℝ) (q : One d) (β t : ℝ) (x : ℤ) (hL : 4 ≤ L) :
    ringAt (Q.interaction σ μ) (q ⊗ₖ 1) (q ⊗ₖ 1) β t x L =
      Q.siteRing ((σ/2) • axis 0) q q β t x L := by
  let _ : NeZero L := ⟨by omega⟩
  rw [ringAt_eq hL,ringPair,link_left,link_left,Q.ring_interaction,
    siteRing,dite_eq_left (NeZero.ne L)]
  exact Range.sitePair_offset _ _ _ _ _ _ _ _

theorem spectrum_interaction (he : η.h = toCfg (Q.interaction σ μ))
    (g : GibbsLimit η β) (hv : V.act v ≠ 0) (hs : η.Conserves (V.act v))
    (hp : 0 < g.susceptibility (V.act v)) :
    (g.charge (V.act v) hs hp).spectrum =
      (Q.physicalCharge (width_exchange (σ/2)) v β hv).spectrum := by
  refine Q.spectrum_eq_of_ring _ he (Q.interaction_herm _ _) g hv hs hp ?_
  intro t x
  filter_upwards [eventually_ge_atTop 4] with L hL
  exact Q.ring_interaction_pair σ μ _ _ _ _ hL

theorem HierarchyUpper.bond {Q : RationalSquare V} (hu : Q.HierarchyUpper)
    (he : η.h = toCfg h) (hi : Invariant V h) (hh : hᴴ = h) (hy : y ≠ 0)
    (ht : Test V h σ (V.act y)) (g : GibbsLimit η β) (hv : V.act v ≠ 0) :
    g.SpinUpper (V.act v) := by
  obtain ⟨a,rfl⟩ := (Q.classify (σ:=σ) hy).mp ⟨hi,hh,ht⟩
  intro hs hp
  rw [Q.spectrum_interaction he g hv hs hp]
  exact hu.upper _ _ _ _

end RationalSquare
end Kpz.Yangian
