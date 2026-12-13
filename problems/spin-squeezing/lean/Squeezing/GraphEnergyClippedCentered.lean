module

public import Squeezing.GraphEnergyClippedRoughness
public import Squeezing.GraphEnergyClippedPhysical

@[expose] public section

/-!
# Centered estimates along the polarized flow

The energy and charge conservation laws identify the reference intensity
of the initial state exactly. Both the estimate using the centered
inverse trace and the weighted square-root estimate refer to the actual
time evolved state.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open GraphSpin.Sparse (axial)
open scoped InnerProductSpace

variable {N : ℕ} {v : Space N} {i j : Fin N}

namespace Walk
variable (p : Walk Γ)


open Mixed

theorem scales_connected {C r b : ℝ} (h : p.Scales C r b) : p.connected := by
  obtain ⟨n,hn⟩ := h.endpt
  intro k hk
  by_contra! hu
  have hv := hn k (by rw [le_antisymm hu (p.rate_nonneg k),mul_zero]; norm_num)
  rw [window_univ hk] at hv
  norm_num at hv

theorem quench_balance (q : Fin N ≃ Γ) (g t : ℝ) :
    let u := Radius.flow (p.matrix q) (1-g) t (plusX N)
    ‖u‖ = 1 ∧ structureFactor q u 0 = 1/4 ∧
      Radius.singletCost (p.matrix q) u =
        g*(volume Γ * (p.average (structureFactor q u)-1/4)) := by
  let H := Radius.H (p.matrix q) (1-g)
  let U := propagator H t
  let u := U (plusX N)
  have hu := propagator_unitary (Radius.H_symm (p.matrix q) (1-g)) t
  have hv : ‖u‖ = 1 :=
    (ContinuousLinearMap.norm_map_of_mem_unitary hu _).trans (plusX_norm N)
  have hh : expval H u = expval H (plusX N) := by
    have he : star U * U = 1 := (Unitary.mem_iff.mp hu).1
    have hc : Commute U H := propagator_commutes (Commute.refl _) _
    unfold u
    rw [expval,expval,←mul_apply_eq_comp,←hc.eq,mul_apply_eq_comp,
      ←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,
      ←mul_apply_eq_comp,he,one_apply_eq_self]
  have hz : ‖jz N u‖ = ‖jz N (plusX N)‖ := by
    have hc : Commute U (jz N) := propagator_commutes (Gaussian.conserved _ _ _) _
    unfold u
    rw [←mul_apply_eq_comp,←hc.eq,mul_apply_eq_comp]
    exact ContinuousLinearMap.norm_map_of_mem_unitary hu _
  refine ⟨hv,?_,?_⟩
  · change structureFactor q u 0 = 1/4
    rw [←p.polarized_spectrum q 0,zero_mode,zero_mode,hz]
  have ha := p.energy_identity q hv g
  have hi := p.energy_identity q (plusX_norm N) g
  rw [p.zero_cost q (plusX_symmetric N),p.flat_average (b:=1/4)
    (fun k _ => p.polarized_spectrum q k)] at hi
  unfold H at hh
  rw [hh] at ha
  change Radius.singletCost (p.matrix q) u = g*(volume Γ * (p.average (structureFactor q u)-1/4))
  linarith only [ha,hi]

theorem centered_quench (q : Fin N ≃ Γ) (hp : p.connected) {c : ℝ} (hc : c ≤ 1)
    (hg : 0 < g) (hs : g ≤ 1/144) (t : ℝ) :
    let u := Radius.flow (p.matrix q) (1-g) t (plusX N)
    Radius.singletCost (p.matrix q) u ≤ 288*g^2*p.inverseCost c ∧
      ∑ k, |structureFactor q u k - 1/4| ≤
        204*g*Real.sqrt (p.inverseCost c*p.trace 0) := by
  let u := Radius.flow (p.matrix q) (1-g) t (plusX N)
  obtain ⟨hv,h0,he⟩ := p.quench_balance q g t
  have hb : (volume Γ-1)*(1/4) = volume Γ/4-structureFactor q u 0 := by
    rw [show structureFactor q u 0 = 1/4 from h0]
    ring
  have ht := p.centered_conserved hp (p.estimate q hv) hc hb hg hs he
  refine ⟨ht.1,le_trans (le_of_eq ?_) ht.2⟩
  rw [←sum_erase_add _ _ (mem_univ (0:Mode Γ)),h0,sub_self,abs_zero,add_zero]

theorem quench_root (q : Fin N ≃ Γ) (hg : 0 < g) (t : ℝ) :
    let u := Radius.flow (p.matrix q) (1-g) t (plusX N)
    let A := structureFactor q u
    ∑ k, p.rate k * (Real.sqrt (p.average A)-Real.sqrt (A k))^2 ≤
      72*Radius.singletCost (p.matrix q) u := by
  obtain ⟨hv,_,he⟩ := p.quench_balance q g t
  have z := p.estimate q hv
  refine p.common_root z ?_
  by_contra! h
  exact (not_lt_of_ge z.energy) (he.trans_lt (mul_neg_of_pos_of_neg hg
    (mul_neg_of_pos_of_neg (vol_pos Γ) (sub_neg.mpr h))))

end Walk


end Squeezing.GraphEnergy.Clipped
