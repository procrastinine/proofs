import Kpz.YangianEnergy.SegmentBoost

/-!
# Separation of the two endpoint contributions

An endpoint current on one side is paired with spin only on
the other side. The latter has zero mean. In particular, no
condition on the equilibrium expectation of the endpoint current
is needed to apply clustering.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy


open Kpz.Setting Periodic
open scoped Matrix.Norms.L2Operator


open Cells
namespace RationalSquare

variable {N d L m r a b j : ℕ} [NeZero d] [NeZero L] [NeZero m]
    {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {x : Flows}
    (hx : width x ≤ m) (hL : 4 ≤ L)

include hL in
theorem cell_pair (U : UniformRing (d^m) ‖(Q.localTerm hx).bond‖)
    {A W : Obs d (m*L)}
    (ha : After r (cellMap d m L A)) (ha' : Before a (cellMap d m L A))
    (hb : After b (cellMap d m L W)) (hb' : Before (L-r) (cellMap d m L W))
    (hg : a + 2*r + 1 ≤ b) (hl : b ≤ L)
    (hz : gibbs (Q.flow (m*L) x) 1 A = 0 ∨ gibbs (Q.flow (m*L) x) 1 W = 0) :
    ‖gibbs (Q.flow (m*L) x) 1 (A*W)‖ ≤ 4*U.C * U.ρ^r * ‖A‖ * ‖W‖ := by
  have he := U.separated (Q.localTerm hx).bond_herm le_rfl hL ha ha' hb hb' hg hl
  unfold cellMap at he
  rw [connected, ← Q.flow_grouped hx hL, coe_reindexAlgEquiv, ← product_change,
    gibbs_change, gibbs_change, gibbs_change, reindex_norm, reindex_norm] at he
  rw [mul_eq_zero.mpr hz, sub_zero] at he
  exact he

theorem saw_crossing (U : UniformRing (d^m) ‖(Q.localTerm hx).bond‖)
    (hm : 2 < m) (h₀ : 1 ≤ r) (h₁ : r+1 ≤ a)
    (h₂ : a + 2*r+2 ≤ j) (h₃ : j + 2*r+2 ≤ b) (h₄ : b+1+r ≤ L)
    (p : Fin (m*L)) (hp : p.val+1 = m*j) :
    ‖gibbs (Q.flow (m*L) x) 1
      (spinDeriv (saw (hL.trans (Nat.le_mul_of_pos_left L (NeZero.pos m))) Q.h8 p)
        (crossing (V.act v) (m*a) (m*j) (m*b)))‖ ≤
      32 * U.C * ‖Q.h8‖ * ‖V.act v‖^2 * ((m*L:ℕ):ℝ)^4 * U.ρ^r := by
  have hL' := hL.trans (Nat.le_mul_of_pos_left L (NeZero.pos m))
  have ha : 1 ≤ m*a := Nat.mul_pos (NeZero.pos m) (by omega)
  have hab := Nat.mul_le_mul_left m (show a ≤ j by omega)
  have hjb := Nat.mul_le_mul_left m (show j ≤ b by omega)
  have hb := Nat.mul_le_mul_left m (show b ≤ L by omega)
  have H := Q.invariant.act v
  obtain ⟨hl,hl'⟩ := boundary_support hm (by omega : 2 ≤ a) (by omega : a+1 ≤ L)
    (by dsimp; omega) (saw_left hL' H ha (by omega) hab p hp)
  obtain ⟨hr,hr'⟩ := boundary_support hm (by omega : 2 ≤ b) (by omega : b+1 ≤ L)
    (by dsimp; omega) (saw_right hL' H hb hjb p hp)
  have hs (u w : ℕ) :
      After u (cellMap d m L (segmentSpin (V.act v) (m*u) (m*w))) ∧
      Before w (cellMap d m L (segmentSpin (V.act v) (m*u) (m*w))) := by
    rw [segmentSpin_grouped]
    exact ⟨segmentSpin_after _ _ _, segmentSpin_before _ _ _⟩
  have hz := Q.segment_mean v (hx.trans (Nat.le_mul_of_pos_right m (NeZero.pos L)))
  have h₅ := Q.cell_pair hx hL U (hl.weaken (by omega : r ≤ a-1)) hl' (hs j b).1
    ((hs j b).2.weaken (by omega)) (by omega) (by omega) (Or.inr (hz _ _))
  have h₆ := Q.cell_pair hx hL U ((hs a j).1.weaken (by omega : r ≤ a)) (hs a j).2
    hr (hr'.weaken (by omega)) (by omega) (by omega) (Or.inl (hz _ _))
  rw [crossing_deriv, gibbs_add]
  refine (norm_add_le ..).trans ((add_le_add h₅ h₆).trans ?_)
  have := U.pos
  have := U.rate
  let D := 4 * ‖Q.h8‖ * ‖V.act v‖ * ((m*L:ℕ):ℝ)^3
  let T := ‖V.act v‖ * ((m*L:ℕ):ℝ)
  calc
    _ ≤ 4*U.C*U.ρ^r * D * T + 4*U.C*U.ρ^r * T * D := by
      have hu := saw_segment_norm hL' Q.h8 p (V.act v)
      have hv := segmentSpin_norm (L := m*L) (V.act v)
      have ht : 0 ≤ 4*U.C*U.ρ^r := by positivity
      have hd : 0 ≤ D := by unfold D; positivity
      have ht' : 0 ≤ T := by unfold T; positivity
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left (hu _ _) ht) (hv _ _) (norm_nonneg _) (mul_nonneg ht hd))
        (mul_le_mul (mul_le_mul_of_nonneg_left (hv _ _) ht) (hu _ _) (norm_nonneg _) (mul_nonneg ht ht'))
    _ = _ := by unfold D T; ring

omit [NeZero L] in
theorem canonical_crossing (hf : 2 * width x < m) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ {L r a j b : ℕ} [NeZero L], 4 ≤ L → 1 ≤ r → r ≤ a → a ≤ j → j ≤ b → b+r ≤ L →
      ‖canonical (Q.flow (m*L) x) (crossing (V.act v) (m*a) (m*j) (m*b)) (Q.seamFlux x)‖ ≤
        C * ρ^r * ‖Q.seamFlux (L := m*L) x‖ * (‖V.act v‖ * (m*L:ℕ))^2 := by
  have hm : width x ≤ m := by omega
  let H := (Q.localTerm hm).bond
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := seam_canonical (d^m) ‖H‖ (norm_nonneg _)
  refine ⟨C,ρ,hc,hp,hr,?_⟩
  intro L r a j b _ hL h₁ h₂ h₃ h₄ h₅
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  have hL' := hL.trans (Nat.le_mul_of_pos_left (n+1) (NeZero.pos m))
  let A := crossing (L := m*(n+1)) (V.act v) (m*a) (m*j) (m*b)
  have hX := seam_support hf (Q.seamFlux_around hL' x)
  have ha : Before (n+1-r) (cellMap d m (n+1) A) ∧ After r (cellMap d m (n+1) A) := by
    unfold A
    rw [crossing_grouped, crossing]
    exact ⟨((segmentSpin_before _ _ _).weaken (by omega)).mul
      ((segmentSpin_before _ _ _).weaken (by omega)),
      ((segmentSpin_after _ _ _).weaken (by omega)).mul
        ((segmentSpin_after _ _ _).weaken (by omega))⟩
  have h := he (Q.localTerm hm).bond_herm le_rfl hL hX (by omega) h₁ ha.1 ha.2
  unfold cellMap at h
  rw [coe_reindexAlgEquiv, reindex_norm, reindex_norm, ← Q.flow_grouped hm hL,
    canonical_change] at h
  exact h.trans (mul_le_mul_of_nonneg_left (crossing_norm ..) (by positivity))

end RationalSquare
end Kpz.Yangian
