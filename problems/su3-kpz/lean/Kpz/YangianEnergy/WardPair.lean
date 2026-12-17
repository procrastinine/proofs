import Kpz.YangianEnergy.WardRate

/-!
# Decay of the ordered-spin commutator of a boundary perturbation

The two sites of an ordered pair can be anywhere on the ring. Only
the perturbation is required to be supported at the ends.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalHierarchy
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Yangian

open Periodic Cells Kpz.ThermalState Kpz.ThermalState.Block

variable {N d m n L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    {h : Two d} {q : One d} {σ : ℝ} {v : Fin N → ℝ}

variable [NeZero m] {x : Flows} {s r : ℕ}

namespace Periodic

variable {p : One d} {R : ChainOp d L}

omit [NeZero L] in
lemma subset_ad_cost (R : ChainOp d L) (p : One d) (S : Finset (Fin L)) :
    ‖adM R (∑ i ∈ S, loc i p)‖ ≤ 2*‖R‖*(‖p‖ * L) :=
  (norm_comm_le ..).trans (mul_le_mul_of_nonneg_left (norm_loc_sum p _) (by positivity))

omit [NeZero L] in
lemma pair_residual_norm (R : ChainOp d L) (p q : One d) (S T : Finset (Fin L)) :
    ‖adM R (pairSum p q L) -
      (charge q * adM R (∑ i ∈ S, loc i p) +
       charge p * adM R (∑ j ∈ T, loc j q))‖ ≤
      (6 * ‖p‖ * ‖q‖ * (L:ℝ)^2) * ‖R‖ := by
  have h₁ := (norm_comm_le R (pairSum p q L)).trans
    (mul_le_mul_of_nonneg_left (Block.pair_norm p q L) (by positivity))
  have h₂ (X Y : One d) (U : Finset (Fin L)) :
      ‖charge Y * adM R (∑ i ∈ U, loc i X)‖ ≤ ‖Y‖ * L * (2*‖R‖*(‖X‖ * L)) :=
    (norm_mul_le ..).trans (mul_le_mul (norm_loc_sum Y _) (subset_ad_cost R X U)
      (norm_nonneg _) (by positivity))
  exact (norm_sub_le ..).trans ((add_le_add h₁
    ((norm_add_le ..).trans (add_le_add (h₂ p q S) (h₂ q p T)))).trans_eq (by ring))

end Periodic

namespace RationalSquare

variable (Q : RationalSquare V) (hx : width x ≤ m)
include hx

theorem subset_decay (v w : Fin N → ℝ) :
    ∃ D : BufferRate, ∀ {L s r : ℕ} [NeZero L] {A R : Obs d (m*L)},
      Middle m L s A → r < m → Periodic.Around 0 r R →
      (∀ a, Commute R (charge (V.T a))) → ∀ S : Finset (Fin (m*L)),
      ‖canonical (Q.flow (m*L) x) A
        (charge (V.act v) * adM R (∑ i ∈ S, loc i (V.act w)))‖ ≤
        D.bound s (m*L) * ‖R‖ * ‖A‖ := by
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := Q.charged_decay hx v
  refine ⟨⟨C*(1+‖V.act v‖^2)*2*‖V.act w‖,ρ,3,by positivity,hp,hr⟩,?_⟩
  intro L s r inst A R ha hm hR hI S
  have hb := he ha hm (hR.ad_subset S (V.act w)) (mean_subset_ad (Q.flow_spin x) hI S w)
  have hL : 1 ≤ ((m*L:ℕ):ℝ) := by exact_mod_cast NeZero.pos (m*L)
  have h₁ : 1+‖charge (L := m*L) (V.act v)‖^2 ≤
      (1+‖V.act v‖^2) * ((m*L:ℕ):ℝ)^2 := by
    rw [add_mul,one_mul,← mul_pow]
    exact add_le_add (one_le_pow₀ hL) (pow_le_pow_left₀ (norm_nonneg _)
      (norm_loc_sum (V.act v) _) _)
  refine hb.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) (subset_ad_cost R _ _)
      (norm_nonneg _) (by positivity)) (norm_nonneg _)).trans_eq ?_)
  simp only [BufferRate.bound]
  ring

theorem pair_decay (v w : Fin N → ℝ) :
    ∃ D : BufferRate, ∀ {L s r : ℕ} [NeZero L] {A R : Obs d (m*L)},
      Middle m L s A → r < m → Periodic.Around 0 r R →
      (∀ a, Commute R (charge (V.T a))) →
      ‖canonical (Q.flow (m*L) x) A
        (adM R (pairSum (V.act v) (V.act w) (m*L)))‖ ≤
        D.bound s (m*L) * ‖R‖ * ‖A‖ := by
  obtain ⟨C,ρ,hc,hp,hr,he⟩ := Q.boundary_decay hx
  obtain ⟨D,hd⟩ := Q.subset_decay hx v w
  obtain ⟨E,hs⟩ := Q.subset_decay hx w v
  let F : BufferRate := ⟨C * 6 * ‖V.act v‖ * ‖V.act w‖,ρ,2,by positivity,hp,hr⟩
  refine ⟨F.plus (E.plus D),?_⟩
  intro L s r inst A R ha hm hR hI
  have h := he ha hm (hR.pair_residual (V.act v) (V.act w))
  have hb := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pair_residual_norm R _ _ _ _) (by positivity)) (norm_nonneg _))
  rw [map_sub, map_add] at hb
  have hi := (norm_add_le ..).trans
    (add_le_add (hs ha hm hR hI (headSites _ r)) (hd ha hm hR hI (tailSites _ r)))
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add hb hi).trans ?_)
  have hx' := (add_le_add_right (E.plus_le D s (L := m*L)) (F.bound s (m*L))).trans
    (F.plus_le (E.plus D) s)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx' (norm_nonneg R)) (norm_nonneg A))
  unfold F BufferRate.bound
  ring_nf
  exact le_rfl

theorem ordered_decay (v : Fin N → ℝ) :
    ∃ D : BufferRate, ∀ {L s r : ℕ} [NeZero L] {A R : Obs d (m*L)},
      Middle m L s A → r < m → Periodic.Around 0 r R →
      (∀ a, Commute R (charge (V.T a))) →
      ‖canonical (Q.flow (m*L) x) A (adM R (ordered V (V.act v) (m*L)))‖ ≤
        D.bound s (m*L) * ‖R‖ * ‖A‖ := by
  choose D hD using fun a => Q.pair_decay hx
    (fun e => ∑ c, G.f a c e * v c) (Pi.single a 1)
  refine ⟨BufferRate.family univ D,?_⟩
  intro L s r inst A R ha hm hR hI
  rw [ordered_real, map_sum, map_sum]
  refine (norm_sum_le_of_le _ fun a _ => hD a ha hm hR hI).trans ?_
  rw [← Finset.sum_mul,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (BufferRate.family_le _ _ _) (norm_nonneg _)) (norm_nonneg _)

end RationalSquare
end Kpz.Yangian
