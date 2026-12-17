import Kpz.YangianEnergy.Seam
import Kpz.YangianEnergy.Spin
import Kpz.ThermalState.Decay

/-!
# Open and periodic Gibbs states

Deleting the bond across the periodic boundary identifies the sum
on the remaining sites with the ordinary open-chain Hamiltonian.
An upper bound on the interaction norm suffices for a uniform
comparison of the two Gibbs inner products.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

open Kpz.Setting

variable {d n : ℕ} {h : Two d} (hL : 4 ≤ n+1)

lemma pair_norm {x y : Fin (n+1)} (he : x ≠ y) (h : Two d) : ‖pair he h‖ ≤ ‖h‖ := by
  let F : Two d →⋆ₐ[ℂ] ChainOp d (n+1) :=
    {pair he with map_star' := fun M => (pair_star he M).symm}
  exact NonUnitalStarAlgHom.norm_apply_le F h

lemma toCfg_norm (h : Two d) : ‖toCfg h‖ ≤ ‖h‖ := by
  let F : Two d →⋆ₐ[ℂ] ChainOp d 2 :=
    {(reindexAlgEquiv ℂ ℂ (cfgEquiv d)).toAlgHom with map_star' := fun M => toCfg_conjTranspose M}
  exact NonUnitalStarAlgHom.norm_apply_le F h

lemma link_norm (h : Two d) (i : Fin (n+1)) : ‖link hL h i‖ ≤ ‖h‖ := pair_norm _ _

def unwrapped (h : Two d) (i : Fin (n+1)) : ChainOp d (n+1) :=
  if i = Fin.last n then 0 else link hL h i

lemma unwrap_band (h : Two d) : Band (unwrapped hL h) (unwrapped hL h) 1 := by
  intro i j hij
  unfold unwrapped
  split
  · exact Commute.zero_left _
  split
  · exact Commute.zero_right _
  exact link_band hL h h hij

lemma unwrap_norm (h : Two d) (i : Fin (n+1)) : ‖unwrapped hL h i‖ ≤ ‖h‖ := by
  unfold unwrapped
  split
  · rw [norm_zero]
    exact norm_nonneg _
  exact link_norm _ _ _

variable [NeZero d]

def openBond (hh : hᴴ = h) : Bond d :=
  Bond.ofHerm (toCfg h) ((toCfg_conjTranspose h).symm.trans (congrArg toCfg hh))

lemma link_open (h : Two d) (i : Fin n) :
    link hL h i.castSucc = place i h := by
  have e : i.castSucc + 1 = i.succ := by
    apply Fin.ext
    rw [Fin.val_add_one, ite_eq_right (Fin.castSucc_ne_last i)]
    rfl
  rw [link_eq hL h e (show i.castSucc ≠ i.succ by intro h; simpa using congrArg Fin.val h)]
  exact pair_place i h

lemma open_sum (hh : hᴴ = h) :
    (∑ i, unwrapped hL h i) = bondEnergy (openBond hh) (univ : Finset (Fin n)) := by
  rw [Fin.sum_univ_castSucc, unwrapped, ite_eq_left rfl, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [unwrapped, ite_eq_right (Fin.castSucc_ne_last i), link_open, place_apply]
  exact (bond_at (η := openBond hh) (h := h) rfl i).symm

lemma ring_order (hh : hᴴ = h) {K β : ℝ} (hk : ‖h‖ ≤ K) :
    normalizedWeight (hamiltonian hL h) β ≤ Seam.factor K (β/2) ^ 4 •
      normalizedWeight (bondEnergy (openBond hh) (univ : Finset (Fin n))) β := by
  have hh' := hamiltonian_star hL hh
  have ho := bondEnergy_herm (openBond hh) (univ : Finset (Fin n))
  have hh₁ (i : Fin (n+1)) := (link_norm hL h i).trans hk
  have hh₂ (i : Fin (n+1)) := (unwrap_norm hL h i).trans hk
  have he (i : Fin (n+1)) (hi : i ≠ Fin.last n) : link hL h i = unwrapped hL h i :=
    (ite_eq_right hi).symm
  refine normalized_comparison hh' ho (weight_le_of_factor hh' ho ?_)
    (weight_le_of_factor ho hh' ?_)
  · rw [← open_sum hL hh]
    exact Seam.ratio _ _ _ ((norm_nonneg _).trans hk) (link_band hL h h)
      (unwrap_band hL h) hh₁ hh₂ he
  · rw [← open_sum hL hh]
    exact Seam.ratio _ _ _ ((norm_nonneg _).trans hk) (unwrap_band hL h)
      (link_band hL h h) hh₂ hh₁ (fun i hi => (he i hi).symm)

theorem ring_square (hh : hᴴ = h) {K β : ℝ} (hk : ‖h‖ ≤ K) (X : ChainOp d (n+1)) :
    (gibbs (hamiltonian hL h) β (Xᴴ * X)).re ≤ Seam.factor K (β/2) ^ 4 *
      (gibbs (bondEnergy (openBond hh) (univ : Finset (Fin n))) β (Xᴴ * X)).re :=
  square_comparison (hamiltonian_star hL hh) (bondEnergy_herm _ _) (ring_order hL hh hk) X

end Kpz.Yangian.Periodic
