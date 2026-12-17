import Kpz.ThermalRegister.CutBall
import Kpz.ThermalRegister.CutProduct

/-!
# Two-site form of a cut Hamiltonian

Subtracting the two free halves leaves the endpoint and one transformed
bond. Only the gate at the last site of the left half acts on that bond.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

variable [NeZero d] (η : Bond d)

def bridgeBond (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) :=
  siteHom α _ (η.bondF 0 (edges n+1) (0+((n+1:ℕ) : ℤ)))

lemma bridgeBond_norm (n : ℕ) : ‖bridgeBond η α n‖ ≤ ‖η.h‖ :=
  (norm_siteHom _ _).trans (norm_bond _ _ _ _)

lemma free_split (n : ℕ) :
    free η α (edges n) = splitFree η α n + bridgeBond η α n := by
  rw [free,splitFree_erase,bridgeBond,← map_add,HZ_bonds,bondEnergy,zero_add]
  exact congrArg (siteHom α _) (sum_erase_add _ _ (mem_univ (middleBond n))).symm

lemma bridgeBond_middle (n : ℕ) : Middle n 1 (bridgeBond η α n) := by
  apply Middle.of_offset
  intro j hj
  have he : j.val ≠ n+1 ∧ j.val ≠ n+1+1 := by simp [offset,centreSite] at hj; omega
  intro u v
  rw [bridgeBond,SU_E,← map_mul,← map_mul]
  exact congrArg (siteHom α _) (η.comm_bondF 0 _ j (by omega) (by omega) u v)

lemma bridge_turn (R : Gate α d) (n : ℕ) :
    turnBy (R.Uk (n+2)) (bridgeBond η α n) =
      turnBy (R.Rg (centreSite n)) (bridgeBond η α n) := by
  have hc : Commute (bridgeBond η α n) (R.Uk (n+1)) :=
    (R.commute_Uk _ (fun i hi => R.comm_bond_Rg η 0 (n+1) i (by omega) (by omega))).1
  rw [R.Uk_succ (show n+1 < edges n+1 by unfold edges; omega),
    ← turnBy_comp,turnBy_move (R.Uk_unitary _).2 hc.symm]
  rfl

omit [NeZero d] in
lemma thA_centre_middle (X : PairM α (Fin d)) (n : ℕ) :
    Middle n 1 (thA (centreSite n) X) := by
  apply Middle.of_offset
  intro j hj
  have he : j ≠ centreSite n := by
    intro h
    rw [h] at hj
    simp [offset] at hj
  exact SU_comm_of fun a b => commute_siteHom_thA (fun _ _ => loc_comm he _ _) X

lemma padHalf_near (n : ℕ) (X : PairM α (Fin d)) :
    padHalf false n (thA (endSite true _) X) = thA (centreSite n) X := by
  have he {l : ℕ} (i : Fin l) (a c : α) : block a c (thA i X) = loc i (block a c X) := rfl
  refine ext_blocks fun a c => ?_
  rw [padHalf_apply,block_pad,he,he,padL_loc (halfFits false n) 0 _ (centreSite n) ?_]
  simp [halfStart,halfEdges,endSite,centreSite]

end Auxiliary

namespace Train

variable [NeZero d] {η : Bond d} {T : Train η R} (h : T.FixedEnds)

lemma FixedEnds.near_middle (h : T.FixedEnds) (n : ℕ) : Middle n 1 (T.nearTerm false n) := by
  obtain ⟨X,hX⟩ := h
  rw [nearTerm,hX]
  change Middle n 1 (padHalf false n (thA (endSite true _) (X true)))
  rw [padHalf_near]
  exact thA_centre_middle _ _

lemma near_norm (T : Train η R) (b : Bool) (n : ℕ) : ‖T.nearTerm b n‖ ≤ T.B :=
  (NonUnitalStarAlgHom.norm_apply_le _ _).trans (T.local_term _ _).bound

variable [Nonempty α]

lemma FixedEnds.centre_eq (h : T.FixedEnds) (n : ℕ) :
    T.centre n = splitFree η α n + T.nearTerm false n +
      turnBy (R.Rg (centreSite n)) (bridgeBond η α n) := by
  have hs := h.split_slide false n
  change turnBy (R.Uk (n+2))ᴴ _ = _ at hs
  rw [centre,cut,free_split,add_right_comm,turnBy_add,bridge_turn,← hs,
    turnBy_restore (R.Uk_unitary _).2]

lemma FixedEnds.centre_support (h : T.FixedEnds) (n : ℕ) :
    Middle n 1 (T.centre n - free η α (edges n)) ∧
    ‖T.centre n - free η α (edges n)‖ ≤ T.B + 2 * ‖η.h‖ := by
  rw [h.centre_eq,free_split,add_assoc,add_sub_add_left_eq_sub]
  have hg := thA_centre_middle R.R n
  have hx := bridgeBond_middle (α:=α) η n
  constructor
  · exact ((h.near_middle n).add ((hg.mul hx).mul hg.adjoint)).sub hx
  · have he := (turnBy_norm (R.Rg_unitary (centreSite n)).1 (bridgeBond η α n)).trans
      (bridgeBond_norm _ _)
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (T.near_norm false n) he)) (bridgeBond_norm _ _)).trans ?_)
    linarith

end Train
end Kpz.ThermalTransport
