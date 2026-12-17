import Kpz.YangianBoundary.Rename
import Kpz.YangianEnergy.ExchangeSpin
import Kpz.ThermalState.Window

/-!
# Spectator spins in the magnetic background

The field state restricts exactly to a shorter interval. Consequently
padding a spectral row by idle spins has no effect on its pressure
relative to the field alone.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L M : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ)
    {p : Fin L}

lemma field_restrict (V : Rep G (Fin d)) (h : L ≤ M) (A : Obs d L) :
    gibbs (field v μ V M) 1 (padL d 0 M 0 L A) = gibbs (field v μ V L) 1 A := by
  let H := (-μ) • segmentSpin (L := M) (V.act v) 0 L
  let W := (-μ) • segmentSpin (L := M) (V.act v) L M
  have hH : Hᴴ = H := by
    simp only [H,segmentSpin,conjTranspose_smul,star_trivial,conjTranspose_sum,conjTranspose_loc,
      V.act_herm v]
  have hW : Wᴴ = W := by
    simp only [W,segmentSpin,conjTranspose_smul,star_trivial,conjTranspose_sum,conjTranspose_loc,
      V.act_herm v]
  have hp : 0 + L ≤ M := by omega
  have he : field v μ V M = H + W := by
    rw [field,← segment_full_charge,segmentSpin_split _ (Nat.zero_le L) h,smul_add]
  have hH' : H = padL d 0 M 0 L (field v μ V L) := by
    rw [field,← segment_full_charge,← Complex.coe_smul,map_smul,Complex.coe_smul,
      pad_segmentSpin _ hp le_rfl,zero_add,zero_add]
  rw [he,gibbs_sum_left hH hW ((segmentSpin_before _ _ _).real _)
    ((segmentSpin_after _ _ _).real _) ((pad_before _).weaken (by omega : 0+L ≤ L)),
    hH',pad_gibbs hp (field_herm ..)]

lemma system_pad (h : L ≤ M) (l : Word p) (x : Flows) :
    (system Q v μ (l.map (rename (Fin.castLEEmb h)))).value x =
      (system Q v μ l).value x := by
  have hu : 0+L ≤ M := by omega
  exact system_rename Q v μ _ (padStar hu 0)
    (fun i A => padL_loc hu 0 i _ (by simp) A) (field_restrict v μ V h) l x

def permutation (σ : Equiv.Perm (Fin L)) :
    ChainOp d L →⋆ₐ[ℂ] ChainOp d L :=
  (reindexStarAlgEquiv ℂ ℂ (permute d σ)).toStarAlgHom

omit [NeZero d] in
lemma field_permute (V : Rep G (Fin d)) (σ : Equiv.Perm (Fin L)) :
    permutation σ (field v μ V L) = field v μ V L := by
  have he (i : Fin L) : permutation σ (loc i (V.act v)) = loc (σ i) (V.act v) :=
    permute_loc σ _ _
  rw [field,charge,← Complex.coe_smul,map_smul,map_sum]
  simp only [he,Equiv.sum_comp σ (fun i => loc i (V.act v))]

lemma system_permute (σ : Equiv.Perm (Fin L)) (l : Word p) (x : Flows) :
    (system Q v μ (l.map (rename σ.toEmbedding))).value x = (system Q v μ l).value x := by
  refine system_rename Q v μ σ.toEmbedding (permutation σ) (fun i A => permute_loc σ i A) ?_ l x
  intro X
  have h := gibbs_change (permute d σ) (field v μ V L) X 1
  change gibbs (permutation σ (field v μ V L)) 1 (permutation σ X) = _ at h
  rwa [field_permute] at h

end Kpz.Yangian.BoundaryRow
