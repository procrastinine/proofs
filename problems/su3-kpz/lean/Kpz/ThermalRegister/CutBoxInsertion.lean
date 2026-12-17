import Kpz.ThermalRegister.CutBoxNorm
import Kpz.ThermalRegister.CutModular

/-!
# Consistency of the finite insertion on nested boxes

The truncated insertion relative to the full free chain depends only
on the central interval. In particular, changing the outer margins
amounts to ordinary padding, with the same spin and register bases.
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

variable [NeZero d] (η : Bond d) {m r : ℕ}

lemma central_energy (hr : r ≤ n+1) :
    nearH η (centreSite n) r = padL d 0 (edges n+1) (n+1-r) (2*r+1)
      (η.HZ 0 (2*r+1)) := by
  rw [pad_energy η (by unfold edges; omega),nearH]
  congr 1
  ext i
  simp [untilSite,fromSite,centreSite]
  omega

lemma boxPad_energy (hm : m ≤ n) (hr : r ≤ m+1) :
    padL d 0 (edges n+1) (n-m) (edges m+1) (nearH η (centreSite m) r) =
      nearH η (centreSite n) r := by
  rw [central_energy η hr,central_energy η (by omega),pad_nested (boxFits hm)
    (by unfold edges; omega),show n-m+(m+1-r)=n+1-r by omega]

lemma boxPad_centre (hm : m ≤ n) (A : PairM α (Fin d)) :
    boxPad m n (thA (centreSite m) A) = thA (centreSite n) A := by
  have he {l : ℕ} (i : Fin l) (a c : α) : block a c (thA i A) = loc i (block a c A) := rfl
  refine ext_blocks fun a c => ?_
  rw [boxPad,block_pad,he,he,padL_loc (boxFits hm) 0 _ (centreSite n) ?_]
  simp [centreSite]
  omega

lemma boxPad_bridge (hm : m ≤ n) :
    boxPad m n (bridgeBond η α m) = bridgeBond η α n := by
  have he := pad_bond η (boxFits hm) (middleBond m)
  simp only [middleBond,← Nat.cast_add,show n-m+(m+1)=n+1 by omega] at he
  rw [bridgeBond,bridgeBond,boxPad,pad_site,zero_add,zero_add,he]

lemma boxPad_patch (hm : m ≤ n) (hr : r ≤ m+1) (A : Joint α d (edges m+1)) :
    boxPad m n (patch η (centreSite m) A r) = patch η (centreSite n) (boxPad m n A) r := by
  rw [patch,patch,boxPad,map_add,pad_site,boxPad_energy η hm hr]

lemma boxPad_weight (hm : m ≤ n) (A : Joint α d (edges m+1)) (β : ℝ) :
    boxPad m n (weight A β) = weight (boxPad m n A) β :=
  (weight_hom (boxStar hm).toAlgHom _ _).symm

end Auxiliary

namespace Train

variable [NeZero d] {η : Bond d} (T : Train η R) (β : ℝ)
  {m r : ℕ}

def boundary (n : ℕ) := T.centre n - free η α (edges n)

def boxInsertion (n r : ℕ) := ratio η (centreSite n) (T.boundary n) 0 β r

lemma boxInsertion_full (n : ℕ) :
    T.boxInsertion β n (edges n) =
      weight (T.centre n) β * weight (free η α (edges n)) (-β) := by
  rw [boxInsertion,boundary,ratio,patch_full,patch_full,add_zero]
  change weight (free η α (edges n) + (T.centre n - free η α (edges n))) β * _ = _
  rw [add_sub_cancel]
  rfl

lemma FixedEnds.boxPad_near {T : Train η R} (h : T.FixedEnds) (hm : m ≤ n) :
    boxPad m n (T.nearTerm false m) = T.nearTerm false n := by
  obtain ⟨X,hX⟩ := h
  rw [nearTerm,nearTerm,hX,hX]
  change boxPad m n (padHalf false m (thA (endSite true _) (X true))) =
    padHalf false n (thA (endSite true _) (X true))
  rw [padHalf_near,padHalf_near,boxPad_centre hm]

variable [Nonempty α]

lemma FixedEnds.boxPad_boundary {T : Train η R} (h : T.FixedEnds) (hm : m ≤ n) :
    boxPad m n (T.boundary m) = T.boundary n := by
  rw [boundary,boundary,h.centre_eq,h.centre_eq,free_split,free_split,
      add_assoc (splitFree η α m),add_assoc (splitFree η α n),
      add_sub_add_left_eq_sub,add_sub_add_left_eq_sub,map_sub,map_add,
      h.boxPad_near hm,turnBy,boxPad_mul hm,boxPad_mul hm,boxPad_star,
      Gate.Rg,boxPad_centre hm,boxPad_bridge η hm]
  rfl

lemma FixedEnds.boxPad_insertion {T : Train η R} (h : T.FixedEnds)
    (hm : m ≤ n) (hr : r ≤ m+1) :
    boxPad m n (T.boxInsertion β m r) = T.boxInsertion β n r := by
  rw [boxInsertion,boxInsertion,ratio,ratio,boxPad_mul hm,boxPad_weight hm,
    boxPad_weight hm,boxPad_patch η hm hr,boxPad_patch η hm hr,
    h.boxPad_boundary hm,map_zero]

end Train
end Kpz.ThermalTransport
