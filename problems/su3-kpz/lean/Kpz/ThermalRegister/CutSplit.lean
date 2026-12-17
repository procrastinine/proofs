import Kpz.ThermalRegister.CutFixed
import Kpz.ThermalRegister.CutSides
import Kpz.ThermalTransport.SweepBlock

/-!
# The two free half intervals of a cut box

Removing the middle bond leaves two open chains. The right chain has
one fewer site in the box convention for the current.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

def halfEdges (b : Bool) (n : ℕ) := if b then n else n+1

def halfStart (b : Bool) (n : ℕ) := if b then n+2 else 0

lemma halfFits (b : Bool) (n : ℕ) :
    halfStart b n + (halfEdges b n + 1) ≤ edges n + 1 := by
  cases b <;> simp [halfStart,halfEdges,edges]; omega

variable [NeZero d]

def padHalf (b : Bool) (n : ℕ) :
    Joint α d (halfEdges b n+1) →⋆ₐ[ℂ] Joint α d (edges n+1) where
  toFun := pad (edges n+1) (halfStart b n)
  map_zero' := map_zero _
  map_one' := pad_one
  map_add' := map_add _
  map_mul' X Y := pad_mul X Y (halfFits b n)
  map_star' X := pad_star X
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one,map_smul,pad_one,
    Algebra.algebraMap_eq_smul_one]

lemma padHalf_apply (b : Bool) (n : ℕ) (A : Joint α d (halfEdges b n+1)) :
    padHalf b n A = pad (edges n+1) (halfStart b n) A := rfl

def splitFree (η : Bond d) (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) :
    Joint α d (edges n+1) :=
  padHalf false n (free η α _) + padHalf true n (free η α _)

lemma padHalf_free (η : Bond d) (b : Bool) (n : ℕ) :
    padHalf b n (free η α _) = siteHom α _
      (padL d 0 (edges n+1) (halfStart b n) (halfEdges b n+1) (η.HZ 0 (halfEdges b n+1))) :=
  pad_site _

lemma eA2_splitFree (γ : Type) [Fintype γ] [DecidableEq γ] (η : Bond d) (n : ℕ) :
    eA2 γ (splitFree η α n) = splitFree η (α × γ) n := by
  simp only [splitFree,padHalf_free,map_add,eA2_site]

lemma eB2_splitFree (α : Type) [Fintype α] [DecidableEq α] (η : Bond d) (n : ℕ) :
    eB2 α (splitFree η γ n) = splitFree η (α × γ) n := by
  simp only [splitFree,padHalf_free,map_add,eB2_site]

lemma padHalf_end (b : Bool) (n : ℕ) (X : PairM α (Fin d)) :
    padHalf b n (thA (endSite b _) X) = thA (endSite b (edges n)) X := by
  have he {l : ℕ} (i : Fin l) (a c : α) : block a c (thA i X) = loc i (block a c X) := rfl
  refine ext_blocks fun a c => ?_
  rw [padHalf_apply,block_pad,he,he,padL_loc (halfFits b n) 0 _ (endSite b (edges n)) ?_]
  cases b <;> simp [halfStart,halfEdges,endSite,edges]; omega

lemma padHalf_outward [Nonempty α] (R : Gate α d) (b : Bool) (n : ℕ) :
    padHalf b n (if b then R.Ug else R.Ugᴴ) =
      (outward R b (n+2) : Joint α d (edges n+1)) := by
  cases b
  · change pad _ 0 (R.Ug (r:=n+2))ᴴ = (R.Uk _)ᴴ
    rw [pad_star,pad_prefix R (by unfold edges; omega)]
  · change pad _ (n+2) (R.Ug (r:=n+1)) = R.Pk _ (edges n+1-(n+2))
    rw [pad_full R (by unfold edges; omega),
        show edges n + 1 - (n+2) = n+1 from by unfold edges; omega]


omit [NeZero d] in
lemma commutes_site_blocks {X : Joint α d n} {Y : Obs d n} :
    Commute X (siteHom α _ Y) ↔ ∀ i j, Commute (block i j X) Y := by
  have he (i j : α) : block i j (X * siteHom α _ Y) = block i j X * Y := by
    simp [block_mul,block_site,Matrix.one_apply,ite_smul]
  have hf (i j : α) : block i j (siteHom α _ Y * X) = Y * block i j X := by
    simp [block_mul,block_site,Matrix.one_apply,ite_smul]
  exact ⟨fun h i j => (he i j).symm.trans ((congrArg (block i j) h.eq).trans (hf i j)),
    fun h => ext_blocks fun i j => (he i j).trans ((h i j).eq.trans (hf i j).symm)⟩

lemma padHalf_half (b : Bool) (n : ℕ) (A : Joint α d (halfEdges b n+1)) :
    Half b (n+2) (padHalf b n A) := by
  intro i hi u v
  rw [SU_E]
  refine (commutes_site_blocks.mpr ?_).eq
  intro a c
  rw [padHalf_apply,block_pad]
  cases b
  · exact pad_before _ i (by simp [halfStart,halfEdges] at hi ⊢; omega) u v
  · exact pad_after _ i (by simpa [halfStart] using hi) u v

lemma padHalf_other (η : Bond d) (b : Bool) (n : ℕ) (A : Joint α d (halfEdges b n+1)) :
    Commute (padHalf b n A) (padHalf (!b) n (free η α _)) := by
  rw [padHalf_free,commutes_site_blocks]
  intro a c
  rw [padHalf_apply,block_pad]
  cases b
  · exact commute_separate (p:=n+2) ((pad_before _).mono (by intro i hi; simp [halfStart,halfEdges]; omega))
      (pad_after _)
  · exact (commute_separate (p:=n+2) ((pad_before _).mono (by intro i hi; simp [halfStart,halfEdges]; omega))
      (pad_after _)).symm

end Auxiliary
end Kpz.ThermalTransport
