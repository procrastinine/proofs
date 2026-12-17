import Kpz.ThermalRegister.CutBoxPad

/-!
# Recovering the matrix on a shorter interval

An observable commuting with all matrix units on the discarded sites
has no trace-basis coefficients there. This determines the smaller
matrix and is inverse to padding on the local subspace.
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

variable [NeZero d] {m L o r : ℕ}

lemma trim_block (X : Obs d L)
    (h : ∀ i : Fin L, i.val < o ∨ o+m ≤ i.val → (siteMU i).Comm X) :
    padL d 0 L o m (toMat o m (emb 0 L X)) = X := by
  have hs : emb 0 L X ∈ HL (Iv o m) := by
    rw [mem_HL]
    intro w hw
    by_contra hz
    apply hw
    intro x hx
    have he : x ∈ Iv 0 L := by
      have hS : SuppIn (Iv 0 L) w := by
        by_contra h'
        exact hz (mem_HL.mp (emb_mem 0 X) w h')
      exact hS hx
    rw [Iv,Set.mem_ofPred_eq] at he ⊢
    by_contra ha
    let i : Fin L := ⟨x.toNat,by omega⟩
    have hi : x = (i.val : ℤ) := by dsimp [i]; omega
    have hc := h i (by omega)
    have hp := emb_ptr 0 i X
    rw [(siteMU i).ptr_of_comm hc,zero_add] at hp
    have hM : emb 0 L X ∈ HL {y | y ≠ i.val} := hp.symm ▸ EL_mem _ _
    have hS : SuppIn {y | y ≠ i.val} w := by
      by_contra h'
      exact hz (mem_HL.mp hM w h')
    exact hS hx hi
  rw [padL_apply,zero_add,emb_toMat,EL_of_mem hs,toMat_emb]

def trim (o m : ℕ) (X : Joint α d L) : Joint α d m :=
  Matrix.of fun p q => toMat o m (emb 0 L (block p.1 q.1 X)) p.2 q.2

lemma pad_trim (X : Joint α d (L+1))
    (h : ∀ i : Fin (L+1), i.val < o ∨ o+m ≤ i.val → (SU α i).Comm X) :
    pad (L+1) o (trim o m X) = X := by
  refine ext_blocks fun i j => ?_
  exact trim_block (o:=o) (m:=m) (block i j X) (fun k hk => site_block (h k hk) i j)

def boxTrim (m n : ℕ) (X : Joint α d (edges n+1)) : Joint α d (edges m+1) :=
  trim (n-m) (edges m+1) X

lemma boxPad_trim {X : Joint α d (edges n+1)} (hrm : r ≤ m) (hmn : m ≤ n)
    (hx : Middle n r X) : boxPad m n (boxTrim m n X) = X := by
  refine pad_trim X (fun i hi => ?_)
  rcases hi with hl|hr
  · exact hx false i (by simp; omega)
  · exact hx true i (by simp; unfold edges at hr; omega)

lemma boxTrim_middle {X : Joint α d (edges n+1)} (hrm : r ≤ m) (hmn : m ≤ n)
    (hx : Middle n r X) : Middle m r (boxTrim m n X) := by
  rw [← boxPad_middle hmn,boxPad_trim hrm hmn hx]
  exact hx

lemma Middle.compress {X : Joint α d (edges n+1)} (hrm : r ≤ m) (hmn : m ≤ n)
    (hx : Middle n r X) :
    ∃ Y : Joint α d (edges m+1), Middle m r Y ∧ boxPad m n Y = X :=
  ⟨boxTrim m n X,boxTrim_middle hrm hmn hx,boxPad_trim hrm hmn hx⟩

end Auxiliary
end Kpz.ThermalTransport
