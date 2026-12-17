import Kpz.ThermalCurrent.VertexLaurentEntry

/-!
# Exchanging two blocks in the tracial average
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot T α)} {i j r : Slot T α}

variable [NeZero d]

namespace Network

variable (W : Network T)


variable {P J K : List (Slot T α)} {Y : PairM α (Cfg d m)}

lemma descFactor_cons (i : Slot T α) (m : ℕ) (A B : List (Slot T α)) :
    W.descFactor m A (i::B) = W.entry m i A * W.descFactor m A B := by
  rw [descFactor,List.map_cons,List.prod_cons]
  rfl

lemma active_swap (hs : Separated (P++B++(A++J++K)))
    (hl : ∀ i ∈ B, Higher A i.level) (hu : ∀ j ∈ J, Lower A j.level)
    (hy : ∀ i ∈ B, i.Idle Y) (hk : ∀ j ∈ K, j.Idle Y) :
    turnBy (W.descFactor m (A++J++K) B)ᴴ (turnBy (W.ascFactor m (P++A) J K)ᴴ Y) =
      turnBy (W.ascFactor m (P++B++A) J K)ᴴ (turnBy (W.descFactor m A B)ᴴ Y) := by
  induction B generalizing P Y with
  | nil => simp [descFactor,turnBy]
  | cons i B ih =>
    have hs' : Separated (P++[i]++B++(A++J++K)) := by
      simpa only [List.append_assoc,List.singleton_append] using hs
    obtain ⟨hP,hQ,hpq⟩ := separated_iff.mp hs
    obtain ⟨hp,hC,hpc⟩ := separated_iff.mp hP
    obtain ⟨hi,_⟩ := List.pairwise_cons.mp hC
    have hU := hpq.split.2 i (by simp)
    have ht : i.Away (P++A++J++K) := by
      rw [List.append_assoc,List.append_assoc,←List.append_assoc A]
      exact (hpc.symm i (by simp)).append hU
    have hv : Separated (P++A++J++K) := by
      rw [List.append_assoc,List.append_assoc,←List.append_assoc A]
      exact separated_iff.mpr ⟨hp,hQ,hpq.split.1⟩
    have hh := W.entry_turn hv ht (hl i (by simp)) hu (hy i (by simp)) hk
    have h₁ : ∀ j ∈ B, j.Idle (turnBy (W.entry m i A)ᴴ Y) := by
      intro j hj
      have hd := hpq.split.2 j (List.mem_cons_of_mem _ hj)
      exact (W.entry_idle m hd.split.1.split.1 (hi j hj).symm).adj.turn
        (hy j (List.mem_cons_of_mem _ hj))
    have h₂ : ∀ j ∈ K, j.Idle (turnBy (W.entry m i A)ᴴ Y) := by
      intro j hj
      have hd := (separated_iff.mp hQ).2.2.split.1.symm j hj
      exact (W.entry_idle m hd (hU.split.2 j hj).symm).adj.turn (hk j hj)
    have he := ih hs' (fun j hj => hl j (List.mem_cons_of_mem _ hj)) h₁ h₂
    rw [descFactor_cons,descFactor_cons,conjTranspose_mul,conjTranspose_mul,
      ←turnBy_comp,←turnBy_comp,hh]
    simpa only [List.append_assoc,List.singleton_append] using he

lemma idle_swap (hs : Separated (P++A++J++K))
    (hp : ∀ i ∈ P, i.Idle Y) (hj : ∀ j ∈ J, j.Idle Y) :
    turnBy (W.ascFactor m (P++A) J K)ᴴ Y = turnBy (W.ascFactor m A J K)ᴴ Y := by
  obtain ⟨ha,hJ,hc⟩ := separated_iff.mp (separated_iff.mp hs).1
  have hh := W.bridge_split (separated_iff.mp ha).2.2 hc.split.1.symm hc.split.2.symm hJ
  have hu : IsUnitary (auxHom α (Cfg d m) (W.bridge P J)) :=
    (W.bridge_unit hc.split.1.symm).map (auxStar _ _)
  have he := hu.adj.commute_turn (hu.commute_adjoint (W.bridge_idle hp hj))
  rw [ascFactor,hh,map_mul,mul_assoc,conjTranspose_mul,←turnBy_comp,he]
  rfl

lemma block_swap (hs : Separated (P++B++(A++J++K)))
    (hl : ∀ i ∈ B, Higher A i.level) (hu : ∀ j ∈ J, Lower A j.level)
    (hy : Supported A Y) :
    turnBy (W.descFactor m (A++J++K) B)ᴴ (turnBy (W.ascFactor m A J K)ᴴ Y) =
      turnBy (W.ascFactor m (P++B++A) J K)ᴴ (turnBy (W.descFactor m A B)ᴴ Y) := by
  obtain ⟨hP,hQ,hpq⟩ := separated_iff.mp hs
  obtain ⟨hJ,_,hj⟩ := separated_iff.mp hQ
  obtain ⟨ha,_,hc⟩ := separated_iff.mp hJ
  have hf : Separated (P++A++J++K) := by
    rw [List.append_assoc,List.append_assoc,←List.append_assoc A]
    exact separated_iff.mpr ⟨(separated_iff.mp hP).1,hQ,hpq.split.1⟩
  have hg := hpq.symm.split.1.split.1.symm.split
  rw [← W.idle_swap hf (fun i hi => hy.idle ha (hg.1 i hi))
    (fun i hi => hy.idle ha (hc.symm i hi))]
  exact W.active_swap hs hl hu (fun i hi => hy.idle ha (hg.2 i hi))
    (fun i hi => hy.idle ha (hj.split.1.symm i hi))

end Network
end Laurent
end Kpz.ThermalCurrent
