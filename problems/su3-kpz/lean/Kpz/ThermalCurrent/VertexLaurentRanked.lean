import Kpz.ThermalCurrent.VertexLaurentWaveRange

/-!
# How the gate list changes after a complete stack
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

variable [NeZero d] {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot (T.rows Q) α)} {i j r : Slot (T.rows Q) α}


namespace Network

variable {W : Network (T.rows Q)}

open Dressing Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport Kpz.Setting

variable {c : Flows} [NeZero m] {η : Bond (d^m)} {R : Gate α (d^m)} {S : Gate β (d^m)}
    {U : Train η R} {U₁ : Train η S}


open Powers

variable {a M i r K : ℕ} {L : List (List (Slot (T.rows Q) α))}

def addColumns (L : List (List (Slot (T.rows Q) α))) (s K : ℕ) :
    List (List (Slot (T.rows Q) (α × Regs ((T.rows Q).Carrier s) K))) :=
  (columns (T.rows Q) s K).map (Slot.map (siteStar α _)) ::
    L.map (List.map (Slot.map (auxStar α _)))

lemma addColumns_length (L : List (List (Slot (T.rows Q) α))) (s K : ℕ) :
    (addColumns L s K).length = L.length+1 := by
  rw [addColumns,List.length_cons,List.length_map]

lemma addColumns_flatten (L : List (List (Slot (T.rows Q) α))) (s K : ℕ) :
    (addColumns L s K).flatten =
      (columns (T.rows Q) s K).map (Slot.map (siteStar α _)) ++
        L.flatten.map (Slot.map (auxStar α _)) := by
  rw [addColumns,List.flatten_cons,List.map_flatten]

lemma raw_addColumns (W : Network (T.rows Q)) (Y : Mat (Cfg d m)) (L : List (List (Slot (T.rows Q) α))) (s K : ℕ) :
    W.raw Y (addColumns L s K) =
      W.desc (L.flatten.map (Slot.map (auxStar α _)))
        ((columns (T.rows Q) s K).map (Slot.map (siteStar α _))) (extendStar _ (auxStar α _) (W.raw Y L)) := by
  rw [addColumns,raw,raw_map,List.map_flatten]

variable [Nonempty α] {U₀ : Train η (W.single s m)}

lemma Coherent.addColumns (ha : W.Coherent L.flatten c U) (h₀ : W.Coherent [bare (T.rows Q) s] c U₀)
    (K : ℕ) :
    W.Coherent (Network.addColumns L s K).flatten c (U.combine (U₀.stackTrain K)) := by
  rw [addColumns_flatten]
  exact ha.combine (h₀.stackTrain K)

structure Ranked (a M i r : ℕ) (L : List (List (Slot (T.rows Q) α))) : Prop where
  schedule : Schedule (spacing a r) (copies a r) L
  length : L.length = i
  higher : i < M → ∀ x ∈ L.flatten, spacing a r * levelAt a M i r ≤ x.level

lemma Ranked.empty (a M r : ℕ) : Ranked a M 0 r ([] : List (List (Slot (T.rows Q) α))) :=
  ⟨⟨List.Pairwise.nil,by simp,by simp,List.Pairwise.nil⟩,rfl,by simp⟩

lemma Ranked.prepend (ha : Ranked a M i r L) (hr : 1 < r) (hi : i < M)
    (he : s = levelAt a M i r) (hk : K = copies a r)
    (hs : Separated (addColumns L s K).flatten) :
    Ranked a M (i+1) r (addColumns L s K) := by
  let g := siteStar α (Regs ((T.rows Q).Carrier s) K)
  have hl : AtLevel ((columns (T.rows Q) s K).map (Slot.map g)) s := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact columns_level (T.rows Q) s K j hj
  have hg : spacing a r * s ≤ spacing a r * levelAt a M i r := by rw [he]
  have ht : 1 ≤ s := by rw [he]; exact hr.le.trans (levelAt_ge _ _ _ hr)
  refine ⟨⟨hs,?_,?_,?_⟩,by rw [addColumns_length,ha.length],?_⟩
  · intro B hB
    rcases List.mem_cons.mp hB with rfl|h
    · rwa [List.length_map,columns_length]
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp h
    rw [List.length_map,ha.schedule.width A hA]
  · intro B hB
    rcases List.mem_cons.mp hB with rfl|h
    · exact ⟨s,ht,hl⟩
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp h
    obtain ⟨t,hp,ht⟩ := ha.schedule.single A hA
    refine ⟨t,hp,?_⟩
    intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
    exact ht j hj
  · refine List.pairwise_cons.mpr ⟨?_,List.pairwise_map.mpr ?_⟩
    · intro B hB x hx y hy
      obtain ⟨B,hB',rfl⟩ := List.mem_map.mp hB
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      rw [hl x hx]
      exact hg.trans (ha.higher hi j (List.mem_flatten.mpr ⟨B,hB',hj⟩))
    refine ha.schedule.growth.imp ?_
    intro x y hxy i hi j hj
    obtain ⟨i,hi',rfl⟩ := List.mem_map.mp hi
    obtain ⟨j,hj',rfl⟩ := List.mem_map.mp hj
    exact hxy i hi' j hj'
  intro hi' x hx
  rw [levelAt_ratio a r hi',←he]
  rw [addColumns_flatten] at hx
  rcases List.mem_append.mp hx with hm|hm
  · exact (hl x hm).ge
  obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hm
  exact (Nat.le_mul_of_pos_left _ (show 0 < spacing a r from (spacing_gt a hr).le)).trans
    (hg.trans (ha.higher hi x hx'))

end Network
end Laurent
end Kpz.ThermalCurrent
