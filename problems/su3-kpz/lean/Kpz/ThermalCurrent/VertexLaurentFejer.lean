import Kpz.ThermalCurrent.VertexLaurentPush

/-!
# A complete Fejér mean in a common finite-cut space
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


open Kpz.ThermalState
open Filter Topology

variable [Nonempty α] {l J K : ℕ}

lemma split_layout (ha : Separated A)
    (hp : Separated (columns (T.rows Q) s n)) (hb : Separated (columns (T.rows Q) s K)) (hn : n ≤ K) :
    Nonempty (Layout A (columns (T.rows Q) s n) (columns (T.rows Q) s (K-n)) (columns (T.rows Q) s K)) := by
  have hh := split_columns hb (columns_level (T.rows Q) s K)
    (show n ≤ (columns (T.rows Q) s K).length by rwa [columns_length])
  rw [columns_length] at hh
  obtain ⟨f,g,hc,hd,ht⟩ := hh
  exact ⟨⟨f,g,hc,by rw [←ht,←hd,List.take_append_drop],ha,hp⟩⟩

abbrev single (W : Network (T.rows Q)) (s m : ℕ) [NeZero m] :=
  cellGate (((T.rows Q).register s).gate (W.u*s)) m

variable {b w D M E τ C H ε : ℝ} {X : CutSeries α (d^m)}
    {G' : GibbsLimit η b} {x : G'.form.H} {F : G'.form.H →L[ℂ] G'.form.H}
    {Y : Joint α d (m*2)} {U₀ : Train η (W.single s m)}

lemma single_insert
    (hA : W.Coherent A c U) (h₀ : W.Coherent [bare (T.rows Q) s] c U₀)
    (ha : U.Corrected b X l w J M D E)
    (hi : U.Image G' X (rawCut R Y) x l D)
    (g : Train.WaveReady η b H C l J M D τ)
    (he : U₀.B ≤ ε) (hc : EntryControl (W.single s m) ε) (hb : U.B + K*ε ≤ H)
    (hp : U₀.Compresses G' F) (n : ℕ) (hn : n < K) :
    ∃ X' : CutSeries (α × Regs ((T.rows Q).Carrier s) K) (d^m),
    (U.combine (U₀.stackTrain K)).Image G' X' (rawCut (R.stack ((W.single s m).pow K))
      (W.descTerm (A.map (Slot.map (auxStar α _))) ((columns (T.rows Q) s K).map (Slot.map (siteStar α _)))
        (extendStar _ (auxStar α _) Y) n)) ((F^n) x) l D ∧
    (U.combine (U₀.stackTrain K)).Corrected b X' l w J M D
      (E + Train.slicePrice η b H C l M D τ (K*ε) + Train.slicePrice η b H C l M D τ (K*ε)) := by
  obtain ⟨L⟩ := split_layout hA.split (h₀.stackTrain n).split (h₀.stackTrain K).split hn.le
  refine ⟨_,?_,L.push_corrected W hA h₀ ha g hn.le he hc hb⟩
  have hw := L.push_image W hA (h₀.stackTrain n) (h₀.stackTrain (K-n))
    (hA.combine (h₀.stackTrain K)) (Sweeps.pow W s n) (hp.stackTrain n) hi
  rwa [columns_length] at hw

lemma stack_insert
    (hA : W.Coherent A c U) (h₀ : W.Coherent [bare (T.rows Q) s] c U₀)
    (ha : U.Corrected b X l w J M D E)
    (hi : U.Image G' X (rawCut R Y) x l D)
    (g : Train.WaveReady η b H C l J M D τ)
    (he : U₀.B ≤ ε) (hc : EntryControl (W.single s m) ε) (hb : U.B + K*ε ≤ H)
    (hp : U₀.Compresses G' F) (hK : 0 < K) :
    ∃ X' : CutSeries (α × Regs ((T.rows Q).Carrier s) K) (d^m),
    (U.combine (U₀.stackTrain K)).Image G' X' (rawCut (R.stack ((W.single s m).pow K))
      (W.desc (A.map (Slot.map (auxStar α _))) ((columns (T.rows Q) s K).map (Slot.map (siteStar α _)))
        (extendStar _ (auxStar α _) Y))) (fejer F K x) l D ∧
    (U.combine (U₀.stackTrain K)).Corrected b X' l w J M D
      (E + Train.slicePrice η b H C l M D τ (K*ε) + Train.slicePrice η b H C l M D τ (K*ε)) := by
  choose! X' hx hg using single_insert hA h₀ ha hi g he hc hb hp
  refine ⟨avgCut K X',?_,Train.Corrected.average hK hg⟩
  have hh := Train.Image.average hK hx
  rw [bare_avg] at hh
  rw [desc,List.length_map,columns_length,fejer,smul_apply,sum_apply]
  exact hh

end Network
end Laurent
end Kpz.ThermalCurrent
