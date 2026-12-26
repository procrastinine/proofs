import Kpz.ThermalCurrent.VertexLaurentFace
import Kpz.ThermalCurrent.VertexShiftReinsert

/-!
# Two-ended insertion of a stack, including the physical compression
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

variable {P : List (Slot (T.rows Q) β)} {D' : List (Slot (T.rows Q) γ)} {B' : List (Slot (T.rows Q) δ)}
    [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]

namespace Layout

variable (L : Layout A P D' B') (W : Network (T.rows Q))
    {Z : Gate γ (d^m)} {U₂ : Train η Z}


variable {b w D M E τ C H ε : ℝ} {X : CutSeries α (d^m)}
    {G' : GibbsLimit η b} {x : G'.form.H} {F : G'.form.H →L[ℂ] G'.form.H}
    {l J K : ℕ} {Y : Joint α d (m*2)}

lemma push_image {S' : Gate (α × δ) (d^m)} {U' : Train η S'}
    (hA : W.Coherent A c U) (hP : W.Coherent P c U₁)
    (hD : W.Coherent D' c U₂)
    (hU : W.Coherent (B'.map (Slot.map (siteStar α δ)) ++
      A.map (Slot.map (auxStar α δ))) c U')
    (hs : W.Sweeps P S) (hp : U₁.Compresses G' F)
    (ha : U.Image G' X (rawCut R Y) x l D) :
    U'.Image G' (L.push W S Z X) (rawCut S'
      (W.descTerm (A.map (Slot.map (auxStar α δ))) (B'.map (Slot.map (siteStar α δ)))
        (extendStar _ (auxStar α δ) Y) P.length)) (F x) l D := by
  have he := (L.coherent W hA hP hD).unique hU
  have hw : (L.train W U U₁ U₂).Concordant U' := ⟨he.1,fun n => he.2 _ _⟩
  have hy := rawCut_local R Y
  have hs' := (ha.right hA.fixed hy hp).lift (L.sort W)
  have hl := (hs'.left ((hP.fixed.combine hA.fixed).lift _)
      ((hy.right S).lift _) U₂).lift L.place
  have hi : (L.train W U U₁ U₂).Image G' (L.push W S Z X)
      (L.push W S Z (rawCut R Y)) (F x) l D :=
    by
      unfold train inserted push put
      simp only [StarAlgHom.comp_apply]
      exact hl
  have hh := hi.agree hw
  rwa [L.push_bare W R Z hs Y,hw.gate] at hh

variable {S₀ : Gate ((T.rows Q).Carrier s) (d^m)} {U₀ : Train η S₀}

lemma push_corrected
    (L : Layout A (columns (T.rows Q) s n) (columns (T.rows Q) s (K-n)) (columns (T.rows Q) s K))
    (hA : W.Coherent A c U) (h₀ : W.Coherent [bare (T.rows Q) s] c U₀)
    (ha : U.Corrected b X l w J M D E)
    (g : Train.WaveReady η b H C l J M D τ)
    (hn : n ≤ K) (he : U₀.B ≤ ε) (hc : EntryControl S₀ ε) (hb : U.B + K*ε ≤ H) :
    (U.combine (U₀.stackTrain K)).Corrected b
      (L.push W (S₀.pow n) (S₀.pow (K-n)) X) l w J M D
      (E + Train.slicePrice η b H C l M D τ (K*ε) + Train.slicePrice η b H C l M D τ (K*ε)) := by
  have he' := (U₀.local_term 0 true).nonneg.trans he
  have hn' : (n:ℝ) * ε ≤ K * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) he'
  have hr := (ha.right hA.fixed h₀.fixed he hn'
    ((add_le_add_right hn' _).trans hb) hc g).lift g.dual (L.sort W)
  have hl : ((U₀.stackTrain n).combine U).B + (↑(K-n):ℝ) * ε ≤ H := by
    change (U₀.stackTrain n).B + U.B + _ ≤ H
    rw [Train.stackTrain_cost,Nat.cast_sub hn]
    linarith [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg n)]
  have hn'' : (↑(K-n):ℝ)*ε ≤ K*ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le K n) he'
  have ht := (hr.left (((h₀.fixed.stackTrain n).combine hA.fixed).lift _)
    h₀.fixed he hn'' hl hc g).lift g.dual L.place
  have hu := L.coherent W hA (h₀.stackTrain n) (h₀.stackTrain (K-n))
  have ht' := hu.unique (hA.combine (h₀.stackTrain K))
  exact ht.agree ⟨ht'.1,fun _ => ht'.2 _ _⟩

end Layout

end Network
end Laurent
end Kpz.ThermalCurrent
