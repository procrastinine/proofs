import Kpz.ThermalCurrent.VertexLaurentSplit
import Kpz.ThermalCurrent.VertexShiftAverage

/-!
# Embedding the two portions of a stack in a common cut space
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

open Kpz.ThermalState
open Dressing Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport Kpz.Setting

variable {c : Flows} [NeZero m] {η : Bond (d^m)} {R : Gate α (d^m)} {S : Gate β (d^m)}
    {U : Train η R} {U₁ : Train η S}


variable {P : List (Slot (T.rows Q) β)} {D' : List (Slot (T.rows Q) γ)} {B' : List (Slot (T.rows Q) δ)}

structure Layout (A : List (Slot (T.rows Q) α)) (P : List (Slot (T.rows Q) β))
    (D' : List (Slot (T.rows Q) γ)) (B' : List (Slot (T.rows Q) δ)) where
  f : Emb β δ
  g : Emb γ δ
  commute : ∀ X Y, Commute (f X) (g Y)
  slots : D'.map (Slot.map g) ++ P.map (Slot.map f) = B'
  old : Separated A
  active : Separated P

namespace Layout

variable (L : Layout A P D' B') (W : Network (T.rows Q))
    {Z : Gate γ (d^m)} {U₂ : Train η Z}

def place (L : Layout A P D' B') : Emb ((β × α) × γ) (α × δ) :=
  productStar (linkOld α L.f) ((siteStar α δ).comp L.g) (product_commute_site L.commute)

def sort (L : Layout A P D' B') (W : Network (T.rows Q)) : Emb (β × α) (β × α) :=
  W.resort (separated_reverse_pair L.old L.active)

def inserted (R : Gate α (d^m)) (S : Gate β (d^m)) (Z : Gate γ (d^m)) :
    Gate (α × δ) (d^m) :=
  liftGate L.place ((liftGate (L.sort W) (S.stack R)).stack Z)

variable [Nonempty α] [Nonempty β] [Nonempty γ] [Nonempty δ]

def train (U : Train η R) (U₁ : Train η S) (U₂ : Train η Z) :
    Train η (L.inserted W R S Z) :=
  ((((U₁.combine U).lift (L.sort W)).combine U₂).lift L.place)

lemma train_cost : (L.train W U U₁ U₂).B = U₁.B + U.B + U₂.B := rfl

lemma coherent (hA : W.Coherent A c U) (hP : W.Coherent P c U₁)
    (hD : W.Coherent D' c U₂) :
    W.Coherent (B'.map (Slot.map (siteStar α δ)) ++ A.map (Slot.map (auxStar α δ))) c
      (L.train W U U₁ U₂) := by
  have hu := (hP.combine hA).resort (separated_reverse_pair L.old L.active)
  have he := hu.concat hD (linkOld α L.f) ((siteStar α δ).comp L.g)
    (product_commute_site L.commute)
  have hx : (P.map (Slot.map (auxStar β α)) ++ A.map (Slot.map (siteStar β α))).map
      (Slot.map (linkOld α L.f)) =
      P.map (Slot.map ((siteStar α δ).comp L.f)) ++ A.map (Slot.map (auxStar α δ)) :=
    slot_append ((siteStar α δ).comp L.f) (auxStar α δ) (comm_site_aux α L.f)
  rw [hx] at he
  have hl : B'.map (Slot.map (siteStar α δ)) =
      D'.map (Slot.map ((siteStar α δ).comp L.g)) ++
        P.map (Slot.map ((siteStar α δ).comp L.f)) := by
    conv_lhs => rw [← L.slots,List.map_append,List.map_map,List.map_map]
    rfl
  rw [hl,List.append_assoc]
  exact he

def put (L : Layout A P D' B') (W : Network (T.rows Q))
    (S : Gate β (d^m)) (Z : Gate γ (d^m)) (n : ℕ) :
    Joint α (d^m) (edges n+1) →⋆ₐ[ℂ] Joint (α × δ) (d^m) (edges n+1) :=
  (extendStar _ L.place).comp ((includeLeft Z (n+2)).comp
    ((extendStar _ (L.sort W)).comp (includeRight S (n+2))))

def push (L : Layout A P D' B') (W : Network (T.rows Q))
    (S : Gate β (d^m)) (Z : Gate γ (d^m)) (X : CutSeries α (d^m)) : CutSeries (α × δ) (d^m) :=
  fun n => L.put W S Z n (X n)

open Filter

lemma local_push (S : Gate β (d^m)) (Z : Gate γ (d^m)) {X : CutSeries α (d^m)}
    (hx : LocalCut X) : LocalCut (L.push W S Z X) :=
  ((((hx.right S).lift (L.sort W)).left Z).lift L.place)

lemma middle_push (S : Gate β (d^m)) (Z : Gate γ (d^m)) {X : CutSeries α (d^m)}
    {r : ℕ} (hx : ∀ᶠ n in atTop, Middle n r (X n)) :
    ∀ᶠ n in atTop, Middle n r (L.push W S Z X n) :=
  hx.mono fun _ hn => ((((hn.right S).lift (L.sort W)).left Z).lift L.place)

end Layout

end Network
end Laurent
end Kpz.ThermalCurrent
