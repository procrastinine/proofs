import Kpz.ThermalCurrent.VertexLaurentBare

/-!
# A split of one stack realizes exactly one tracial summand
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


lemma place_old : (linkOld α L.f).comp (siteStar β α) = auxStar α δ :=
  StarAlgHom.ext (productStar_site _ _ (comm_site_aux α L.f))

lemma place_active : (linkOld α L.f).comp (auxStar β α) = (siteStar α δ).comp L.f :=
  StarAlgHom.ext (productStar_aux _ _ (comm_site_aux α L.f))

lemma push_bare (R : Gate α (d^m)) (Z : Gate γ (d^m)) (hs : W.Sweeps P S)
    (X : Joint α d (m*2)) :
    L.push W S Z (rawCut R X) =
      rawCut (L.inserted W R S Z)
        (W.descTerm (A.map (Slot.map (auxStar α δ))) (B'.map (Slot.map (siteStar α δ)))
          (extendStar _ (auxStar α δ) X) P.length) := by
  have hd : (B'.map (Slot.map (siteStar α δ))).drop
      ((B'.map (Slot.map (siteStar α δ))).length - P.length) =
      (P.map (Slot.map (auxStar β α))).map (Slot.map (linkOld α L.f)) := by
    conv_lhs => rw [←L.slots,List.map_append,List.length_append,List.length_map,List.length_map,
      List.length_map,List.length_map,Nat.add_sub_cancel]
    have he : ((D'.map (Slot.map L.g)).map (Slot.map (siteStar α δ))).length = D'.length := by simp
    rw [←he,List.drop_left,List.map_map,List.map_map]
    exact List.map_congr_left fun i _ => by
      rw [Function.comp_apply,Function.comp_apply,Slot.map_map,Slot.map_map,L.place_active]
  have ho : (A.map (Slot.map (siteStar β α))).map (Slot.map (linkOld α L.f)) =
      A.map (Slot.map (auxStar α δ)) := by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => by
      rw [Function.comp_apply,Slot.map_map,L.place_old]
  funext n
  simp only [push,put,place,sort,StarAlgHom.comp_apply,inserted]
  rw [bare_active R hs L.old L.active,bare_passive,turn_map,star_adj,descFactor_map,
    extendStar_comp,L.place_old,ho,descTerm,hd]

lemma push_approx {b D : ℝ} {H : GibbsLimit η b}
    {x : H.form.H} {F : H.form.H →L[ℂ] H.form.H} {X : CutSeries α (d^m)}
    (U₂ : Train η Z) (hp : U₁.Compresses H F) (ha : U.Approximates H X x D)
    (hx : LocalCut X) :
    (L.train W U U₁ U₂).Approximates H (L.push W S Z X) (F x) D :=
  ((((ha.right hp hx).lift (L.sort W) (hx.right S)).left U₂ ((hx.right S).lift _)).lift
    L.place (((hx.right S).lift _).left Z))

lemma push_norm {b D : ℝ} {X : CutSeries α (d^m)} (U₁ : Train η S) (U₂ : Train η Z)
    (ha : U.NormBound b X D) (hx : LocalCut X) :
    (L.train W U U₁ U₂).NormBound b (L.push W S Z X) D :=
  ((((ha.right U₁ hx).lift (L.sort W)).left U₂ ((hx.right S).lift _)).lift L.place)

lemma push_wave {b k D : ℝ} {J : ℕ} {X : CutSeries α (d^m)} (U₁ : Train η S) (U₂ : Train η Z)
    (ha : U.NormBound b (waveCut R X k J) D) (hx : LocalCut X) :
    (L.train W U U₁ U₂).NormBound b
      (waveCut (L.inserted W R S Z) (L.push W S Z X) k J) D :=
  ((((ha.wave_right U₁ hx).wave_lift (hx.right S) (L.sort W)).wave_left U₂
      ((hx.right S).lift _)).wave_lift (((hx.right S).lift _).left Z) L.place)

end Layout

end Network
end Laurent
end Kpz.ThermalCurrent
