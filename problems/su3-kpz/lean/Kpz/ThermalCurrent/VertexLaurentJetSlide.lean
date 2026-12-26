import Kpz.ThermalCurrent.LadderRows
import Kpz.ThermalCurrent.VertexLaurentJetMap

/-!
# Moving the logarithmic derivative of a product past the probe

The extra conjugation is kept until the probe has left the old
insertion. Only then can it be dropped, to the required derivative
order.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.Operator Kronecker ComplexConjugate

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



namespace Dressing

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport

variable {R : Gate α d} {S : Gate β d} {K : ℝ → PairM α (Fin d)}
    {J : ℝ → PairM β (Fin d)} {c : Flows} [NeZero m]


lemma release {ι : Type} [Fintype ι] [DecidableEq ι] {P U H X : Mat ι}
    (hp : Pᴴ*P = 1) (hu : U*Uᴴ = 1) (hb : P*U*H = H*U*P) (hc : Commute U X) :
    Ad H (Ad Pᴴ X) = Ad Uᴴ (Ad Pᴴ (Ad H X)) := by
  have he : Uᴴ * (Pᴴ * H) * U = H * Pᴴ := by
    rw [Matrix.mul_assoc Uᴴ,pass_right hp hb,← Matrix.mul_assoc,← Matrix.mul_assoc,
      mul_eq_one_comm.mp hu,Matrix.one_mul]
  rw [←Ad_mul,←he,Ad_mul,Ad_fixed hu hc,Ad_mul,Ad_mul]

lemma cross {R : Gate α d} (hk : Intertwines Q R K) (m : ℕ) [NeZero m] (z : ℝ) :
    auxHom _ _ (K z) * eA2 (Fin d) R.Ug * eB2 α (walk Q (0:Fin m) m z) =
      eB2 α (walk Q (0:Fin m) m z) * eA2 (Fin d) R.Ug * auxHom _ _ (K z) := by
  have he := (Periodic.interchange (K z) (fun _ => R.R) (fun _ => Q.R z)
    (lI_nodup m) (fun _ _ => hk.braid z)).eq
  rw [walk,segment_full,←homogeneous,Matrix.mul_assoc]
  exact he

lemma cross_lift (f : Emb α γ) (hk : Intertwines Q R K) (m : ℕ) [NeZero m] (z : ℝ) :
    auxHom _ _ (lift f K z) * eA2 (Fin d) (extendStar _ f R.Ug) *
      eB2 γ (walk Q (0:Fin m) m z) =
      eB2 γ (walk Q (0:Fin m) m z) * eA2 (Fin d) (extendStar _ f R.Ug) *
        auxHom _ _ (lift f K z) := by
  have he := congrArg (spectator f d m) (cross hk m z)
  simp only [map_mul,spectator_left,spectator_right] at he
  unfold spectator at he
  rw [extendStar_aux] at he
  exact he

lemma disjoint (f : Emb α γ) (g : Emb β γ) (hc : ∀ X Y, Commute (f X) (g Y))
    (X : PairM α (Fin d)) (Y : PairM β (Cfg d m)) :
    Commute (eA2 (Fin d) (extendStar _ g Y))
      (auxHom _ _ (extendStar _ f X)) := by
  rw [eA2_left]
  exact extendStar_commutes ((auxStar γ (Fin d)).comp g) Y _
    fun Z => (extendStar_commutes f X (g Z) (fun A => hc A Z)).symm

variable {f : Emb α γ} {g : Emb β γ}

lemma aux_Ad (P X : Mat α) :
    auxHom α β (Ad Pᴴ X) = Ad (auxHom α β P)ᴴ (auxHom α β X) := by
  rw [conjTranspose_auxHom]
  exact Ad_map (auxStar _ _) _ _

lemma release_moved (hk : Smooth K) (hu : ∀ z, (K z)ᴴ * K z = 1)
    (hj : Intertwines Q S J) (hc : ∀ X Y, Commute (f X) (g Y)) (z : ℝ) :
    Probe.moved Q (0:Fin m) m (source (lift f K * lift g J)) z =
      Probe.moved Q (0:Fin m) m (source (lift g J)) z +
      Ad (eA2 (Fin d) (extendStar _ g S.Ug))ᴴ
        (Ad (auxHom _ _ (lift g J z))ᴴ
          (spectator f d m (Probe.moved Q (0:Fin m) m (source K) z))) := by
  have hp : ∀ z, (lift f K z)ᴴ * lift f K z = 1 := fun z =>
    (IsUnitary.map (hu z) (extendStar _ f)).left
  have ht : (auxHom _ (Cfg d m) (lift g J z))ᴴ * auxHom _ _ (lift g J z) = 1 :=
    IsUnitary.map (IsUnitary.map (hj.unitary z) (extendStar _ g)) (auxStar _ _)
  have hs : eA2 (Fin d) (extendStar (Cfg d m) g S.Ug) *
      (eA2 (Fin d) (extendStar _ g S.Ug))ᴴ = 1 := by
    rw [←eA2_conjTranspose,←map_mul,←star_adj,←map_mul,S.Ug_unitary.2,map_one,map_one]
  rw [Probe.moved,source_mul (smooth_lift f hk) (smooth_lift g hj.smooth) hp,
    map_add,Ad_add,source_lift f hk,spectator_moved Q f hk]
  simp only [Probe.moved,source_lift f hk]
  rw [aux_Ad,release ht hs (cross_lift g hj m z) (disjoint f g hc _ _)]

end Dressing
end Laurent
end Kpz.ThermalCurrent
