import Kpz.ThermalCurrent.VertexShiftPacket
import Kpz.ThermalRegister.CutImagInsert
import Kpz.ThermalRegister.CutImagTransfer

/-!
# Propagation of a localized approximation to the imaginary-time average
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder
open Filter Topology

namespace Kpz.ThermalTransport

variable {d n k l s r t : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} [NeZero d] {η : Bond d} {β : ℝ}

namespace Auxiliary

end Auxiliary
namespace Train

variable [Nonempty α] {U : Train η R} {A Y : CutSeries α d} {D M : ℝ} {b : Bool}


open Laurent Kpz.Profile
variable [Nonempty γ] {W : Train η S}

def ImagBound (U : Train η R) (β : ℝ) (A X : CutSeries α d) (D : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ‖A n - U.imagAverage β n (X n)‖ ≤ D+ε

lemma ImagBound.transfer (h : U.ImagBound β A Y D)
    (f : ∀ n, Joint α d (edges n+1) →⋆ₐ[ℂ] Joint γ d (edges n+1))
    (hf : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ‖W.imagAverage β n (f n (Y n)) - f n (U.imagAverage β n (Y n))‖ ≤ ε) :
    W.ImagBound β (fun n => f n (A n)) (fun n => f n (Y n)) D := by
  intro ε hε
  filter_upwards [h (ε/2) (by positivity),hf (ε/2) (by positivity)] with n hn hnf
  rw [norm_sub_rev] at hnf
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f n (U.imagAverage β n (Y n))) _).trans ?_
  rw [← map_sub]
  exact (add_le_add ((NonUnitalStarAlgHom.norm_apply_le _ _).trans hn) hnf).trans_eq (by ring)

lemma ImagBound.right (h : U.ImagBound β A Y D) (W : Train η S) (hu : U.FixedEnds)
    (hy : LocalCut Y) :
    (W.combine U).ImagBound β (fun n => includeRight S (n+2) (A n))
      (fun n => includeRight S (n+2) (Y n)) D :=
  h.transfer (fun n => includeRight S (n+2)) (hu.average_insert W β true hy)

lemma ImagBound.left (h : U.ImagBound β A Y D) (W : Train η S) (hu : U.FixedEnds)
    (hy : LocalCut Y) :
    (U.combine W).ImagBound β (fun n => includeLeft S (n+2) (A n))
      (fun n => includeLeft S (n+2) (Y n)) D := by
  refine h.transfer (fun n => includeLeft S (n+2)) ?_
  intro ε hε
  filter_upwards [hu.average_insert W β false hy ε hε] with n hn
  let e := Equiv.prodComm α γ
  rw [← relabel_norm e,map_sub]
  have he (H X : Joint (α × γ) d (edges n+1)) :
      relabel e (Auxiliary.imagAverage H β X) =
        Auxiliary.imagAverage (relabel e H) β (relabel e X) :=
    imagAverage_hom (relabel e).toAlgHom H β X
  rw [Train.imagAverage,he]
  rw [paired,ite_eq_right (by decide),append_cut,insertSide_left,insertSide_left] at hn
  exact hn

lemma ImagBound.lift (h : U.ImagBound β A Y D) (f : Emb α γ) :
    (U.lift f).ImagBound β (fun n => extendStar _ f (A n))
      (fun n => extendStar _ f (Y n)) D := by
  refine h.transfer (fun _ => extendStar _ f) (fun ε hε => Eventually.of_forall fun n => ?_)
  have he : extendStar _ f (U.imagAverage β n (Y n)) =
      (U.lift f).imagAverage β n (extendStar _ f (Y n)) := by
    rw [Train.imagAverage,Train.imagAverage,centre,centre,lift_cut]
    exact imagAverage_hom (extendStar _ f).toAlgHom _ _ _
  rw [he,sub_self,norm_zero]
  exact hε.le

lemma ImagBound.average {K : ℕ} {X Z : ℕ → CutSeries α d}
    (hK : 0 < K) (h : ∀ i < K, U.ImagBound β (X i) (Z i) D) :
    U.ImagBound β (avgCut K X) (avgCut K Z) D := by
  intro ε hε
  filter_upwards [(eventually_all_finset (Finset.range K)).mpr
    fun i hi => h i (mem_range.mp hi) ε hε] with n hn
  simp only [avgCut,Pi.smul_apply,Finset.sum_apply,map_smul,map_sum,← smul_sub,
    ← Finset.sum_sub_distrib,norm_smul,norm_inv,Complex.norm_natCast]
  refine (inv_mul_le_iff₀ (by positivity)).mpr ((norm_sum_le _ _).trans ?_)
  exact (sum_le_sum hn).trans_eq (by rw [sum_const,card_range,nsmul_eq_mul])

lemma ImagBound.norm {B : ℝ} (h : U.ImagBound β A Y D) (hb : U.B ≤ B)
    (hy : ∀ n, Middle n 1 (Y n)) (hm : ∀ n, normalizedHS (Y n) ≤ M) :
    U.NormBound β A (D + imagCost β η B * M) := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  let Z := U.imagAverage β n (Y n)
  have he := U.rms_add β n (A n - Z) Z
  rw [sub_add_cancel] at he
  exact he.trans ((add_le_add ((U.rms_le β n _).trans hn)
    ((U.imagAverage_rms β hb (hy n)).trans
      (mul_le_mul_of_nonneg_left (hm n) (imagCost_pos _ _ _).le))).trans_eq (by ring))

end Train
end Kpz.ThermalTransport
