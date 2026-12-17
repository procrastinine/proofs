import Kpz.ThermalRegister.CutImagLayers
import Kpz.ThermalRegister.CutWeightedMean

/-!
# Moving a register out to one endpoint

Undoing only the newly inserted sweep exposes the old cut Hamiltonian
in the enlarged matrix algebra, together with one distant end term.
The commutator with a local input is therefore covered by the estimate
for an additional outer layer.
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

lemma Middle.second {r : ℕ} {A : Joint γ d (edges n+1)} (ha : Middle n r A)
    (α : Type) [Fintype α] [DecidableEq α] : Middle n r (eB2 α A) :=
  fun b i hi => site_second (ha b i hi)

lemma end_offset (b : Bool) (n : ℕ) :
    (offset (centreSite n) (endSite b (edges n))).natAbs = n+1 := by
  cases b <;> simp [offset,centreSite,endSite,edges] <;> omega

lemma Middle.end_commute {r : ℕ} {A : Joint γ d (edges n+1)} (ha : Middle n r A)
    {b : Bool} {X : Joint α d (edges n+1)} (hx : OnSite (endSite b (edges n)) X)
    (hr : r ≤ n) : Commute (eA2 γ X) (eB2 α A) :=
  disjoint_first (ha.offset_comm (by rw [end_offset]; omega)) hx

lemma turn_average {ι : Type} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hu : Uᴴ * U = 1) (H : Matrix ι ι ℂ) (β : ℝ) (X : Matrix ι ι ℂ) :
    turnBy U (imagAverage H β X) = imagAverage (turnBy U H) β (turnBy U X) :=
  imagAverage_hom (turnHom U hu).toAlgHom H β X

lemma imagAverage_difference {ι : Type} [Fintype ι] [DecidableEq ι]
    (H F : Matrix ι ι ℂ) (β : ℝ) (X : Matrix ι ι ℂ) {D : ℝ}
    (h : ∀ t : ℝ, |t| ≤ |β| → ‖imaginary H t X - imaginary F t X‖ ≤ D) :
    ‖imagAverage H β X - imagAverage F β X‖ ≤ D := by
  simpa only [weightedMean_one] using UnitWeight.one.difference H F β X h

end Auxiliary

namespace Train

variable [NeZero d] [Nonempty α] [Nonempty γ] {η : Bond d}
    (T : Train η R) (W : Train η S) (b : Bool)

lemma paired_end (n : ℕ) :
    turnBy (eA2 γ (outward R b (n+2))) (T.paired W b (edges n) (n+2)) =
      eB2 α (W.centre n) + eA2 γ (T.C (edges n) b) := by
  have hk : n+2 ≤ edges n+1 := by unfold edges; omega
  let U := eB2 α (outward S (!b) (n+2) : Joint γ d (edges n+1))
  have hu : Uᴴ * U = 1 := right_unit (outward_unit _ _ _)
  have he : turnBy U (eA2 γ (T.C (edges n) b)) = eA2 γ (T.C (edges n) b) := by
    have hz : (SU γ (endSite b (edges n))).Comm
        (outward S (!b) (n+2) : Joint γ d (edges n+1)) :=
      outward_half S (!b) _ _ (by cases b <;> simp [endSite,edges]; omega)
    have hc := disjoint_first hz (T.local_term _ _).site
    rw [turnBy,← hc.eq,Matrix.mul_assoc,mul_eq_one_comm.mp hu,Matrix.mul_one]
  apply_fun turnBy U
  · rw [turnBy_add,he]
    unfold U
    rw [paired_separate T W b hk,centre,other_separate W b hk,ends,add_right_comm]
  · exact Function.LeftInverse.injective (g:=turnBy Uᴴ) (turnBy_remove hu)

lemma FixedEnds.remote_imaginary {W : Train η S} (h : W.FixedEnds)
    {r : ℕ} (hr : 1 ≤ r) (hn : r ≤ n)
    {A : Joint γ d (edges n+1)} (ha : Middle n r A)
    (β : ℝ) {t : ℝ} (ht : |t| ≤ |β|) :
    ‖imaginary (eB2 α (W.centre n) + eA2 γ (T.C (edges n) b)) t (eB2 α A) -
      imaginary (eB2 α (W.centre n)) t (eB2 α A)‖ ≤
      ‖A‖ * imagTail η β (W.B+2*‖η.h‖) T.B 2 r * (1/2)^(n+1-r+1) := by
  have hc := h.centre_support n
  let X := W.centre n - free η γ (edges n)
  have hx : Middle n r X := hc.1.weaken hr
  have hd := T.local_term (edges n) b
  have hm : Commute (patch η (centreSite n) (eB2 α X) n) (eA2 γ (T.C (edges n) b)) := by
    have he : patch η (centreSite n) (eB2 α X) n =
        eB2 α (patch η (centreSite n) X n) := by rw [patch,patch,map_add,eB2_site]
    rw [he]
    exact (((hx.weaken hn).patch η).end_commute hd.site le_rfl).symm
  have he := (ha.second α).imaginary_end η β (hx.second α)
    ((norm_eB2_eq _ _).le.trans hc.2) ((norm_eA2_eq _ _).le.trans hd.bound) hn
    (ha.end_commute hd.site hn) hm (le_refl 2) ht
  have hf : free η (α × γ) (edges n) + eB2 α X = eB2 α (W.centre n) := by
    unfold X
    rw [map_sub,free,free,eB2_site,add_sub_cancel]
  rw [hf,norm_eB2_eq] at he
  exact he

lemma FixedEnds.remote_average {W : Train η S} (h : W.FixedEnds)
    {r : ℕ} (hr : 1 ≤ r) (hn : r ≤ n)
    {A : Joint γ d (edges n+1)} (ha : Middle n r A) (β : ℝ) :
    ‖Auxiliary.imagAverage (T.paired W b (edges n) (n+2)) β (insertSide R b (n+2) A) -
      insertSide R b (n+2) (W.imagAverage β n A)‖ ≤
      ‖A‖ * imagTail η β (W.B+2*‖η.h‖) T.B 2 r * (1/2)^(n+1-r+1) := by
  have hu := left_unit (γ:=γ) (outward_unit (n:=edges n+1) R b (n+2))
  rw [← turnBy_norm_eq hu,turnBy_sub,turn_average hu,T.paired_end W,insertSide_apply,
    insertSide_apply,turnBy_restore (mul_eq_one_comm.mp hu),
    turnBy_restore (mul_eq_one_comm.mp hu),Train.imagAverage,imagAverage_hom]
  exact imagAverage_difference _ _ _ _ fun _ ht => h.remote_imaginary T b hr hn ha β ht

end Train
end Kpz.ThermalTransport
