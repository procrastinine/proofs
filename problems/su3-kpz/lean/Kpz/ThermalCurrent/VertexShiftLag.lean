import Kpz.ThermalCurrent.VertexShiftHalf

/-!
# Control of the long lags by a single half-space estimate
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


lemma FixedEnds.shift_pair (h : U.FixedEnds) (β : ℝ) (ha : LocalCut A)
    (hy : LocalCut Y) (b : Bool) (t : ℕ) :
    Tendsto (fun n => gibbs (U.centre n) β
        ((shiftSide b R A t n)ᴴ * shiftSide b R Y t n) -
      gibbs (U.centre n) β ((A n)ᴴ * Y n)) atTop (𝓝 0) := by
  induction t with
  | zero =>
    have hz : shiftSide b R A 0 = A := rfl
    simp only [hz,show shiftSide b R Y 0 = Y from rfl,sub_self]
    exact tendsto_const_nhds
  | succ t ih =>
    have hs : Tendsto (fun n => gibbs (U.centre n) β
          ((shiftSide b R A (t+1) n)ᴴ * shiftSide b R Y (t+1) n) -
        gibbs (U.centre n) β ((shiftSide b R A t n)ᴴ * shiftSide b R Y t n)) atTop (𝓝 0) := by
      rw [shiftSide_succ,shiftSide_succ]
      cases b
      · exact h.prev_pair β (ha.shift false R t) (hy.shift false R t)
      · exact h.next_pair β (ha.shift true R t) (hy.shift true R t)
    have hh := hs.add ih
    rw [add_zero] at hh
    exact hh.congr' (Eventually.of_forall fun _ => sub_add_sub_cancel _ _ _)

lemma NormBound.shift (hu : U.FixedEnds) (h : U.NormBound β A M)
    (ha : LocalCut A) (b : Bool) (t : ℕ) :
    U.NormBound β (shiftSide b R A t) M :=
  h.transfer (hu.shift_pair β ha ha b t)

lemma swap_gibbs_norm (U : Train η R) (β : ℝ) (n : ℕ)
    (X Y : Joint α d (edges n+1)) :
    ‖gibbs (U.centre n) β (Xᴴ * Y)‖ = ‖gibbs (U.centre n) β (Yᴴ * X)‖ := by
  rw [gibbs_inner _ _ _ _ (U.centre_herm n),gibbs_inner _ _ _ _ (U.centre_herm n),
    norm_div,norm_div,norm_inner_symm]

lemma HalfBound.shift (h : U.HalfBound β b A D) (hu : U.FixedEnds)
    (ha : LocalCut A) (hm : U.NormBound β A M) (hs : ∀ᶠ n in atTop, Middle n r (A n))
    (hd : 0 ≤ D) (ht : r < t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖gibbs (U.centre n) β ((shiftSide b R A t n)ᴴ * A n)‖ ≤
      (D+ε)*(M+ε) := by
  filter_upwards [h ε hε,shiftSide_half ha R b hs ht,
    (hm.shift hu ha b t) ε hε] with n hn he hf
  exact (hn _ he).trans (mul_le_mul_of_nonneg_left hf (by positivity))

lemma lag_transfer (hu : U.FixedEnds) (ha : LocalCut A) (hy : LocalCut Y)
    (t : ℕ) {ε B : ℝ} (hε : 0 < ε)
    (he : ∀ᶠ n in atTop, ‖gibbs (U.centre n) β ((A n)ᴴ * Y n)‖ ≤ B) :
    ∀ᶠ n in atTop, ‖gibbs (U.centre n) β ((shiftCut R A t n)ᴴ * shiftCut R Y t n)‖ ≤ B+ε := by
  have hx := (hu.shift_pair β ha hy true t).norm
  rw [norm_zero] at hx
  filter_upwards [hx.eventually (gt_mem_nhds hε),he] with n hn hh
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add hn.le hh).trans_eq (add_comm ..))

lemma HalfBound.lag (h : U.HalfBound β b A D) (hu : U.FixedEnds)
    (ha : LocalCut A) (hm : U.NormBound β A M) (hs : ∀ᶠ n in atTop, Middle n r (A n))
    (hd : 0 ≤ D) {i j : ℕ} (ht : i+r < j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ‖gibbs (U.centre n) β ((shiftCut R A i n)ᴴ * shiftCut R A j n)‖ ≤
      (D+ε)*(M+ε)+ε := by
  obtain ⟨t,ht'⟩ := Nat.exists_eq_add_of_le (show i ≤ j by omega)
  subst j
  have he := h.shift hu ha hm hs hd (show r < t by omega) hε
  cases b
  · have he' := lag_transfer hu (ha.shift false R t) ha (i+t) hε he
    rw [shiftCut,shiftSide_add,shiftSide_cancel] at he'
    exact he'
  · have he' := lag_transfer hu (ha.shift true R t) ha i hε he
    rw [shiftCut,←shiftSide_add] at he'
    filter_upwards [he'] with n hn
    rw [swap_gibbs_norm]
    exact hn

end Train
end Kpz.ThermalTransport
