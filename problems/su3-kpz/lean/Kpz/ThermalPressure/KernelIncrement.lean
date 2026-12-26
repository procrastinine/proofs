import Kpz.ThermalPressure.KernelExchange
import Kpz.ThermalPressure.KernelEnd
import Kpz.ThermalPressure.LazyRows
import Kpz.ThermalPressure.LazyCellWeak

/-!
# Increments of the rows at finite temperature

The transported spin of a rectangular row grows at most linearly with the
width. When the width grows by one, or the rapidity changes by a small
amount, the transported spin changes by at most a logarithm of the width.
All constants are independent of the row and of the rapidity.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure.Kernel

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  {R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}

namespace Rows

variable (X : Rows hS D R hc g v)

/-- The transported spins of two rows are compared by a matrix on the two registers. -/
theorem distance (hv : v ≠ 0) : ∃ K : ℝ, 0 < K ∧ (∀ i u, ‖(X.cut i u).transported‖ ≤
      K * normalizedHS ((R i).action (S.V.act v))) ∧ ∀ i j x y,
    ‖(X.cut i x).transported - (X.cut j y).transported‖ ≤ K * normalizedHS
      ((exchangeAt hS (R i) (R j) (rank_bound i) (rank_bound j) (x-y))ᴴ *
        auxHom (ι i) (ι j) ((R i).action (S.V.act v)) *
        exchangeAt hS (R i) (R j) (rank_bound i) (rank_bound j) (x-y) -
        siteHom (ι i) (ι j) ((R j).action (S.V.act v))) := by
  obtain ⟨B,hB⟩ := row_trains hS D R hc
  have hp := spin_positive hS D
  have hq (i : RowIndex d) (u : ℝ) := GibbsLimit.PhysicalCut.limit_transported (positive hv)
    (X.realizes i u)
  have hf (i : RowIndex d) (u : ℝ) := Channel.gate_fresh
    (matches_chart (R i) D hS (rank_bound i) (rank_bound site)) (spin_count hS)
    (register_positive hS (R i)) hp u m ((square D hS (rank_bound site)).cellEnergy hc) 1
  have hs : ‖(Real.sqrt 2 : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsp := splitCost_pos ((square D hS (rank_bound site)).cellEnergy hc) 1 (2*B)
  refine ⟨splitCost ((square D hS (rank_bound site)).cellEnergy hc) 1 (2*B) * ‖(Real.sqrt 2 : ℂ)‖,
    mul_pos hsp (by rw [hs]; positivity),fun i u => ?_,fun i j x y => ?_⟩
  · obtain ⟨T,_,hT⟩ := hB i u
    have hb : 0 ≤ T.B := (norm_nonneg _).trans (T.local_term 0 false).bound
    exact spin_norm_smul (register_act hS (R i) (rank_bound i) v) T (hf i u) (by linarith : T.B ≤ 2*B) (hq i u)
  · obtain ⟨T,_,hT⟩ := hB i x
    obtain ⟨W,_,hW⟩ := hB j y
    have hw : (T.append W).B ≤ 2*B := by
      change W.B + T.B ≤ _
      linarith
    exact spin_distance_smul (register_act hS (R i) (rank_bound i) v) (register_act hS (R j) (rank_bound j) v) (T.append W) hw (Channel.swaps
      (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
      (phases (R i) D hS (rank_bound i) (rank_bound site))
      (matches_chart (R j) D hS (rank_bound j) (rank_bound site))
      (phases (R j) D hS (rank_bound j) (rank_bound site))
      (matches_chart (R i) (R j) hS (rank_bound i) (rank_bound j))
      (phases (R i) (R j) hS (rank_bound i) (rank_bound j)) x y m)
      ((spectrum (R i) (R j) hS _ _).op_unitary (Channel.unit _ (x-y))).1
      (hf i x) (hf j y) (hq i x) (hq j y)

open HalfLine HalfLine.OddCell RowSum in
/-- Size and increments of the transported spins of all rows. -/
theorem increments (hv : v ≠ 0) : ∃ C : ℝ, 1 ≤ C ∧
    (∀ i x, ‖(X.cut i x).transported‖ ≤ C * Fusion.width i) ∧
    (∀ i x, ‖(X.cut i x).transported - (X.cut (nextRow i) x).transported‖ ≤
      allowance C (Fusion.width i + |x|)) ∧
    ∀ i (x h : ℝ), 0 < h → h ≤ 1 → ‖(X.cut i x).transported - (X.cut i (x+h)).transported‖ ≤
      h * allowance C (Fusion.width i + |x|) := by
  obtain ⟨K,hK,h₁,h₂⟩ := X.distance hv
  obtain ⟨B,hB,h₃⟩ := Kpz.Profile.Cut.Contact.matrix_bound (S.V.act v) (S.V.trace_act v)
  let F := Scatter.spinFactor d * ‖S.V.act v‖
  have hF : 0 ≤ F := by unfold F Scatter.spinFactor; positivity
  let C := 1 + K * F + K * Real.sqrt B
  have hf := mul_nonneg hK.le hF
  have hb := mul_nonneg hK.le (Real.sqrt_nonneg B)
  have hC₁ : K * F ≤ C := by unfold C; linarith
  have hC₂ : K * Real.sqrt B ≤ C := by unfold C; linarith
  have hC₀ : 1 ≤ C := by unfold C; linarith
  have hd (i : RowIndex d) (t : ℕ) (hs : i.2 ≤ t) (ht : t ≤ i.2+1) (x y : ℝ) :
      ‖(X.cut i x).transported - (X.cut (i.1,t) y).transported‖ ≤
        ((t:ℝ) - i.2 + |x-y|) * allowance C (Fusion.width i + |x|) := by
    have hw : Fusion.width i = (i.2:ℝ) + 1 := rfl
    have hw₁ : 1 ≤ Fusion.width i := by rw [hw]; linarith [Nat.cast_nonneg (α:=ℝ) i.2]
    have hw₂ : Fusion.width i ≤ Fusion.width i + |x| := le_add_of_nonneg_right (abs_nonneg x)
    set Λ := 1 + Real.log (Fusion.width i + |x|)
    have hΛ : 1 ≤ Λ := le_add_of_nonneg_right (Real.log_nonneg (hw₁.trans hw₂))
    have ht₀ : (0:ℝ) ≤ (t:ℝ) - i.2 := sub_nonneg.mpr (by exact_mod_cast hs)
    have hl : Real.log (2*((i.2+1:ℕ):ℝ)) ≤ Λ := by
      push_cast
      rw [← hw,Real.log_mul (by norm_num) (by linarith)]
      have h₄ := Real.log_two_lt_d9
      have h₅ := Real.log_le_log (by linarith) hw₂
      unfold Λ
      linarith
    have h := h₃ (ι i) (ι (i.1,t)) (i.1.val+1) (i.2+1) (t+1) (R i) (R (i.1,t)) (Nat.succ_pos _)
      (row_lt i) (Nat.succ_pos _) (Nat.succ_le_succ hs) (Nat.succ_le_succ ht) x y _
      (exchangeAt_exchanges hS (R i) (R (i.1,t)) (rank_bound i) (rank_bound (i.1,t))
        (Nat.succ_pos _) (Nat.succ_pos _) x y)
    have h' : normalizedHS
        ((exchangeAt hS (R i) (R (i.1,t)) (rank_bound i) (rank_bound (i.1,t)) (x-y))ᴴ *
          auxHom (ι i) (ι (i.1,t)) ((R i).action (S.V.act v)) *
          exchangeAt hS (R i) (R (i.1,t)) (rank_bound i) (rank_bound (i.1,t)) (x-y) -
          siteHom (ι i) (ι (i.1,t)) ((R (i.1,t)).action (S.V.act v))) ≤
        Real.sqrt B * Λ * ((t:ℝ)-i.2+|x-y|) := by
      refine le_of_sq_le_sq (h.trans ?_) (by positivity)
      rw [mul_pow,mul_pow,Real.sq_sqrt hB.le]
      push_cast at hl ⊢
      rw [add_sub_add_right_eq_sub]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left (hl.trans (by nlinarith)) hB.le
    refine (h₂ i (i.1,t) x y).trans ((mul_le_mul_of_nonneg_left h' hK.le).trans ?_)
    calc
      _ = ((t:ℝ)-i.2+|x-y|) * ((K * Real.sqrt B) * Λ) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hC₂ (le_self_pow₀ hΛ two_ne_zero) (by linarith) (by linarith)
  refine ⟨C,hC₀,fun i x => ?_,fun i x => ?_,fun i x h hp hh => ?_⟩
  · refine (h₁ i x).trans ((mul_le_mul_of_nonneg_left ((normalizedHS_op_le _).trans
      (action_norm (R i) (rank_bound i) (Nat.succ_pos _) (S.V.act v))) hK.le).trans ?_)
    have hw : 0 ≤ Fusion.width i := (width_pos i).le
    calc
      _ = K * F * Fusion.width i := by unfold F; rw [Fusion.width]; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC₁ hw
  · have h := hd i (i.2+1) (Nat.le_succ _) le_rfl x x
    rw [sub_self,abs_zero,add_zero,Nat.cast_succ,add_sub_cancel_left,one_mul] at h
    exact h
  · have h := hd i i.2 le_rfl (Nat.le_succ _) x (x+h)
    rw [sub_self,zero_add,sub_add_cancel_left,abs_neg,abs_of_pos hp] at h
    exact h

end Rows
end Kpz.ThermalPressure.Kernel
