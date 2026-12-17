import Kpz.ModeExclusion.PulseSamples

/-!
# Bounded marked spin fields and the scalar error at a single mark
-/
noncomputable section

open Matrix Finset Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.LaxFamily
open scoped InnerProductSpace

namespace Kpz.ModeExclusion.Quantum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {T U : Hs d →L[ℂ] Hs d} {A B : Fin n → Hs d}
open MeasureTheory
open Kpz.ModeExclusion.Poisson
open scoped NNReal
variable {X : Type} [MeasurableSpace X] {F : Collection X S}
open RectangleModule
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {a s : ℕ}
  (hS : IsDefiningSU S) (R : RectangleModule ι d a s)
  (ha : a < d) (ha₁ : 1 ≤ a) (hs : 1 ≤ s)
  {idx : X → RowIndex d × Bool} {v : X → ℝ} {active : Set X}

lemma spinCut_norm (u : ℝ) (k : Fin n) :
    ‖spinCut hS R ha.le ha₁ u k‖ ≤ spinFactor S * halfWidth a s :=
  (Gate.norm_bn_le _ _).trans (spin_factor S R ha k)

lemma oriented_norm (i : RowIndex d × Bool) (u : ℝ) (k : Fin n) :
    ‖orientedCut hS i u k‖ ≤ spinFactor S * rowWidth i.1 := by
  let W := exteriorRectangle (row_height i.1) (i.1.2+1)
  have h := spinCut_norm hS W (row_height_lt i.1) (Nat.succ_pos _) u k
  rcases i with ⟨i,_|_⟩
  · let U := W.realGate S hS (row_height i) (Nat.succ_pos _) u
    have hr : Regular U.Trow := regular_rectangle S W hS (row_height i)
      (Nat.succ_pos _) (Nat.succ_pos _) u
    change ‖-(star U.Trow (spinCut hS W _ _ u k))‖ ≤ _
    rw [norm_neg,hr.flip.norm_eq]
    exact h
  · exact h

lemma field_norm {r : ℝ} (hr : 0 < r) (k : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (hx : ∀ i, ‖A i‖ ≤ spinFactor S * r) :
    ‖field k ((c:ℂ)/r) A‖ ≤ c * spinFactor S := by
  have hb : 0 ≤ spinFactor S := by unfold spinFactor; positivity
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [field,norm_smul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hc,abs_of_pos hr]
  refine (mul_le_mul_of_nonneg_left ((spread_norm k (A i)).trans (hx i))
    (by positivity : 0 ≤ c/r)).trans_eq ?_
  field_simp

omit [MeasurableSpace X] in
theorem selected_uniform {r : ℝ} (hr : 0 < r) (k : ℕ)
    (hw : ∀ x ∈ active, 2*rowWidth (idx x).1 ≤ r)
    (v : X → ℝ) (x : X) :
    ‖field k (2*((n:ℂ)/r)) ((selected hS idx v active).cut x)‖ ≤ 2*n * spinFactor S := by
  have hb : 0 ≤ spinFactor S := by unfold spinFactor; positivity
  rw [show 2*((n:ℂ)/r) = (((2*n:ℝ):ℂ)/r) by push_cast;ring]
  apply field_norm hr k _ (by positivity)
  intro i
  dsimp only [selected]
  split
  · rename_i hx
    exact (oriented_norm hS (idx x) (v x) i).trans
      (mul_le_mul_of_nonneg_left (by linarith [hw x hx]) hb)
  · simp only [Pi.zero_apply,norm_zero]
    positivity

lemma discrepancy_id (A : Fin n → Hs d) (k m L : ℕ) (r : ℝ) (Y : TraceSpace d) :
    discrepancy Regular.identity A 0 k m L r Y = 0 := by
  have h : field k (2*((n:ℂ)/r)) (0 : Fin n → Hs d) = 0 := by
    funext i
    rw [field,Pi.zero_apply,spread_zero,smul_zero]
  rw [discrepancy,Regular.act_id,sub_self,h,map_zero,sub_zero,norm_zero]

omit [MeasurableSpace X] in
include hs in
lemma selected_error (hw : ∀ x ∈ active, 2*rowWidth (idx x).1 ≤ halfWidth a s)
    (v : X → ℝ) {k : ℕ} (hk : 1 ≤ k) (m L : ℕ) (x : X) :
    let F := selected hS idx v active
    let r := halfWidth a s
    discrepancy (F.valid x).regular (spinCut hS R ha.le ha₁ 0) (F.cut x) k m L r
      (observe d (ramp hS R ha₁ ha k m L)) ≤
        active.indicator (fun y => thinCost S r (rowWidth (idx y).1) (v y) k m) x + price k r (F.cut x) := by
  intro F r
  have aux : ∀ h : Regular (F.row x),
      discrepancy h (spinCut hS R ha.le ha₁ 0) (F.cut x) k m L r
        (observe d (ramp hS R ha₁ ha k m L)) ≤
      active.indicator (fun y => thinCost S r (rowWidth (idx y).1) (v y) k m) x + price k r (F.cut x) := by
    dsimp only [F,selected]
    split
    · rename_i hx
      rw [Set.indicator_of_mem hx]
      exact fun _ => signed_passage hS ha ha₁ hs R (idx x) (hw x hx) (v x) hk m L
    · rename_i hx
      intro h
      rw [Set.indicator_of_notMem hx,show h = Regular.identity by rfl,discrepancy_id]
      exact add_nonneg le_rfl (sq_nonneg _)
  exact aux _

end Kpz.ModeExclusion.Quantum
