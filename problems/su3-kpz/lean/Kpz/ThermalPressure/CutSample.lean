import Kpz.ThermalPressure.CutRows
import Kpz.ThermalPressure.KernelDistance
import Kpz.ThermalPressure.KernelFundamental
import Kpz.Profile.ScatterSampleMatch
import Kpz.Profile.ScatterCoupling

/-!
# The thermal cost of a random list of rows

The marks of the tracial comparison specify a rectangle, a rapidity and a
sign. The same marks select rows of the thermal state. On a sample with
separated rapidities, the cost of the signed list in the thermal state
agrees with the classical cost of the corresponding planes, with an error
of the same form as in the tracial state.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter Kpz.ThermalCurrent.Laurent
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Words
variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {ι α : Type}
  {V : α → G.form.H →L[ℂ] G.form.H} {x : α → G.form.H}

lemma wordMove_map (π : ι → α) (L : List ι) :
    wordMove (fun i => V (π i)) L = wordMove V (L.map π) := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [List.map_cons,wordMove,wordMove,ih]

lemma wordSpin_map (π : ι → α) (L : List ι) :
    wordSpin (fun i => V (π i)) (fun i => x (π i)) L = wordSpin V x (L.map π) := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [List.map_cons,wordSpin,wordSpin,ih,wordMove_map]

lemma wordMove_norm (hV : ∀ i y, ‖V i y‖ ≤ ‖y‖) (L : List α) (y : G.form.H) :
    ‖wordMove V L y‖ ≤ ‖y‖ := by
  induction L generalizing y with
  | nil => exact le_rfl
  | cons i L ih => exact (ih _).trans (hV i y)

lemma wordSpin_norm (hV : ∀ i y, ‖V i y‖ ≤ ‖y‖) {B : ℝ} {L : List α}
    (hx : ∀ i ∈ L, ‖x i‖ ≤ B) : ‖wordSpin V x L‖ ≤ L.length * B := by
  induction L with
  | nil => simp [wordSpin]
  | cons i L ih =>
    have h₁ := ih fun j hj => hx j (List.mem_cons_of_mem _ hj)
    have h₂ := (wordMove_norm hV L (x i)).trans (hx i (List.mem_cons_self ..))
    rw [wordSpin,List.length_cons]
    push_cast
    linarith [norm_add_le (wordMove V L (x i)) (wordSpin V x L)]

/-- The transported charge is bounded by the trace norm of the register charge. -/
lemma Transports.norm_le {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] {Z : Gate κ d}
    {Q : Mat κ} {W : G.form.H →L[ℂ] G.form.H} {y : G.form.H} (h : Transports G Z Q W y)
    (T : Train η Z) {B : ℝ} (hB : T.B ≤ B) :
    ‖y‖ ≤ splitCost η β B * normalizedHS Q := by
  obtain ⟨v,hv,hy⟩ := h.spin
  exact register_norm_le (T.register_approximates hv hy) hB

end Words

section General
variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  {hS : IsDefiningSU S} {site : RowIndex d}
  {D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1)}
  {ι : RowIndex d → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)]
  {R : ∀ i : RowIndex d, RectangleModule (ι i) d (i.1.val+1) (i.2+1)}
  {m : ℕ} [NeZero m] {c : Flows} {hc : Periodic.width c + 1 ≤ m}
  {g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1} {v : Fin n → ℝ}

lemma Rows.transports (X : Rows hS D R hc g v) (hv : v ≠ 0) (i : RowIndex d) (u : ℝ) :
    Transports g (cellGate (rowGate (rectangleRow hS D (R i)) u) m)
      ((unitScale ((R i).aux S hS (rank_bound i))).act v) (X.cut i u).T (X.cut i u).transported := by
  have hf := Channel.gate_fresh (matches_chart (R i) D hS (rank_bound i) (rank_bound site))
    (spin_count hS) (register_positive hS (R i)) (spin_positive hS D) u m
    ((square D hS (rank_bound site)).cellEnergy hc) 1
  exact transports_of_realizes hf (Rows.positive hv) (X.realizes i u)

end General

section Exterior
variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  {site : RowIndex d} (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {m : ℕ} [NeZero m] {c : Flows} (hc : Periodic.width c + 1 ≤ m)
  (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1) (v : Fin n → ℝ)

/-- Rows over a rectangular site whose registers are the exterior ones. -/
structure ExteriorRows where
  rows : Rows hS D register hc g v

variable {hS D hc g v} (X : ExteriorRows hS D hc g v)

/-- The operator of a row. -/
def rowMove (i : RowIndex d) (u : ℝ) : g.form.H →L[ℂ] g.form.H :=
  (X.rows.cut i u).T

/-- The transported charge of a row. -/
def rowSpin (i : RowIndex d) (u : ℝ) : g.form.H :=
  (X.rows.cut i u).transported

/-- The rows transport the charges of the exterior registers. -/
theorem exterior_transports (hv : v ≠ 0) (i : RowIndex d) (u : ℝ) {a s : ℕ} (ha : a ≤ d)
    (h : i.1.val+1 = a) (h' : i.2+1 = s) :
    Transports g (cellGate (siteGate hS (exteriorRectangle ha s) ha D (rank_bound site) u) m)
      ((exteriorRectangle ha s).action (S.V.act (Real.sqrt 2 • v)))
      (rowMove X i u) (rowSpin X i u) := by
  subst h h'
  have h := X.rows.transports hv i u
  rw [register_charge] at h
  exact h

lemma rowMove_norm (i : RowIndex d) (u : ℝ) (y : g.form.H) : ‖rowMove X i u y‖ = ‖y‖ :=
  (X.rows.realizes i u).isometry y

variable (hS D hc) in
/-- The transported charge of a row is at most proportional to its width. -/
theorem rowSpin_bound (v : Fin n → ℝ) (hv : v ≠ 0) : ∃ C : ℝ, 0 < C ∧
    ∀ (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1)
      (X : ExteriorRows hS D hc g v) (i : RowIndex d) (u : ℝ), ‖rowSpin X i u‖ ≤ C * Fusion.width i := by
  obtain ⟨B,hB,ht⟩ := wide_train hS D hc
  obtain ⟨Λ,hΛ⟩ : ∃ Λ : ℝ, Λ = Scatter.spinFactor d * ‖S.V.act (Real.sqrt 2 • v)‖ := ⟨_,rfl⟩
  have hΛ₀ : 0 ≤ Λ := by rw [hΛ]; unfold Scatter.spinFactor; positivity
  obtain ⟨E,hE⟩ : ∃ E : ℝ, E = splitCost ((square D hS (rank_bound site)).cellEnergy hc) 1 B :=
    ⟨_,rfl⟩
  have hE₀ : 0 ≤ E := by
    rw [hE]
    unfold splitCost
    exact mul_nonneg (splitPrice_pos ..).le (Real.sqrt_nonneg _)
  refine ⟨E*Λ+1,by positivity,fun g X i u => ?_⟩
  obtain ⟨T,_,hT⟩ := ht (register i) (rank_bound i) (Nat.succ_pos _) u
  have hw : (1:ℝ) ≤ ((i.2+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
  have h₁ := (exterior_transports X hv i u (rank_bound i) rfl rfl).norm_le T
    (hT.trans (div_le_self hB.le hw))
  rw [← hE] at h₁
  have h₂ := (normalizedHS_op_le _).trans (action_norm (register i) (rank_bound i)
    (Nat.succ_pos _) (S.V.act (Real.sqrt 2 • v)))
  have h₃ : (((i.2+1:ℕ):ℝ)) = Fusion.width i := by rw [Fusion.width]; push_cast; rfl
  rw [h₃] at h₂ hw
  refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ hE₀).trans ?_)
  rw [hΛ]
  nlinarith

end Exterior
end Kpz.ThermalPressure.Kernel
