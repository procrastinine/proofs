import Kpz.Profile.WaveMeasurable
import Kpz.Profile.WaveSymmetric
import Kpz.Profile.WaveWidths
import Kpz.Profile.WaveProduct

/-!
# Marked products of real rows

A mark selects a height, a positive width, a real rapidity and an
orientation. Once the gates satisfy the sector estimate, the tracial
measurability and all spatial truncation bounds follow. In particular the
concrete symmetric-power family supplies such gates in every dimension.
-/
noncomputable section
open Matrix Real MeasureTheory
open scoped NNReal
namespace Kpz.Profile

open Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.LaxFamily Kpz.Lax

variable {d : ℕ} [NeZero d] {A B M N : ℝ}

/-- Both coordinates start at zero, so adding one gives the height and
width of the rectangle. -/
abbrev RowIndex (d : ℕ) := Fin (d-1) × ℕ

abbrev RowOperators (d : ℕ) [NeZero d] :=
  RowIndex d → ℝ → Hs d →L[ℂ] Hs d

def orientedRow (R : RowOperators d) (i : RowIndex d × Bool) (u : ℝ) :=
  if i.2 then R i.1 u else ContinuousLinearMap.adjoint (R i.1 u)

/-- A realization by continuous one-site gates with a common length
bound. The auxiliary dimension may vary between labels. -/
def RealRows (R : RowOperators d) (A : ℝ) : Prop :=
  ∀ i : RowIndex d, ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nonempty α)
    (G : ℝ → Gate α d), Continuous (fun u => (G u).R) ∧
      ∀ u, R i u = (G u).Trow ∧ TwoSidedRow (G u) (A*rowSpan (i.2+1) u)

lemma TwoSidedRow.increase {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {G : Gate α d} (h : TwoSidedRow G A) (hab : A ≤ B) :
    TwoSidedRow G B :=
  ⟨h.positive.trans_le hab,h.forward.increase (by positivity) h.positive hab,
    h.adjoint.increase (by positivity) h.positive hab,h.tracial,h.fibre⟩

variable {R : RowOperators d}

lemma RealRows.increase (h : RealRows R A) (hab : A ≤ B) : RealRows R B := by
  intro i
  obtain ⟨α,_,_,_,G,hc,ht⟩ := h i
  refine ⟨α,inferInstance,inferInstance,inferInstance,G,hc,fun u =>
    ⟨(ht u).1,(ht u).2.increase ?_⟩⟩
  exact mul_le_mul_of_nonneg_right hab (rowSpan_pos _ _).le

lemma RealRows.measurable (h : RealRows R A) (Y : Hs d) :
    StronglyMeasurable (fun p : (RowIndex d × Bool) × ℝ => orientedRow R p.1 p.2 Y) := by
  refine stronglyMeasurable_uncurry_of_countable (u := fun i u => orientedRow R i u Y) ?_
  rintro ⟨i,b⟩
  obtain ⟨α,_,_,_,G,hc,ht⟩ := h i
  have hh := stronglyMeasurable_rows hc Y
  have he (u : ℝ) := (ht u).1
  cases b
  · simpa only [orientedRow,Bool.false_eq_true,ite_false,he,Gate.TrowA] using hh.2
  · simpa only [orientedRow,ite_true,he] using hh.1

lemma RealRows.decay (h : RealRows R A) (i : RowIndex d × Bool) (u : ℝ) :
    TracialDecay (orientedRow R i u) (√2) (A*rowSpan (i.1.2+1) u) := by
  obtain ⟨α,_,_,_,G,_,ht⟩ := h i.1
  rw [orientedRow,(ht u).1]
  split
  · exact (ht u).2.forward
  · exact (ht u).2.adjoint

/-- The symmetric powers use the same auxiliary representation at every
label of the given width. Thus there is only one height when d = 2. -/
def symmetricRows (d : ℕ) [NeZero d] : RowOperators d :=
  fun i u => (symGate (d := d) (i.2+1) u).Trow

theorem symmetricRows_real (hd : 2 ≤ d) : ∃ A : ℝ, 1 ≤ A ∧ RealRows (symmetricRows d) A := by
  obtain ⟨C,hC,hs⟩ := symmetric_real_localization hd
  refine ⟨C+1,by linarith,?_⟩
  apply RealRows.increase (A := C) _ (by linarith)
  obtain ⟨_,_,hT⟩ := exists_isSuBasis d
  have hS := fund_isDefiningSU hd (suRep_isDefiningRep hT hd)
  intro i
  let s := i.2+1
  have hs' : 1 ≤ s := Nat.succ_pos _
  refine ⟨SymIdx d s,inferInstance,inferInstance,inferInstance,symGate (d := d) s,?_,?_⟩
  · simp_rw [← perm_gate_eq hS s hs']
    exact continuous_real_gate (perm_R1 hS) hs'
  · intro u
    refine ⟨rfl,?_⟩
    rw [rowSpan,← mul_assoc]
    exact hs s hs' u

variable {X : Type*} [MeasurableSpace X] {i : X → RowIndex d × Bool} {v : X → ℝ}

/-- The buffer defined from the width window suffices for every
orientation, without any independence condition on the labels. -/
theorem RealRows.buffered (h : RealRows R A) (ha : 1 ≤ A) (hm : 1 ≤ M) (hn : M ≤ N)
    (hl : 1 ≤ log (2*N)) (hi : Measurable i) (hv : Measurable v)
    (hw : ∀ x, M ≤ ((i x).1.2+1:ℕ)+1 ∧ (((i x).1.2+1:ℕ):ℝ)+1 ≤ 3*M) :
    BufferedRows (fun x => orientedRow R (i x) (v x)) (fun x => rowBudget A M N (v x))
      (budgetConstant A) N := by
  have hm₁ (Y : Hs d) := (h.measurable Y).comp_measurable (hi.prodMk hv)
  refine ⟨hm₁,
    (measurable_rowBudget _ _ _).comp hv,fun x => rowBudget_pos ha hm hl _,?_⟩
  intro x
  refine ⟨A*rowSpan ((i x).1.2+1) (v x),mul_pos (by positivity) (rowSpan_pos _ _),?_,
    rowBudget_lower ha hm hn hl (hw x).1 (hw x).2 _⟩
  have ht := h.decay (i x) (v x)
  refine ⟨ht.translation,ht.contraction,ht.centered,?_⟩
  intro r Y hY h₀ hb b
  apply (ht.decay r Y hY h₀ hb b).trans
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  apply le_trans (b := (2:ℝ))
  · exact (sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  unfold budgetConstant
  nlinarith

end Kpz.Profile
