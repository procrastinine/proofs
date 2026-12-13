module

public import Mbl.Heisenberg.Rotation.Decay
public import Mbl.Heisenberg.Rotation.Avoid

/-!
# The diagonal corrections determined by a finite expansion

The coefficient of a diagonal term assigned to J uses only corrections
strictly shorter than J. Iterating the scalar evaluation n times
therefore determines the corrections on every interval of an n-cell
chain. On successful samples their secants satisfy the bounds used in
the probability estimate.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Mbl.Intervals Mbl.Probability.Front MeasureTheory Real

/-- A finite collection of scalar terms with distinct tree labels. -/
abbrev Pool (b : Grid) := Finset (Tree b)

namespace Pool

variable {b : Grid} {I : Span} {d : Data b} {F : Corrections b}
  {q : ℕ} {C : Certificate b q} {W T K Q : ℝ} {a : Pool b} {X : Tree b}

/-- Restriction to terms assigned to the specified interval. -/
def part (a : Pool b) (I : Span) : Pool b := a.filter fun X => X.span = I

@[simp] lemma mem_part : X ∈ a.part I ↔ X ∈ a ∧ X.span = I := mem_filter

/-- The terms retained in the diagonal after a succession of rotations. -/
structure Auxiliary (a : Pool b) : Prop where
  valid : ∀ X ∈ a, X.Valid
  ordinary : ∀ X ∈ a, X.isInv = false
  diagonal : ∀ X ∈ a, X.shift = fun _ => false
  earlier : ∀ X ∈ a, X.step.len < X.span.len

def update (a : Pool b) (d : Data b) (F : Corrections b) : Corrections b :=
  fun I ω s => ∑ X ∈ a.part I, (X.scalar d F ω s).re

def iterate (a : Pool b) (d : Data b) : ℕ → Corrections b
  | 0 => fun _ _ _ => 0
  | n+1 => a.update d (iterate a d n)

/-- All inverse evaluations are totalized by the convention 0⁻¹ = 0.
Success of the tests later shows that the convention was never needed. -/
def corrections (a : Pool b) (d : Data b) := a.iterate d b.n

namespace Auxiliary

variable (ha : a.Auxiliary)

include ha in
lemma update_local (hd : Prepared d W T K Q) (hf : F.Local) : (a.update d F).Local where
  reads I _ ω := by
    intro s t he
    refine sum_congr rfl fun X hX => ?_
    obtain ⟨hx,rfl⟩ := mem_part.mp hX
    rw [(ha.valid X hx).reads hd F ω s t he]
  measurable I _ s := by
    refine Finset.measurable_sum _ fun X hX => ?_
    obtain ⟨hx,rfl⟩ := mem_part.mp hX
    exact Complex.measurable_re.comp ((ha.valid X hx).measurable hd hf s)

include ha in
theorem local_corrections (hd : Prepared d W T K Q) : (a.corrections d).Local := by
  suffices ∀ n, (a.iterate d n).Local from this _
  intro n
  induction n with
  | zero =>
    exact ⟨fun _ _ _ _ _ _ => rfl,fun _ _ _ => measurable_const⟩
  | succ n ih => exact ha.update_local hd ih

include ha in
lemma stable (d : Data b) (n : ℕ) (hv : I.Valid b) (hn : I.len ≤ n) :
    a.iterate d n I = a.iterate d (n+1) I := by
  induction n generalizing I with
  | zero => have := hv.len_pos; omega
  | succ n ih =>
    funext ω s
    change (∑ X ∈ a.part I, (X.scalar d (a.iterate d n) ω s).re) =
      ∑ X ∈ a.part I, (X.scalar d (a.iterate d (n+1)) ω s).re
    refine sum_congr rfl fun X hX => ?_
    obtain ⟨hx,rfl⟩ := mem_part.mp hX
    have hs := (ha.valid X hx).congr d (n := n+1)
      (fun L hv hl => ih hv (Nat.le_of_lt_succ hl))
      (by simp [ha.ordinary X hx]) ((ha.earlier X hx).le.trans hn)
    rw [hs]

include ha in
lemma formula (d : Data b) (hv : I.Valid b) (ω : Sample) (s : Config b.volume) :
    a.corrections d I ω s =
      ∑ X ∈ a.part I, (X.scalar d (a.corrections d) ω s).re :=
  congrFun (congrFun (ha.stable d b.n hv hv.len_le) ω) s

include ha in
theorem regular (hd : Prepared d W T K Q) (hs : Small q b T K Q) (C : Certificate b q) :
    C.toFamily.Regular d (a.corrections d) K := by
  intro I hv
  induction I using WellFounded.induction (measure Span.len).wf with
  | h I ih =>
    intro x y hx hy he h hh hclose s
    have hp : Comparison C.toFamily d (a.corrections d) K I x y h :=
      ⟨hx,hy,he,hh,hclose,fun J hJ hi hl => ih J hl hJ x y (hx.mono hi) (hy.mono hi) he⟩
    rw [ha.formula d hv,ha.formula d hv,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hv' (X : Tree b) (hX : X ∈ a.part I) := ha.valid X (mem_part.mp hX).1
    have hw' (X : Tree b) (hX : X ∈ a.part I) := (mem_part.mp hX).2
    refine le_trans (C.sum_bound (a.part I) hv' hw' K _ hh ?_) ?_
    · intro X hX
      have hw : X.span.Within I := (hw' X hX).symm ▸ Span.Within.refl X.span
      have hb := ((hv' X hX).scalar_rate hd hs hp hw s).diff
      rw [one_mul] at hb
      rw [← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans hb
    · have hK := hs.positive
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by
        linarith [mul_nonneg hK.le (Nat.cast_nonneg (α := ℝ) I.len)])) hh

include ha in
theorem success (hd : Prepared d W T K Q) (hs : Small q b T K Q) (C : Certificate b q) :
    ∃ G : Set Sample, MeasurableSet[localSpace field b.volume] G ∧
      exp (-(exp (-T)*b.length)) ≤ disorder.real G ∧
      ∀ ω ∈ G, Success C.toFamily d (a.corrections d) K b.full ω :=
  Family.success hd (ha.local_corrections hd) hs.count hs.length hs.large (ha.regular hd hs C)

end Auxiliary

end Pool

end Mbl.Heisenberg.Rotation
