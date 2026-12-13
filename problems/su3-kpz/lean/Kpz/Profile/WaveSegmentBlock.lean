import Kpz.Profile.WaveSegmentSplit
import Kpz.Profile.WaveSquareUnitEdge

/-!
# A decomposition into independent intervals on an edge
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {n : ℕ} [NeZero n] {l L u y r t h : ℝ} {e : Bool}


abbrev Pair (n : ℕ) := Edge n × Edge n

abbrev Span (n : ℕ) := Edge n × Pair n

abbrev Draw (n : ℕ) := Edge n × Span n

abbrev Trial (n : ℕ) := Edge n × Draw n

abbrev pairLaw (n : ℕ) [NeZero n] (u l : ℝ) := (axisLaw n u).prod (axisLaw n l)

abbrev spanLaw (n : ℕ) [NeZero n] (u y l : ℝ) := (axisLaw n u).prod (pairLaw n y l)

abbrev drawLaw (n : ℕ) [NeZero n] (h u y l : ℝ) := (axisLaw n h).prod (spanLaw n u y l)

abbrev trialLaw (n : ℕ) [NeZero n] (h u y l : ℝ) := (axisLaw n h).prod (drawLaw n h u y l)

def connect (e : Bool) (p : Span n) : Pair n :=
  (appendEdge e p.1 p.2.1,p.2.2)

def plug (e : Bool) (p : Draw n) : Pair n :=
  (appendEdge e p.2.1 (appendEdge e p.1 p.2.2.1),p.2.2.2)

def sample (e o : Bool) (p : Trial n) := plug e (if o then p.2 else (p.1,p.2.2))

def price (e : Bool) (f : Pair n → ℂ) (h u y l : ℝ) :=
  energy (trialLaw n h u y l)
    (fun p => f (sample e false p) - f (sample e true p))

omit [NeZero n] in
lemma assoc (e : Bool) (a b c : Edge n) :
    appendEdge e (appendEdge e a b) c = appendEdge e a (appendEdge e b c) := by
  apply edge_ext
  intro z
  cases e <;> simp only [appendEdge,Bool.false_eq_true,↓reduceIte,productEdge_value,Matrix.mul_assoc]

lemma concatenation (e : Bool) (hu : 0 ≤ u) (hy : 0 ≤ y) (l : ℝ) :
    MeasurePreserving (connect e) (spanLaw n u y l) (pairLaw n (u+y) l) := by
  have hp := ((axis_append n e hu hy).prod (MeasurePreserving.id (axisLaw n l))).comp
    ((measurePreserving_prodAssoc (axisLaw n u) (axisLaw n y) (axisLaw n l)).symm
      MeasurableEquiv.prodAssoc)
  exact hp

lemma plug_law (e : Bool) (hh : 0 ≤ h) (hu : 0 ≤ u) (hy : 0 ≤ y) (l : ℝ) :
    MeasurePreserving (plug e) (drawLaw n h u y l) (pairLaw n (u+(h+y)) l) := by
  have hp := (concatenation (n:=n) e hu (add_nonneg hh hy) l).comp
    (((MeasurePreserving.id (axisLaw n u)).prod (concatenation e hh hy l)).comp
      (flip_preserving _ _ _))
  exact hp

lemma trial_link (o : Bool) :
    MeasurePreserving (fun p : Trial n => if o then p.2 else (p.1,p.2.2))
      (trialLaw n h u y l) (drawLaw n h u y l) := by
  cases o
  · exact (MeasurePreserving.id (axisLaw n h)).prod
      (show MeasurePreserving Prod.snd (drawLaw n h u y l) (spanLaw n u y l)
        from measurePreserving_snd)
  · exact measurePreserving_snd

lemma sample_law (e o : Bool) (hh : 0 ≤ h) (hu : 0 ≤ u) (hy : 0 ≤ y)
    (he : u+h+y = l) :
    MeasurePreserving (sample e o) (trialLaw n h u y l) (pairLaw n l l) := by
  have hm := (plug_law (n:=n) e hh hu hy l).comp (trial_link o)
  rw [← add_assoc,he] at hm
  exact hm

lemma unit_law (n : ℕ) [NeZero n] :
    ∀ᵐ B ∂axisLaw n 0, ∀ A : Edge n, ∀ e, appendEdge e A B = A ∧ appendEdge e B A = A := by
  have hp : MeasurePreserving (stretch 0) (axisLaw n 1) (axisLaw n 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using axis_scale n 0
  have hm : MeasurableSet {B : Edge n | ∀ a, value B a = 1} :=
    by
      rw [Set.ofPred_forall]
      exact (isClosed_iInter fun a => isClosed_eq (fixed_value a) continuous_const).measurableSet
  have hb : ∀ᵐ B ∂axisLaw n 0, ∀ a, value B a = 1 := by
    rw [← hp.map_eq,ae_map_iff hp.aemeasurable hm]
    filter_upwards [axis_ready n zero_le_one] with B hB
    intro a
    rw [stretch_value,Complex.ofReal_zero,zero_mul,hB.start]
  filter_upwards [hb] with B hB
  intro A e
  constructor <;> apply edge_ext <;> intro z <;> cases e <;>
    simp [appendEdge,productEdge_value,hB]

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
