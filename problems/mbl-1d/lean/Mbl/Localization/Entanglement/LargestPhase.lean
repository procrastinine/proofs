module

public import Mbl.Localization.Entanglement.PhaseTail
public import Mbl.Localization.Entanglement.Choi

/-!
# The largest squared Schmidt coefficient at late times

Orthogonality lets us pay for just one lightest level per occupied sector.
The argument applies to arbitrary target spaces and permits zero coefficients.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset MeasureTheory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Topology ComplexConjugate


namespace Moment

variable {I L R κ : Type*} [Fintype I]

/-- Choose exactly one level of minimum weight in each occupied sector. -/
theorem lightest (s : I → κ) (w : I → ℝ) :
    ∃ D : Finset I, (∀ i, ∃ j ∈ D, s i = s j) ∧ Set.InjOn s D ∧
      ∀ i ∈ D, ∀ j, s i = s j → w i ≤ w j := by
  classical
  have hh (k : Set.range s) : ∃ i, s i = k.val ∧ ∀ j, s j = k.val → w i ≤ w j := by
    obtain ⟨i,hi⟩ := k.property
    let F := univ.filter (fun j => s j = k.val)
    have hn : F.Nonempty := ⟨i, by simp [F,hi]⟩
    obtain ⟨a,ha,hmin⟩ := F.exists_min_image w hn
    exact ⟨a,(mem_filter.mp ha).2, fun j hj => hmin j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩
  choose p hp hm using hh
  refine ⟨univ.image p, fun i => ?_, ?_, ?_⟩
  · let k : Set.range s := ⟨s i,i,rfl⟩
    exact ⟨p k, mem_image_of_mem _ (mem_univ _), (hp k).symm⟩
  · intro i hi j hj hij
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    exact congrArg p (Subtype.ext ((hp a).symm.trans (hij.trans (hp b))))
  · intro i hi j hij
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    exact hm a j (hij.symm.trans (hp a))

variable [Fintype L] [Fintype R]

/-- The weighted Pythagorean identity for a collection of coefficient matrices. -/
def Orthogonal (X : I → Matrix L R ℂ) (w : I → ℝ) : Prop :=
  ∀ z : I → ℂ, frobSq (∑ i, z i • X i) = ∑ i, ‖z i‖^2 * w i

variable {X : I → Matrix L R ℂ} {w : I → ℝ} {s : I → κ} {E : I → ℝ}

lemma Orthogonal.total (ho : Orthogonal X w) (E : I → ℝ) (t : ℝ) :
    frobSq (wave X E t) = ∑ i, w i := by
  simp [wave, ho _]

lemma Orthogonal.deleted (ho : Orthogonal X w) (D : Finset I) (E : I → ℝ) (t : ℝ) :
    frobSq (∑ i ∈ D, phase (-(E i)) t • X i) = ∑ i ∈ D, w i := by
  classical
  have hh := ho (fun i => if i ∈ D then phase (-(E i)) t else 0)
  simpa [ite_smul, apply_ite norm, ite_pow, ite_mul, sum_ite_mem] using hh

variable [DecidableEq L] [DecidableEq R] [Nonempty R]

/-- In a bipartite pure state the squared operator norm is the largest
squared Schmidt coefficient. The contribution of omitted phases can be
taken to be the sum of the minimum weights in the sectors. -/
theorem Orthogonal.largest_phase (ho : Orthogonal X w) (h : Nonresonance.TraceRelations s E)
    {V : ℝ} (hv : 0 < V)
    (hl : ∑ i, X i * (X i)ᴴ ≤ V • (1 : Matrix L L ℂ))
    (hr : ∑ i, (X i)ᴴ * X i ≤ V • (1 : Matrix R R ℂ))
    {q : ℕ} (hq : 0 < q) :
    ∃ D : Finset I, (∀ i, ∃ j ∈ D, s i = s j) ∧ Set.InjOn s D ∧
      (∀ i ∈ D, ∀ j, s i = s j → w i ≤ w j) ∧
      upperDensity {t | 2*(Real.exp 1 * (2*(q:ℝ)*V) + ∑ i ∈ D, w i) ≤ ‖wave X E t‖^2} ≤
        ((Fintype.card L : ℝ) + Fintype.card R) * Real.exp (-(q:ℝ)) := by
  obtain ⟨D,hd,hi,hw⟩ := lightest s w
  exact ⟨D,hd,hi,hw,deleted_tail X E h D hd hv hl hr
    (fun t => (opNorm_le_frob _).trans_eq (ho.deleted D E t)) hq⟩

/-- Uniform form using the maximal level weight and any finite set of sector labels. -/
theorem Orthogonal.tail [Fintype κ] (ho : Orthogonal X w)
    (h : Nonresonance.TraceRelations s E) {V P : ℝ} (hv : 0 < V)
    (hl : ∑ i, X i * (X i)ᴴ ≤ V • (1 : Matrix L L ℂ))
    (hr : ∑ i, (X i)ᴴ * X i ≤ V • (1 : Matrix R R ℂ))
    (hp : 0 ≤ P) (hw : ∀ i, w i ≤ P) {q : ℕ} (hq : 0 < q) :
    upperDensity {t | 2*(Real.exp 1 * (2*(q:ℝ)*V) +
      (Fintype.card κ:ℝ)*P) ≤ ‖wave X E t‖^2} ≤
      ((Fintype.card L : ℝ) + Fintype.card R) * Real.exp (-(q:ℝ)) := by
  classical
  obtain ⟨D,_,hi,_,hu⟩ := ho.largest_phase h hv hl hr hq
  have hd : D.card ≤ Fintype.card κ :=
    (card_image_of_injOn hi).symm.le.trans (card_le_univ _)
  have hsum : ∑ i ∈ D, w i ≤ (Fintype.card κ:ℝ)*P := by
    refine (sum_le_sum (fun i _ => hw i)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hp
  refine (upperDensity_mono ?_).trans hu
  intro t ht
  simp only [Set.mem_ofPred_eq] at *
  linarith

end Moment

end Mbl.Localization.Entanglement
