import Kpz.Yangian.RootSpan

/-!
# A highest column is cyclic under lowering operators

Take the span of matrices whose columns arise from the same
highest column by lowering. The mixed brackets make this space
stable under raising and the Cartan action as well. Irreducibility
then gives every matrix. This version will allow projection onto a
single highest column in a tensor product.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped ComplexOrder

namespace Kpz.Yangian.RootBasis

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
  {I J : Type*} [Fintype I] [Fintype J] {R : RootBasis V I J}
  {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}

/-- A single highest column of a specified weight. -/
structure HighestColumn (R : RootBasis V I J) (ν : I → ℝ)
    (x : Matrix (Fin d) Unit ℂ) : Prop where
  nonzero : x ≠ 0
  raised : ∀ i, R.E i * x = 0
  cartan : ∀ a, R.H a * x = (ν a : ℂ) • x

inductive Lowered (R : RootBasis V I J) (x : Matrix (Fin d) Unit ℂ) : One d → Prop
  | start (c : Matrix Unit (Fin d) ℂ) : Lowered R x (x * c)
  | zero : Lowered R x 0
  | add {A B} : Lowered R x A → Lowered R x B → Lowered R x (A+B)
  | smul (z : ℂ) {A} : Lowered R x A → Lowered R x (z • A)
  | lower (j : J) {A} : Lowered R x A → Lowered R x (R.F j * A)

namespace Lowered

variable {A : One d}

def space (R : RootBasis V I J) (x : Matrix (Fin d) Unit ℂ) : Submodule ℂ (One d) where
  carrier := {A | R.Lowered x A}
  zero_mem' := .zero
  add_mem' := fun ha hb => .add ha hb
  smul_mem' := fun z _ ha => .smul z ha

lemma right (h : R.Lowered x A) (B : One d) : R.Lowered x (A * B) := by
  induction h with
  | start c => rw [Matrix.mul_assoc]; exact .start _
  | zero => rw [zero_mul]; exact .zero
  | add _ _ hi hj => rw [add_mul]; exact .add hi hj
  | smul z _ hi => rw [smul_mul_assoc]; exact .smul z hi
  | lower j _ hi => rw [mul_assoc]; exact .lower j hi

lemma cartan (h : R.Lowered x A) (hx : R.HighestColumn ν x) (a : I) :
    R.Lowered x (R.H a * A) := by
  induction h with
  | start c => rw [← Matrix.mul_assoc,hx.cartan,Matrix.smul_mul]; exact .smul _ (.start _)
  | zero => rw [mul_zero]; exact .zero
  | add _ _ hi hj => rw [mul_add]; exact .add hi hj
  | smul z _ hi => rw [mul_smul_comm]; exact .smul z hi
  | lower j h ih =>
    have he := R.eig_lower a j
    rw [ad_apply, sub_eq_iff_eq_add] at he
    rw [← mul_assoc, he, add_mul, smul_mul_assoc, mul_assoc (R.F j)]
    exact .add (.smul _ (.lower j h)) (.lower j ih)

lemma root_sum {L : Type*} [Fintype L] (f : L → One d)
    (h : ∀ i, R.Lowered x (f i)) : R.Lowered x (∑ i, f i) :=
  (space R x).sum_mem (fun i _ => h i)

lemma raise (h : R.Lowered x A) (hx : R.HighestColumn ν x) (hV : V.cT ≠ 0) (i : J) :
    R.Lowered x (R.E i * A) := by
  induction h generalizing i with
  | start c => rw [← Matrix.mul_assoc, hx.raised, Matrix.zero_mul]; exact .zero
  | zero => rw [mul_zero]; exact .zero
  | add _ _ hi hj => rw [mul_add]; exact .add (hi i) (hj i)
  | smul z _ hi => rw [mul_smul_comm]; exact .smul z (hi i)
  | @lower j A h ih =>
    have he : R.E i * R.F j = adM (R.E i) (R.F j) + R.F j * R.E i := by
      rw [ad_apply, sub_add_cancel]
    rw [← mul_assoc, he, add_mul, mul_assoc (R.F j)]
    refine .add ?_ (.lower j (ih i))
    by_cases hij : i = j
    · subst i
      obtain ⟨z,hz⟩ := R.coroot hV j
      rw [hz, Finset.sum_mul]
      apply root_sum
      intro a
      rw [smul_mul_assoc]
      exact .smul _ (h.cartan hx a)
    rw [ad_skew, RootBrackets.F, R.mixed j i (Ne.symm hij), neg_mul, Finset.sum_mul,
      ← neg_one_smul ℂ]
    apply Lowered.smul
    apply root_sum
    intro k
    rw [add_mul, smul_mul_assoc, smul_mul_assoc]
    exact .add (.smul _ (ih k)) (.smul _ (.lower k h))

theorem all (hx : R.HighestColumn ν x) (hV : V.cT ≠ 0) (A : One d) :
    R.Lowered x A := by
  have hn : x * xᴴ ≠ 0 := by
    intro he
    exact hx.nonzero (Matrix.self_mul_conjTranspose_eq_zero.mp he)
  have hh : space R x = ⊤ :=
    R.root_stable_top hV
      (fun a _ h => Lowered.cartan h hx a)
      (fun i _ h => Lowered.raise h hx hV i) (fun j _ h => Lowered.lower j h)
      (fun B _ h => Lowered.right h B) (Lowered.start xᴴ) hn
  change A ∈ space R x
  rw [hh]
  exact Submodule.mem_top

end Lowered

end Kpz.Yangian.RootBasis
