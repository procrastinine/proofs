module

public import Kpz.Headline.TraceCompact
public import Mathlib.MeasureTheory.Measure.FiniteMeasureExt

/-!
# Determination of a countable family of phases by its products

On a countable product of circles, products of coordinates and their
conjugates separate finite measures. Both lists are allowed to repeat
indices. The proof uses separation by a self-adjoint algebra of bounded
continuous functions.
-/

@[expose] public section
noncomputable section

open MeasureTheory BoundedContinuousFunction
open scoped ComplexConjugate

namespace Kpz.Headline.Static.Torus

variable {ι : Type*}

abbrev Points (ι : Type*) := ι → UnitSpin

def values (z : Points ι) (i : ι) : ℂ := z i

lemma unit (z : Points ι) (i : ι) : ‖values z i‖ = 1 := by
  simpa only [values,Metric.mem_sphere,dist_zero_right] using (z i).property

def word (L M : List ι) (z : ι → ℂ) := (L.map z).prod * conj (M.map z).prod

lemma word_continuous (L M : List ι) : Continuous fun z : Points ι => word L M (values z) := by
  have h (s : List ι) : Continuous fun z : Points ι => (s.map (values z)).prod := by
    induction s with
    | nil => exact continuous_const
    | cons i s ih => exact (continuous_subtype_val.comp (continuous_apply i)).mul ih
  exact (h L).mul (continuous_star.comp (h M))

private def test (L M : List ι) : Points ι →ᵇ ℂ :=
  mkOfCompact ⟨_,word_continuous L M⟩

private lemma test_mul (L M A B : List ι) :
    test L M * test A B = test (L++A) (M++B) := by
  ext z
  change word L M (values z) * word A B (values z) = word (L++A) (M++B) (values z)
  simp only [word,List.map_append,List.prod_append,map_mul]
  ring

private lemma star_test (L M : List ι) : star (test L M) = test M L := by
  ext z
  change conj (word L M (values z)) = word M L (values z)
  simp [word,mul_comm]

private lemma empty_test : test ([] : List ι) [] = 1 := by
  ext z
  change word [] [] (values z) = 1
  simp [word]

variable [Countable ι] {P Q : Measure (Points ι)} [IsFiniteMeasure P] [IsFiniteMeasure Q]

private def Agrees (P Q : Measure (Points ι)) (f : Points ι →ᵇ ℂ) : Prop :=
  ∀ L M : List ι, (∫ z, (f * test L M) z ∂P) = ∫ z, (f * test L M) z ∂Q

private lemma Agrees.add {f g : Points ι →ᵇ ℂ} (hf : Agrees P Q f) (hg : Agrees P Q g) :
    Agrees P Q (f+g) := by
  intro L M
  rw [add_mul]
  simp only [add_apply]
  rw [integral_add ((f * test L M).integrable P) ((g * test L M).integrable P),
    integral_add ((f * test L M).integrable Q) ((g * test L M).integrable Q),hf,hg]

omit [Countable ι] [IsFiniteMeasure P] [IsFiniteMeasure Q] in
private lemma Agrees.conjugate {f : Points ι →ᵇ ℂ} (hf : Agrees P Q f) : Agrees P Q (star f) := by
  intro L M
  have he : star f * test L M = star (f * test M L) := by rw [star_mul,star_test,mul_comm]
  rw [he]
  change (∫ z, conj ((f * test M L) z) ∂P) = ∫ z, conj ((f * test M L) z) ∂Q
  rw [integral_conj,integral_conj,hf]

private def algebra (P Q : Measure (Points ι)) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    StarSubalgebra ℂ (Points ι →ᵇ ℂ) where
  carrier := {f | ∀ g, Agrees P Q g → Agrees P Q (f*g)}
  zero_mem' := by
    intro g _ L M
    simp
  one_mem' := by
    intro g hg
    rwa [one_mul]
  add_mem' := by
    intro f g hf hg u hu
    rw [add_mul]
    exact (hf u hu).add (hg u hu)
  mul_mem' := by
    intro f g hf hg u hu
    rw [mul_assoc]
    exact hf _ (hg _ hu)
  algebraMap_mem' := by
    intro k g hg L M
    rw [mul_assoc]
    simpa only [mul_apply,BoundedContinuousFunction.algebraMap_apply,smul_eq_mul,mul_one,
      integral_const_mul] using congrArg (k * ·) (hg L M)
  star_mem' := by
    intro f hf g hg
    have h := (hf (star g) hg.conjugate).conjugate
    rwa [star_mul,star_star,mul_comm] at h

private lemma separates (P Q : Measure (Points ι)) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    ((algebra P Q).map (toContinuousMapStarₐ ℂ)).SeparatesPoints := by
  intro z y h
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hm : test [i] [] ∈ algebra P Q := by
    intro g hg L M
    rw [mul_comm (test _ _) g,mul_assoc,test_mul]
    exact hg _ _
  use test [i] []
  simp only [StarSubalgebra.coe_toSubalgebra,StarSubalgebra.coe_map,Set.mem_image,
    SetLike.mem_coe,exists_exists_and_eq_and,ne_eq]
  refine ⟨⟨test [i] [],hm,rfl⟩,?_⟩
  change word [i] [] (values z) ≠ word [i] [] (values y)
  simpa [word,values] using (show (z i : ℂ) ≠ (y i : ℂ) from fun h => hi (Subtype.ext h))

theorem determine (h : ∀ L M, (∫ z, word L M (values z) ∂P) = ∫ z, word L M (values z) ∂Q) :
    P = Q := by
  apply ext_of_forall_mem_subalgebra_integral_eq_of_polish (separates P Q)
  intro f hf
  have h₁ : Agrees P Q 1 := by
    intro L M
    rw [one_mul]
    exact h L M
  have he := hf 1 h₁ [] []
  rwa [empty_test,mul_one,mul_one] at he

end Kpz.Headline.Static.Torus
