import Kpz.Profile.WaveSquareTensor

/-!
# Ordered tensor products on disjoint arrays

For the product measure on line projections a matrix product with
no repeated site has a mean equal to the ordered product of the
one-site means. The independence needed for this identity also
applies to arbitrary observables of two disjoint sublists.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {L M : List ι}
  {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem independent_sublists {f : (ι → Plane (Fin n)) → X}
    {g : (ι → Plane (Fin n)) → Y}
    (hf : Measurable f) (hg : Measurable g)
    (hl : ∀ p q, (∀ i ∈ L, p i = q i) → f p = f q)
    (hm : ∀ p q, (∀ i ∈ M, p i = q i) → g p = g q)
    (hd : L.Disjoint M) : IndepFun f g (ArrayLaw n ι) := by
  classical
  have h₁ : Supported L (fun p : (ι → Plane (Fin n)) × Unit => f p.1) :=
    fun p q _ => hl p q
  have h₂ : Supported M (fun p : (ι → Plane (Fin n)) × Unit => g p.1) :=
    fun p q _ => hm p q
  obtain ⟨u,hu,hu'⟩ := h₁.extend (basePlane n) (hf.comp measurable_fst)
  obtain ⟨v,hv,hv'⟩ := h₂.extend (basePlane n) (hg.comp measurable_fst)
  have hs : Disjoint L.toFinset M.toFinset := by simpa using hd
  have hi := (array_independent (n := n)).indepFun_finset _ _ hs (fun i => measurable_pi_apply i)
  have hh := hi.comp (φ := fun z => u (z,())) (ψ := fun z => v (z,()))
    (hu.comp (measurable_id.prodMk measurable_const))
    (hv.comp (measurable_id.prodMk measurable_const))
  exact hh.congr (ae_of_all _ fun p => hu' p ()) (ae_of_all _ fun p => hv' p ())

namespace Word

variable {κ : Type} [Fintype κ] [DecidableEq κ]

def passage (L : List ι) (A : ι → Plane (Fin n) → Matrix κ κ ℂ)
    (p : ι → Plane (Fin n)) := (L.map fun i => A i (p i)).prod

omit [Fintype ι] [NeZero n] in
lemma passage_support (A : ι → Plane (Fin n) → Matrix κ κ ℂ)
    (p q : ι → Plane (Fin n)) (h : ∀ i ∈ L, p i = q i) :
    passage L A p = passage L A q := by
  unfold passage
  exact congrArg List.prod (List.map_congr_left fun i hi => congrArg (A i) (h i hi))

omit [Fintype ι] [NeZero n] in
lemma passage_continuous {A : ι → Plane (Fin n) → Matrix κ κ ℂ}
    (hc : ∀ i, Continuous (A i)) (L : List ι) : Continuous (passage L A) := by
  induction L with
  | nil => exact continuous_const
  | cons i L ih => exact ((hc i).comp (continuous_apply i)).mul ih

theorem passage_mean {A : ι → Plane (Fin n) → Matrix κ κ ℂ}
    (hc : ∀ i, Continuous (A i)) (hL : L.Nodup) (i j : κ) :
    (∫ p, passage L A p i j ∂ArrayLaw n ι) =
      (L.map (fun t => Matrix.of fun x y => ∫ P, A t P x y ∂lineLaw n)).prod i j := by
  induction L generalizing i with
  | nil =>
    simp only [passage,List.map_nil,List.prod_nil,integral_const,probReal_univ,one_smul]
  | cons t L ih =>
    obtain ⟨ht,hL⟩ := List.nodup_cons.mp hL
    let B (p : ι → Plane (Fin n)) := A t (p t)
    have hb : Continuous B := (hc t).comp (continuous_apply t)
    have hv := passage_continuous hc L
    have he (p : ι → Plane (Fin n)) : passage (t::L) A p = B p * passage L A p := rfl
    simp only [he,List.map_cons,List.prod_cons,Matrix.mul_apply,Matrix.of_apply]
    rw [integral_finsetSum _ (f := fun k p => B p i k * passage L A p k j)
      (fun k _ => Coherent.integrable_cont
      ((hb.matrix_elem i k).mul (hv.matrix_elem k j)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hi := independent_sublists (L := [t]) (M := L) (hb.matrix_elem i k).measurable
      (hv.matrix_elem k j).measurable
      (fun p q hp => congrArg (fun P => A t P i k) (hp t (by simp)))
      (fun p q hp => congrArg (fun M => M k j) (passage_support A p q hp)) (by simpa)
    rw [hi.integral_fun_mul_eq_mul_integral (hb.matrix_elem i k).aestronglyMeasurable
      (hv.matrix_elem k j).aestronglyMeasurable,ih hL]
    congr 1
    have hr := measurePreserving_eval (fun _ : ι => lineLaw n) t
    exact (integral_map (μ := ArrayLaw n ι) hr.measurable.aemeasurable
      (f := fun P => A t P i k) ((hc t).matrix_elem i k).aestronglyMeasurable).symm.trans
        (congrArg (fun ν => ∫ P, A t P i k ∂ν) hr.map_eq)

end Word

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
