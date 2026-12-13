module

public import Squeezing.MixedGaussianPhase

@[expose] public section

/-!
# The spin channel at two distinct displacement coordinates

After a cyclic return the two rows of the unprojected field indexed
by the initial and final coordinates are independent. Integration over
each row gives an ordinary one-site dephasing at every spin.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange MeasureTheory
open scoped InnerProductSpace

variable {r N : ℕ} {g p : ℝ} {ν : Measure ℝ}

theorem orthogonal_expansion (v : Space N) :
    v = ∑ i, v i • EuclideanSpace.single i 1 := by
  have h := (EuclideanSpace.basisFun (Config N) ℂ).sum_repr v
  simpa only [OrthonormalBasis.repr_apply_apply,EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left,map_one,one_mul] using h.symm

theorem form (A : Op N) (v w : Space N) :
    ⟪v,A w⟫_ℂ = ∑ i, ∑ j, star (v i)*w j * element A i j := by
  conv_lhs => rw [orthogonal_expansion v,orthogonal_expansion w]
  simp only [map_sum,map_smul,sum_inner,inner_sum,inner_smul_left,inner_smul_right,
    Finset.mul_sum,element,mul_assoc,Complex.star_def]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem form_evolve (U A : Op N) (v w : Space N) :
    ⟪v,evolve U A w⟫_ℂ = ⟪star U v,A (star U w)⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  rfl

theorem rotated_form (g : ℝ) (A : Op N) (v w : Space N) (u : Row N) :
    ⟪v,evolve (rotation g u) A w⟫_ℂ =
      ∑ i, ∑ j, (star (v i)*w j*element A i j) * pairPhase g i j u := by
  rw [form]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [rotation,evolve_diagonal,pairPhase]
  ring

@[fun_prop] theorem rotated_form_continuous (g : ℝ) (A : Op N) (v w : Space N) :
    Continuous (fun u : Row N => ⟪v,evolve (rotation g u) A w⟫_ℂ) := by
  simp_rw [rotated_form]
  fun_prop

theorem output_element (i d : Fin r) (g : ℝ) (V A : Op N)
    (u : Field r N) (x y : Config N) :
    element (evolve (returned i d g V u) A) x y =
      pairPhase (-g) x y (u d) *
      ⟪star V (EuclideanSpace.single x 1),evolve (rotation g (u i)) A
        (star V (EuclideanSpace.single y 1))⟫_ℂ := by
  rw [returned,evolve_product,evolve_product,rotation,evolve_diagonal,element,
    form_evolve]
  rfl

theorem output_continuous (i d : Fin r) (g : ℝ) (V A : Op N) (x y : Config N) :
    Continuous (fun u => element (evolve (returned i d g V u) A) x y) := by
  simp_rw [output_element]
  exact ((pairPhase_continuous (-g) x y).comp (continuous_apply d)).mul
    ((rotated_form_continuous g A (star V (EuclideanSpace.single x 1))
      (star V (EuclideanSpace.single y 1))).comp (continuous_apply i))

variable [IsProbabilityMeasure ν]

theorem damping.form_integral (h : damping ν g p) (A : Op N) (v w : Space N) :
    ∫ u, ⟪v,evolve (rotation g u) A w⟫_ℂ ∂rowLaw N ν =
      ⟪v,dephase p A w⟫_ℂ := by
  have hi (i j) : Integrable (fun u =>
      (star (v i)*w j*element A i j) * pairPhase g i j u) (rowLaw N ν) := by
    apply Integrable.const_mul
    apply Integrable.of_bound (pairPhase_continuous _ _ _).aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun _ => (pairPhase_norm _ _ _ _).le
  simp_rw [rotated_form]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j)),form]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul,h.row,dephase_element]
  ring

theorem two_rows {i d : Fin r} (h : i ≠ d) (f k : Row N → ℂ) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    ∫ u, f (u i) * k (u d) ∂fieldLaw r N ν =
      (∫ x, f x ∂rowLaw N ν) * (∫ y, k y ∂rowLaw N ν) := by
  let F (a : Fin r) (x : Row N) := (if a=i then f x else 1)*(if a=d then k x else 1)
  have he (u : Field r N) : (∏ a, F a (u a)) = f (u i) * k (u d) := by
    simp only [F,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  have hv (a : Fin r) : (∫ x, F a x ∂rowLaw N ν) =
      (if a=i then ∫ x, f x ∂rowLaw N ν else 1) *
      (if a=d then ∫ x, k x ∂rowLaw N ν else 1) := by
    by_cases hi : a=i
    · subst a
      simp [F,h]
    by_cases hd : a=d
    · subst a
      simp [F,h.symm]
    · simp [F,hi,hd]
  have ht := integral_fintype_prod_eq_prod F (μ:=fun _ => rowLaw N ν)
  simpa only [he,hv,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
    using ht

theorem damping.full (h : damping ν g p) {i d : Fin r} (hd : i ≠ d)
    (V A : Op N) (x y : Config N) :
    ∫ u, element (evolve (returned i d g V u) A) x y ∂fieldLaw r N ν =
      element (dephase p (evolve V (dephase p A))) x y := by
  simp_rw [output_element]
  rw [two_rows hd.symm (pairPhase (-g) x y)
    (fun t => ⟪star V (EuclideanSpace.single x 1),evolve (rotation g t) A
      (star V (EuclideanSpace.single y 1))⟫_ℂ) ν,
    h.neg.row,h.form_integral,dephase_element,element,form_evolve]

end Squeezing.Mixed
