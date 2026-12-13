module

public import Squeezing.VelocityTilt

@[expose] public section

/-!
# The Gibbs mean after a real exponential tilt

The tangent to exp gives an upper bound on the logarithm of the
moment generating function in terms of the velocity in the tilted
ensemble. In particular the operator norm gives a linear bound, to be
used for sources beyond the domain of the commutator estimate.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward HybridGibbs Conjecture
  QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {H D : Op N} {β : ℝ}
  {ι : Type*} [Fintype ι] {b : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}

theorem expo_level {u : Space N} {d : ℝ} (hu : D u = (d:ℂ) • u) (x : ℝ) :
    expo D (x:ℂ) u = (Real.exp (x*d):ℂ) • u := by
  rw [expo,Complex.ofReal_exp,Complex.ofReal_mul]
  exact exp_eigen _ _ _ (by rw [smul_apply,hu,smul_smul])

theorem tilt_level {u : Space N} {d : ℝ} (hd : D.toLinearMap.IsSymmetric)
    (hu : D u = (d:ℂ) • u) (x : ℝ) (v : Space N) :
    ‖inner ℂ u (tilt D x v)‖^2 = Real.exp (x*d)*‖inner ℂ u v‖^2 := by
  have hm := move hd ((x/2:ℝ):ℂ) u v
  rw [Complex.star_def,Complex.conj_ofReal,expo_level hu] at hm
  rw [tilt,←hm,inner_smul_left,Complex.conj_ofReal,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs,sq (Real.exp _),←Real.exp_add,show x/2*d+x/2*d=x*d by ring]

theorem tilted_tangent (hd : D.toLinearMap.IsSymmetric) (x y : ℝ) (v : Space N) :
    (1+y)*‖tilt D x v‖^2 - x*expval D (tilt D x v) ≤ Real.exp y*‖v‖^2 := by
  obtain ⟨B,d,hB⟩ := eigenbasis _ hd
  rw [diagonal_form D B d hB,←B.sum_sq_norm_inner_right (tilt D x v),
    ←B.sum_sq_norm_inner_right v,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ←Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [tilt_level hd (hB j)]
  linarith only [mul_le_mul_of_nonneg_right (tangent y (x*d j))
    (sq_nonneg ‖inner ℂ (B j) v‖)]

variable [Nonempty ι]

def weighted (b : OrthonormalBasis ι ℂ (Space N)) (E : ι → ℝ) (D : Op N) (β x : ℝ) :=
  ∑ j, law E β j * expval D (tilt D x (b j))

omit [Nonempty ι] in
theorem tilt_mass (he : ∀ i, H (b i) = (E i:ℂ) • b i)
    (hd : D.toLinearMap.IsSymmetric) (β x : ℝ) :
    (∑ j, law E β j * ‖tilt D x (b j)‖^2) = mgf H D β x := by
  simp only [tilt_norm hd,mgf,gibbs_basis he]

theorem tangent_mean (he : ∀ i, H (b i) = (E i:ℂ) • b i)
    (hd : D.toLinearMap.IsSymmetric) (β x : ℝ) :
    Real.log (mgf H D β x)*mgf H D β x ≤ x*weighted b E D β x := by
  let y := Real.log (mgf H D β x)
  have hi (j) :
      (1+y)*(law E β j*‖tilt D x (b j)‖^2) -
      x*(law E β j * expval D (tilt D x (b j))) ≤ Real.exp y*law E β j := by
    have h := tilted_tangent hd x y (b j)
    rw [b.norm_eq_one,one_pow,mul_one] at h
    linarith only [mul_le_mul_of_nonneg_left h (law_pos E β j).le]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hi j)
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
    sum_law,mul_one,tilt_mass he hd] at h
  unfold y at h
  rw [Real.exp_log (mgf_pos he hd _ _)] at h
  unfold weighted
  linarith only [h]

theorem cap (he : ∀ i, H (b i) = (E i:ℂ) • b i)
    (hd : D.toLinearMap.IsSymmetric) (β x : ℝ) :
    Real.log (mgf H D β x) ≤ |x| * ‖D‖ := by
  have h (j) : x * (law E β j * expval D (tilt D x (b j))) ≤
      |x| * ‖D‖ * (law E β j * ‖tilt D x (b j)‖^2) := by
    have ht := abs_form_bound D (tilt D x (b j))
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (law_pos _ _ _)]
    linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg (abs_nonneg x) (law_pos E β j).le)]
  apply (mul_le_mul_iff_of_pos_right (mgf_pos he hd β x)).mp
  refine (tangent_mean he hd _ _).trans ?_
  rw [←tilt_mass he hd,weighted,Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h j

end Squeezing.Velocity
