module

public import Squeezing.VelocityGram
public import Squeezing.WardWeight
public import Squeezing.QuarticThermalDistance

@[expose] public section

/-!
# Energy transport in a Gibbs ensemble

For columns vⱼ in the energy basis, compare their energy with the
initial energy times the squared column norm. The weighted mean
energy decrease, divided by the new total mass, is bounded by the
logarithm of a fourth moment ratio. A scalar exponential tangent and
a Hilbert–Schmidt inequality give the comparison even if columns vanish.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward HybridGibbs Conjecture
  QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
  {H : Op N} {β : ℝ} {b : OrthonormalBasis ι ℂ (Space N)} {E : ι → ℝ}

omit [Nonempty ι] in
theorem gibbs_basis (he : ∀ i, H (b i) = (E i:ℂ) • b i) (A : Op N) (β : ℝ) :
    gibbs H A β = ∑ i, law E β i * expval A (b i) := by
  rw [gibbs_diagonal H A β b E he]
  simp only [law,partition,boltzmann,div_mul_eq_mul_div,←Finset.sum_div]

theorem half_balance (E : ι → ℝ) (β : ℝ) (i j : ι) :
    law E β j * Real.exp (β*(E j-E i)/2) =
      Real.sqrt (law E β i) * Real.sqrt (law E β j) := by
  have hi := law_pos E β i
  have hj := law_pos E β j
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt hi.le,Real.sq_sqrt hj.le,
    sq (Real.exp _),←Real.exp_add,sq (law E β j),mul_assoc,mul_comm (law E β i)]
  congr 1
  rw [law,law,boltzmann,boltzmann,div_mul_eq_mul_div,←Real.exp_add]
  congr 2
  ring

theorem tangent (x y : ℝ) :
    Real.exp y * (1+x-y) ≤ Real.exp x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
  rw [←Real.exp_add,add_sub_cancel] at h
  linarith only [h]

def mass (E : ι → ℝ) (β : ℝ) (v : ι → Space N) : ℝ :=
  ∑ j, law E β j * ‖v j‖^2

def drop (H : Op N) (E : ι → ℝ) (β : ℝ) (v : ι → Space N) : ℝ :=
  ∑ j, law E β j * (E j * ‖v j‖^2 - expval H (v j))

def fourth (E : ι → ℝ) (β : ℝ) (v : ι → Space N) : ℝ :=
  ∑ j, law E β j * ∑ k, ‖inner ℂ (v j) (v k)‖^2

theorem tangent_column (he : ∀ i, H (b i) = (E i:ℂ) • b i) (β y : ℝ) (j : ι) (v : Space N) :
    Real.exp y * ((1-y)*(law E β j * ‖v‖^2) +
      β/2*(law E β j * (E j * ‖v‖^2 - expval H v))) ≤
      ∑ i, Real.sqrt (law E β i)*Real.sqrt (law E β j)*‖inner ℂ (b i) v‖^2 := by
  rw [diagonal_form H b E he,←b.sum_sq_norm_inner_right v]
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [←half_balance E β i j]
  linarith only [mul_le_mul_of_nonneg_right (tangent (β*(E j-E i)/2) y)
    (mul_nonneg (law_pos E β j).le (sq_nonneg ‖inner ℂ (b i) v‖))]

theorem transport_exp (he : ∀ i, H (b i) = (E i:ℂ) • b i) (v : ι → Space N)
    (hf : 0 < mass E β v) :
    (mass E β v)^2 * Real.exp (β*drop H E β v/mass E β v) ≤ fourth E β v := by
  let y := β*drop H E β v/(2*mass E β v)
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => tangent_column he β y j (v j))
  simp only [←Finset.mul_sum,Finset.sum_add_distrib] at hs
  have hu : Real.exp y * mass E β v ≤
      ∑ i, ∑ j, Real.sqrt (law E β i)*Real.sqrt (law E β j)*‖inner ℂ (b i) (v j)‖^2 := by
    rw [Finset.sum_comm]
    have hy : (1-y)*mass E β v + β/2*drop H E β v = mass E β v := by
      unfold y
      field_simp
      ring
    rw [←hy]
    exact hs
  have ha : (∑ i, (Real.sqrt (law E β i))^2) = 1 := by
    simp only [Real.sq_sqrt (law_pos E β _).le,sum_law]
  have hb := (pow_le_pow_left₀ (by positivity) hu 2).trans
    (gram b (fun i => Real.sqrt (law E β i)) v ha)
  simp only [Real.sq_sqrt (law_pos E β _).le] at hb
  rw [mul_pow,sq (Real.exp _),←Real.exp_add,
    show y+y=β*drop H E β v/mass E β v by unfold y; ring,mul_comm] at hb
  exact hb

theorem transport (he : ∀ i, H (b i) = (E i:ℂ) • b i) (v : ι → Space N)
    (hf : 0 < mass E β v) :
    β*drop H E β v/mass E β v ≤ Real.log (fourth E β v) - 2*Real.log (mass E β v) := by
  have ht := transport_exp he v hf
  have h₁ := Real.log_le_log (by positivity) ht
  rw [Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow] at h₁
  push_cast at h₁
  linarith only [h₁]

end Squeezing.Velocity
