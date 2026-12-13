module

public import Squeezing.MixedEvolution

@[expose] public section

/-!
# Independent axial dephasing on each site

A random product of axial Pauli matrices multiplies each off-diagonal
one-site matrix entry by the polarization parameter. The resulting
map composes by multiplying these parameters and commutes with every
diagonal unitary, in particular the one-axis twist.
-/

noncomputable section
namespace Squeezing.Mixed

open ChainOperators Exchange ThermalQuench SignedReadout HybridProduct
open scoped InnerProductSpace

variable {N : ℕ}

def dephase (p : ℝ) (A : Op N) : Op N :=
  ∑ b : Config N, (law p b:ℂ) • evolve (diagonal (weight b)) A

def multiplier (p : ℝ) (i j : Bool) : ℂ := if i=j then 1 else (p:ℂ)

theorem site_multiplier (p : ℝ) (i j : Bool) :
    ∑ s, (bias p s:ℂ) * basisPhase s i * star (basisPhase s j) = multiplier p i j := by
  cases i <;> cases j <;> simp [basisPhase,bias,sgn,multiplier] <;> ring

theorem dephase_element (p : ℝ) (A : Op N) (x y : Config N) :
    element (dephase p A) x y = (∏ i, multiplier p (x i) (y i)) * element A x y := by
  have he (b : Config N) :
      (law p b:ℂ) * (weight b x * star (weight b y)) =
        ∏ i, (bias p (b i):ℂ) * basisPhase (b i) (x i) * star (basisPhase (b i) (y i)) := by
    simp only [law,weight,star_prod,Complex.ofReal_prod,Finset.prod_mul_distrib,mul_assoc]
  have hv (b : Config N) :
      ⟪EuclideanSpace.single x 1,evolve (diagonal (weight b)) A
        (EuclideanSpace.single y 1)⟫_ℂ =
        (weight b x * star (weight b y))*element A x y :=
    evolve_diagonal _ _ _ _
  rw [dephase,element,sum_apply,inner_sum]
  simp_rw [smul_apply,inner_smul_right,hv,←mul_assoc (law p _:ℂ)
    (weight _ x * star (weight _ y)),he]
  rw [←Finset.sum_mul]
  simp_rw [←site_multiplier]
  rw [Fintype.prod_sum]

theorem dephase_compose (p q : ℝ) (A : Op N) :
    dephase q (dephase p A) = dephase (p*q) A := by
  apply element_ext
  intro x y
  have hm (i j) : multiplier (p*q) i j = multiplier q i j * multiplier p i j := by
    by_cases hij : i=j <;> simp [multiplier,hij,mul_comm]
  rw [dephase_element,dephase_element,dephase_element]
  simp only [hm,Finset.prod_mul_distrib,mul_assoc]

theorem dephase_diagonal (p : ℝ) (f : Config N → ℂ) (A : Op N) :
    dephase p (evolve (diagonal f) A) = evolve (diagonal f) (dephase p A) := by
  apply element_ext
  intro x y
  rw [dephase_element,evolve_diagonal,evolve_diagonal,dephase_element]
  ring

theorem dephase_twist (p μ : ℝ) (A : Op N) :
    dephase p (evolve (twist N μ) A) = evolve (twist N μ) (dephase p A) := by
  rw [twist_eq,dephase_diagonal]

theorem dephase_initial (N : ℕ) (p : ℝ) :
    dephase p (projector (plusX N)) = state N p 0 := by
  have he (b : Config N) : diagonal (weight b) (plusX N) = ket b := by
    apply PiLp.ext
    intro x
    rw [diagonal_apply,ket_coord]
    rfl
  simp only [dephase,evolve_projector,he,state,mixture,twisted_initial]

theorem dephase_state (N : ℕ) (p q μ : ℝ) :
    dephase q (state N p μ) = state N (p*q) μ := by
  rw [←twist_product,←dephase_initial,dephase_twist,dephase_compose,dephase_initial,twist_product]

theorem coherent_element (x y : Config N) :
    element (projector (plusX N)) x y = (1:ℂ)/2^N := by
  have h : 0 ≤ (Fintype.card (Config N):ℝ) := by positivity
  rw [element_projector]
  change (((Real.sqrt (Fintype.card (Config N):ℝ))⁻¹:ℝ):ℂ) *
    star (((Real.sqrt (Fintype.card (Config N):ℝ))⁻¹:ℝ):ℂ) = _
  rw [Complex.star_def,Complex.conj_ofReal,←sq,←Complex.ofReal_pow,inv_pow,Real.sq_sqrt h]
  simp [Config]

/-- Matrix entries of $\bigotimes_i(I+p\sigma_x)/2$ in the charge basis. -/
theorem product_element (p : ℝ) (x y : Config N) :
    element (state N p 0) x y =
      ∏ i, (((if x i=y i then (1:ℂ) else 0)+p*OAT.X (x i) (y i))/2) := by
  have hm (i j) : (if i=j then (1:ℂ) else 0)+p*OAT.X i j = multiplier p i j := by
    by_cases h : i=j <;> simp [OAT.X,h,multiplier]
  rw [←dephase_initial,dephase_element,coherent_element]
  simp only [hm,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mul_one_div]

end Squeezing.Mixed
