module

public import Quench.Three.Fusion.Radial

/-!
# The entire physical row in the exponential coordinate

Multiplying by the nth power of the radial variable converts every
shifted entire transfer into a polynomial. Its value cannot vanish
identically because the original transfer is the identity at zero.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex

def firstWeight (s x : ℂ) := (carrier (1-s) - carrier (-(1-s))*x)/I

def secondWeight (s x : ℂ) := (carrier s*x - carrier (-s))/I/D₃

theorem first_radial (s t : ℂ) :
    firstWeight s (radial t) = carrier t * d (1-(t+s)) := by
  rw [firstWeight,d_carrier,show 1-(t+s) = (1-s)-t by ring,
    show -(1-s-t) = -(1-s)+t by ring,carrier_sub (1-s) t,carrier_add,← carrier_sq]
  field_simp [carrier_ne t,I_ne_zero]

theorem second_radial (s t : ℂ) :
    secondWeight s (radial t) = carrier t * (d (t+s)/D₃) := by
  rw [secondWeight,d_carrier,add_comm t s,show -(s+t) = -s-t by ring,carrier_add,
    carrier_sub,← carrier_sq]
  field_simp [carrier_ne t,I_ne_zero,D₃_ne]

def radialRow (n : ℕ) (s x : ℂ) := homogeneous Colour (finRotate n)
  (firstWeight s x) (secondWeight s x)

theorem radialRow_at (n : ℕ) (s t : ℂ) :
    radialRow n s (radial t) = radial t ^ n • hat n (t+s) := by
  rw [radialRow,first_radial,second_radial,homogeneous_mul,Fintype.card_fin,pow_mul,
    carrier_sq,hat]

theorem radialRow_diff (n : ℕ) (s : ℂ) (a b : Configuration n) :
    Differentiable ℂ fun x => radialRow n s x a b := by
  simp only [radialRow,homogeneous,Matrix.of_apply]
  exact Differentiable.fun_finsetProd fun i _ => by
    unfold firstWeight secondWeight
    fun_prop

namespace Level

variable {n : ℕ} (L : Level n)

def polynomial (s x : ℂ) := L.phase * L.value (radialRow n s x)

theorem polynomial_at (s t : ℂ) : L.polynomial s (radial t) = radial t ^ n * L.V (t+s) := by
  rw [polynomial,radialRow_at,L.value_smul,V]
  ring

theorem polynomial_diff (s : ℂ) : Differentiable ℂ (L.polynomial s) :=
  (L.differentiable_value (radialRow_diff n s)).const_mul _

theorem polynomial_nonzero (s : ℂ) : L.polynomial s (radial (-s)) ≠ 0 := by
  rw [L.polynomial_at,neg_add_cancel,L.V_zero]
  exact mul_ne_zero (pow_ne_zero _ (radial_ne _)) L.phase_ne

theorem polynomial_unit (s : ℂ) :
    ∃ (m : ℕ) (f : ℂ → ℂ), AnalyticAt ℂ f 0 ∧ f 0 ≠ 0 ∧
      ∀ᶠ x in 𝓝 (0:ℂ), L.polynomial s x = x^m * f x := by
  have h : AnalyticOnNhd ℂ (L.polynomial s) Set.univ :=
    fun x _ => (L.polynomial_diff s).analyticAt x
  have hn : ¬∀ᶠ x in 𝓝 (0:ℂ), L.polynomial s x = 0 := fun he =>
    L.polynomial_nonzero s (h.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ _) he (Set.mem_univ _))
  obtain ⟨m,f,hf,hn,he⟩ := (h 0 (Set.mem_univ _)).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  exact ⟨m,f,hf,hn,by simpa only [sub_zero,smul_eq_mul] using he⟩

end Level

end Quench.Potts.Three.Spectral
end
