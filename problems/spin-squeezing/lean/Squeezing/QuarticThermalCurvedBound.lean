module

public import Squeezing.QuarticThermalCurved

@[expose] public section

/-!
# Thermal cost of sectors with weak curvature

In sectors with curvature at least $\delta$, the charge moment has a
uniform Gaussian bound. Elsewhere only the charge cutoff is used, so
their total cost can be bounded by their Gibbs probability.
-/

noncomputable section
namespace Squeezing.QuarticThermal.Levels

open ChainOperators HybridCasimir HybridQuench HybridGibbs Conjecture Axial GuardHilbert
open scoped InnerProductSpace

variable {N : ℕ} {K L : Op N} (s : Levels K L)

theorem charge_bound (hN : 0 < N) {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    gibbs (curved K L) ((jz N)^2) β ≤
      (N:ℝ)/(2*(β*δ))+1/4+(N:ℝ)^2/4 * s.mass β (fun i => s.b i < δ) := by
  let A := (N:ℝ)/(2*(β*δ))+1/4
  let M := (N:ℝ)^2/4
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have ha : 0 ≤ A := by unfold A; positivity
  rw [s.gibbs_formula,mass,←mul_div_assoc,add_div' _ _ _ (s.partition_pos β).ne']
  simp_rw [s.axial]
  apply div_le_div_of_nonneg_right _ (s.partition_pos β).le
  change (∑ i, s.weight β i * s.m i^2) ≤ A*(∑ i, s.weight β i) +
    M*(∑ i, if s.b i < δ then s.weight β i else 0)
  rw [←s.sum_sectors,←s.sum_sectors (s.weight β),
    ←s.sum_sectors (fun i => if s.b i < δ then s.weight β i else 0),
    Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a ha'
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ha'
  let : Nonempty {i // s.b i = a} := ⟨⟨j,hj⟩⟩
  have hw (i : {i // s.b i = a}) : s.weight β i =
      Real.exp (-β*(s.E i + potential N a (s.m i))) := by
    rw [weight,energy,i.property]
  have hZ : 0 < ∑ i : {i // s.b i = a}, s.weight β i :=
    Finset.sum_pos (fun i _ => s.positive _ _) Finset.univ_nonempty
  by_cases h : a < δ
  · have he (i : {i // s.b i = a}) : s.b i < δ := i.property.trans_lt h
    simp only [ite_eq_left (he _)]
    apply le_add_of_nonneg_of_le (mul_nonneg ha hZ.le)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hm : s.m i^2 ≤ M := by
      have hp := pow_le_pow_left₀ (abs_nonneg _) (s.charge_cap i) 2
      rw [sq_abs] at hp
      unfold M
      linarith
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left hm (s.positive _ _).le
  · have he (i : {i // s.b i = a}) : ¬s.b i < δ := by rw [i.property]; exact h
    simp only [ite_eq_right (he _),Finset.sum_const_zero,mul_zero,add_zero]
    apply (div_le_iff₀ hZ).mp
    have hap : 0 < a := hδ.trans_le (le_of_not_gt h)
    simp_rw [hw]
    apply ((s.sector a).confining_moment (potential N a) _ β (div_pos hap hn) hβ
      (potential_confining N a)).trans
    unfold A
    apply add_le_add_left
    rw [show 1/(2*(β*(a/N))) = (N:ℝ)/(2*(β*a)) by field_simp]
    exact div_le_div_of_nonneg_left hn.le (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_not_gt h) hβ.le)
        (by norm_num))

end Squeezing.QuarticThermal.Levels
