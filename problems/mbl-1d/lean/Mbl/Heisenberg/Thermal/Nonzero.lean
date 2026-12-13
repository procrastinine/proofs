module

public import Mbl.Heisenberg.Thermal.Susceptibility

/-!
# A nonvanishing susceptibility gives a uniform block overlap

A corrected number on a long interval differs from the total number by
terms whose support recedes to infinity. The corrections at the cuts may
grow linearly in the length of the insulating intervals.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Matrix Finset Filter
open scoped Matrix.Norms.L2Operator Topology

variable {W β B : ℝ} {ω : ℤ → ℝ} {Λ : Finset ℤ} {l d : ℕ}

private lemma correction_scalar {a D : ℝ} (hD : 0 < D) (hd : l ≤ 2*d+1)
    (ha : |a| ≤ l * (D / ((d:ℝ)+1)^2)) :
    |a| ≤ 2*D / ((d:ℝ)+1) := by
  have hl : (l:ℝ) ≤ 2*d+1 := by exact_mod_cast hd
  refine ha.trans ?_
  field_simp
  linarith

theorem overlap_of_susceptibility (hB : 0 ≤ B) (hω : ∀ i, |ω i| ≤ B)
    (hne : susceptibility W ω β ≠ 0) : CutOverlap W ω β := by
  obtain ⟨D,hD,hd⟩ := response_bound W β hB 2
  obtain ⟨E,_,he⟩ := tail_bound W β hB (by norm_num : 0 < 1)
  obtain ⟨F,_,hf⟩ := susceptibility_estimate W β hB (by norm_num : 0 < 1)
  have hp := half_pos (abs_pos.mpr hne)
  refine ⟨_,hp,?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_poly_zero (4*D+E+F)
    (by norm_num : 0 < 1)).eventually (gt_mem_nhds hp))
  filter_upwards [eventually_ge_atTop (2*N)] with l hl
  intro x y hx hy
  let d := l/2
  have hd₁ : 2*d ≤ l := by unfold d; omega
  have hd₂ : l ≤ 2*d+1 := by unfold d; omega
  have hsmall : (4*D+E+F)/((d:ℝ)+1)^1 < |susceptibility W ω β|/2 :=
    hN d (by unfold d; omega)
  rw [pow_one,add_div,add_div,mul_div_assoc] at hsmall
  filter_upwards [eventually_ge_atTop (3*d+3),eventually_ge_atTop x.natAbs,
    eventually_ge_atTop y.natAbs] with n hn hx' hy'
  intro A C ha hA hc hC
  have ho : Outside (box (2*d)) A := by
    refine ⟨_,disjoint_left.mpr ?_,ha⟩
    intro i hi hi'
    simp only [box,mem_Icc,mem_Ioc] at hi hi'
    omega
  have ho' : Outside (box (2*d)) C := by
    refine ⟨_,disjoint_left.mpr ?_,hc⟩
    intro i hi hi'
    simp only [box,mem_Icc,mem_Ioc] at hi hi'
    omega
  have h₁ := correction_scalar hD hd₂ ((hd hω ho).trans
    (mul_le_mul_of_nonneg_right hA (by positivity)))
  have h₂ := correction_scalar hD hd₂ ((hd hω ho').trans
    (mul_le_mul_of_nonneg_right hC (by positivity)))
  have hsubset : Ioc x y ⊆ box n := by
    intro i hi
    simp only [mem_Ioc,box,mem_Icc] at hi ⊢
    omega
  have hdis : Disjoint (box d) (box n \ Ioc x y) := by
    refine Finset.disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp hi').2 ?_
    rw [box,mem_Icc] at hi
    rw [mem_Ioc]
    omega
  have h₃ := he (Λ := box n) hω hdis
  have h₄ := hf hω hn
  rw [← charge_sub _ hsubset,show charge (box n) (Ioc x y) = left (box n) y - left (box n) x
      from (left_sub_eq_sum (by omega : x ≤ y) _).symm,
    map_sub,Complex.sub_re,pow_one] at h₃
  rw [totalResponse,pow_one] at h₄
  let Y := (left (box n) y + C) - (left (box n) x + A)
  have hY : Y = (left (box n) y - left (box n) x) + (C-A) := by unfold Y; abel
  have hb : |susceptibility W ω β - (response (box n) W ω β Y).re| ≤
      |susceptibility W ω β| / 2 := by
    rw [hY,map_add,Complex.add_re,map_sub (response _ _ _ _) C,Complex.sub_re]
    rw [mul_div_assoc] at h₁ h₂
    rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
    constructor <;> linarith
  refine le_trans ?_ (Complex.abs_re_le_norm (response (box n) W ω β Y))
  linarith [abs_sub_abs_le_abs_sub (susceptibility W ω β) (response (box n) W ω β Y).re]

end Mbl.Heisenberg.Thermal
