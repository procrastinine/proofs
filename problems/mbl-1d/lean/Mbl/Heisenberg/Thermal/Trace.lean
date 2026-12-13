module

public import Mbl.Heisenberg.Thermal.Overlap

/-!
# The trial overlap at infinite temperature

At β = 0 a correction supported away from zero has exactly zero overlap
with the spin at zero. Each number operator in the block also has zero
overlap except at the origin, where the overlap is 1/2.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Mbl.Memory Mbl.LateTime Mbl.Counting Matrix Finset Filter
open scoped Matrix.Norms.L2Operator Topology

variable {W b g C ζ : ℝ} {ω : ℤ → ℝ} {l₀ : ℕ} {c : ℝ → ℝ}
    {Λ S : Finset ℤ} {x y : ℤ} {D : Op Λ}

theorem gibbs_zero_re {K : Type*} [Fintype K] [DecidableEq K] (G A : Matrix K K ℂ) :
    (gibbs G 0 A).re = normalizedTrace A := by
  rw [gibbs, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul, trace_one,
    ← Complex.ofReal_natCast, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, normalizedTrace, div_eq_mul_inv]

theorem centered_zero (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) :
    centered (H Λ W ω) 0 (Z Λ 0) = Z Λ 0 := by
  rw [centered, gibbs_zero_re, normalizedTrace_Z, zero_smul, sub_zero]

theorem finite_zero (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (t : ℝ) :
    finite Λ W ω 0 t = finiteCorr Λ W ω 0 0 t := by
  simp only [finite, correlation, centered_zero, gibbs_zero_re, finiteCorr]

theorem response_zero_re (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (A : Op Λ) :
    (response Λ W ω 0 A).re = normalizedTrace (Z Λ 0 * A) := by
  change (gibbs _ _ (A * centered _ _ _)).re = _
  rw [gibbs_zero_re, centered_zero, normalizedTrace, trace_mul_comm]
  rfl

theorem response_away (W : ℝ) (ω : ℤ → ℝ) (hd : Supported S D) (hs : 0 ∉ S) :
    (response Λ W ω 0 D).re = 0 := by
  rw [response_zero_re]
  exact normalizedTrace_Z_mul hd hs

theorem response_origin (W : ℝ) (ω : ℤ → ℝ) (h : 0 ∈ Λ) :
    (response Λ W ω 0 (number Λ 0)).re = 1/2 := by
  have ho : (trace (Z Λ 0)).re = 0 := by
    have hh := normalizedTrace_Z Λ 0
    rw [normalizedTrace,div_eq_zero_iff] at hh
    exact hh.resolve_right (by positivity)
  rw [response_zero_re,number,ite_eq_left h,mul_smul_comm,mul_add,mul_one,Z_sq h,
    normalizedTrace,trace_smul,trace_add,trace_one,smul_eq_mul]
  have hc : 0 < (Fintype.card (Config Λ) : ℝ) := by positivity
  rw [show (1/2:ℂ) = ((1/2:ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,Complex.natCast_re,ho,zero_add]
  exact mul_div_cancel_right₀ _ hc.ne'

theorem response_block (W : ℝ) (ω : ℤ → ℝ) (h : 0 ∈ Λ) (hx : x < 0) (hy : 0 ≤ y) :
    (response Λ W ω 0 (left Λ y - left Λ x)).re = 1/2 := by
  rw [left_sub_eq_sum (hx.le.trans hy),map_sum,Complex.re_sum,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_Ioc.mpr ⟨hx,hy⟩),response_origin W ω h]
  intro i _ hi
  have hi' : Supported {i} (number Λ i) := by
    unfold number
    split
    · exact ((Supported.one _).add (Z_supported Λ i)).smul _
    · exact Supported.zero _
  exact response_away W ω hi' (by simpa using Ne.symm hi)

theorem overlap_zero_at (W : ℝ) (ω : ℤ → ℝ) {l : ℕ} (h₀ : 0 ∈ Λ)
    (hx : x + l < (0:ℤ)) (hy : 0 ≤ y) {E : Op Λ}
    (hD : Supported (Finset.Ioc x (x+l)) D) (hE : Supported (Finset.Ioc y (y+l)) E) :
    1/2 ≤ ‖response Λ W ω 0 ((left Λ y + E) - (left Λ x + D))‖ := by
  have hd := response_away W ω hD (by simp only [mem_Ioc]; omega)
  have he := response_away W ω hE (by simp only [mem_Ioc]; omega)
  refine le_trans (le_of_eq ?_) (Complex.re_le_norm _)
  rw [show left Λ y + E - (left Λ x + D) =
    (left Λ y - left Λ x) + (E-D) by abel, map_add, Complex.add_re,
    response_block W ω h₀ (by omega) (by omega),map_sub, Complex.sub_re,hd,he]
  ring

theorem overlap_zero (W : ℝ) (ω : ℤ → ℝ) : CutOverlap W ω 0 := by
  exact ⟨1/2,by norm_num,Eventually.of_forall fun l x y hx hy =>
    Eventually.of_forall fun n _ _ hD _ hE _ =>
      overlap_zero_at W ω (by simp [box]) (by omega) (by omega) hD hE⟩

theorem memory_zero
    (h : ∀ t, Tendsto (fun n => finiteCorr (box n) W ω 0 0 t) atTop (𝓝 (c t)))
    (hb : 0 < b) (hg : 0 < g) (hz : 2*b/g < ζ) (hp : ThermalPair W ω b g C l₀) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, 1 ≤ T → B * T^(-ζ) ≤ triangular c T := by
  refine memory_of_pair ?_ hb hg hz hp (overlap_zero W ω)
  intro t
  simpa only [finite_zero] using h t

end Mbl.Heisenberg.Thermal
