import Kpz.ThermalVertex.GateLoss

/-!
# Singleton gap and ordered-pair coefficient at large rapidity

The contraction on the auxiliary charge is weaker by the ratio of
the physical and auxiliary variances. For a register of size s this
gives a loss of order 1/(Λs)². The corresponding ordered coefficient
has order 1/(Λ³s).
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState
open Kpz.ThermalState.Block
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {R : Gate α d}
    {s : ℕ} {Λ B t u c C K : ℝ} {v : Fin N → ℝ}

theorem singleton_bound {r : ℝ} (hB : 0 ≤ B) (hr : 0 ≤ r) (hu : r ≤ 1)
    (h : 1 ≤ B * u^2 * r) :
    1 ≤ B * u^2 * (1 - ‖((1-r:ℝ):ℂ)‖^2) := by
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith only [mul_nonneg hr (sub_nonneg.mpr hu)]

theorem gate_singleton {a x y : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hx : 0 < x) (hc : 0 < c)
    (hC : 1 ≤ C) (hl : c*t^2 ≤ y) (hh : y ≤ t^2)
    (hL : C*x/c ≤ u^2) (hB : C/x ≤ B)
    (ha : C⁻¹*t^2/u^2 ≤ a) (ha' : a ≤ C*t^2/u^2) :
    1 ≤ B * u^2 * (1 - ‖((1-a*x/y:ℝ):ℂ)‖^2) := by
  have hC' := zero_lt_one.trans_le hC
  have hy : 0 < y := lt_of_lt_of_le (by positivity) hl
  have hB' : 0 < B := lt_of_lt_of_le (by positivity) hB
  have ha₀ : 0 < a := lt_of_lt_of_le (by positivity) ha
  refine singleton_bound hB'.le (by positivity) ?_ ?_
  · rw [div_le_iff₀ hy,one_mul]
    refine (mul_le_mul_of_nonneg_right ha' hx.le).trans (le_trans ?_ hl)
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    calc
      _ = C*x * t^2 := by ring
      _ ≤ u^2*c * t^2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hL) (sq_nonneg _)
      _ = _ := by ring
  · rw [← mul_div_assoc,le_div_iff₀ hy,one_mul]
    refine hh.trans ?_
    calc
      _ = C/x * u^2 * (C⁻¹*t^2/u^2 * x) := by field_simp
      _ ≤ _ := by gcongr

theorem ordered_scale {a r : ℝ} (hr : 0 < r) (hΛ : 0 < Λ)
    (hK : 1 ≤ K) (hC : 1 ≤ C) (hB : C ≤ B) (hB' : C*K^2 ≤ B) (hB'' : C*K^3 ≤ B)
    (ha : C⁻¹*(K*r)^2/(Λ*r)^2 ≤ a) (ha' : a ≤ C*(K*r)^2/(Λ*r)^2) :
    B⁻¹ ≤ |Λ^3*r*(a/(Λ*r))| ∧ |Λ^3*r*(a/(Λ*r))| ≤ B ∧
    Λ^4*r*(C*(K*r)^3/(Λ*r)^4) ≤ B := by
  have hC' := zero_lt_one.trans_le hC
  have ha₀ : 0 < a := lt_of_lt_of_le (by positivity) ha
  rw [abs_of_pos (by positivity)]
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ C⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hC' hB
      _ ≤ C⁻¹*K^2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hK)
      _ = Λ^3*r*(C⁻¹*(K*r)^2/(Λ*r)^2/(Λ*r)) := by field_simp
      _ ≤ _ := by gcongr
  · calc
      _ ≤ Λ^3*r*(C*(K*r)^2/(Λ*r)^2/(Λ*r)) := by gcongr
      _ = C*K^2 := by field_simp
      _ ≤ _ := hB'
  · refine le_trans (le_of_eq ?_) hB''
    field_simp

end Kpz.ThermalVertex
