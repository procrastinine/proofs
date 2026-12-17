import Kpz.ThermalVertex.Cost

/-!
# Large-rapidity expansion without a spectral restriction

Two applications of the commutator inequality suffice. In the
second application the exchange equation is tested after removing
the scalar and the linear term. The resulting error involves only
the first remainder.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d : ℕ} {G : LieAlg N} [NeZero d]

theorem expansion (V : Rep G (Fin d)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] [Nonempty α]
      (A : Rep G α) (R : Gate α d) (t u : ℝ),
      0 ≤ t → (∀ a, ‖A.T a‖ ≤ t) → u ≠ 0 → GateAt A V u R.R →
      trR R.R = ntr R.R • (1 : Mat α) ∧ ‖ntr R.R‖ ≤ 1 ∧
      ‖R.R - ntr R.R • (1 : PairM α (Fin d))‖ ≤ C*t/|u| ∧
      ‖R.R - ntr R.R • (1 + (Complex.I/(u:ℂ)) • pairX A V)‖ ≤ C*t^2/u^2 := by
  obtain ⟨P,hP,h⟩ := poincare V
  let D := P * scale V
  let C := max 1 (max D (D^2))
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hV := scale_nonneg V
  have hD : 0 ≤ D := mul_nonneg hP₀ hV
  have hc : D ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hc' : D^2 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C,le_max_left _ _,?_⟩
  intro α _ _ _ A R t u ht hA hu hR
  have htr := gate_right hR
  have hb : ‖R.R - ntr R.R • (1 : PairM α (Fin d))‖ ≤ D*t/|u| := by
    have hh := h α R.R
    rw [htr,map_smul,map_one] at hh
    have hk : ‖fun a => adM (siteR V a) R.R‖ ≤ scale V*t/|u| :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr (derivative_bound hR hu ht hA)
    exact hh.trans ((mul_le_mul_of_nonneg_left hk hP₀).trans_eq (by unfold D; ring))
  refine ⟨htr,(norm_trace _).trans_eq (norm_unitary R.unit_left),
    hb.trans (by gcongr),?_⟩
  have hh := h α (R.R - ntr R.R • (1 + (Complex.I/(u:ℂ)) • pairX A V))
  rw [remainder_term hR,map_zero,sub_zero] at hh
  have hf (a : Fin N) : ‖adM (siteR V a)
      (R.R - ntr R.R • (1 + (Complex.I/(u:ℂ)) • pairX A V))‖ ≤
      (scale V * t) * (D*t/|u|) / |u| := by
    rw [le_div_iff₀ (abs_pos.mpr hu),mul_comm,← Real.norm_eq_abs,← Complex.norm_real,
      ← norm_smul,subtract_equation hR hu,Complex.norm_real,Real.norm_eq_abs]
    exact (norm_jordan _ _).trans (mul_le_mul (scale_bound _ _ _ ht hA) hb
      (norm_nonneg _) (mul_nonneg hV ht))
  refine hh.trans ((mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (scale V * t) * (D*t/|u|) / |u|)).mpr hf)
    hP₀).trans ?_)
  calc
    _ = D^2*t^2/u^2 := by rw [← sq_abs u]; unfold D; ring
    _ ≤ _ := by gcongr

end Kpz.ThermalVertex
