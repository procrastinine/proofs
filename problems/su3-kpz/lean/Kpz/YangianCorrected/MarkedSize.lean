import Kpz.YangianCorrected.MarkedIdentity

/-!
# Size of trial variations and the two end operators

Changing the coefficients of local corrections leaves the leading
doublet unchanged. Thus a single factor changes at second order,
and the compressed product at first order in the inverse width.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected
open Axis

namespace Cartesian.Family

variable {ι α : Type} [Fintype α] [DecidableEq α]
variable {F : Family ι (Mat α)} {t : Finset ι} {m l k n L r p s : ℕ} {K : ℝ}

open Kpz.Yangian.Corrected.Symmetric Fundamental
variable [DecidableEq ι] {i : ι} {c : ℂ} {j : ℕ}

variable [Nonempty α] {b : ℝ} {x z : ℂ}
open Ring

def variationCost (L : ℕ) (K : ℝ) := 512 * (budget L K)^2 * Real.exp (4*budget L K)

lemma variationCost_nonneg (L : ℕ) (K : ℝ) : 0 ≤ variationCost L K := by
  unfold variationCost
  positivity

omit [DecidableEq ι] in
lemma Tested.controlled_small (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hs : 4 ≤ s) (hm : m ≤ n) (hn : n-m ≤ L)
    {u : ι → ℂ} (hu : ∀ a, ‖u a‖ ≤ 2) :
    Doublet.Controlled (coefficients (F.stepSeries t m n u) s) label
      (Doublet.order p s) (budget L K) 2 := by
  have hh : 2 ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hs)
  have hd : 0 ≤ budget L K := zero_le_one.trans (le_max_left ..)
  have hi := F.inside_active t m n
  refine ⟨by omega,le_max_left ..,by norm_num,bounded_labels,?_,
    coefficients_initial (h.solution hm u),?_⟩
  · intro y hy
    refine le_trans ?_ (hR.admissible y hy)
    gcongr
  exact fun i n' => (coefficients_bound _ i n').trans ((hw m n hm hn).majorant
    h.hermitian hm hi (h.all hm (filter_subset ..) hi) (by norm_num) (fun i _ => hu i) n')

omit [DecidableEq ι] in
lemma Tested.variation (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hs : 4 ≤ s) (hm : m ≤ n) (hn : n-m ≤ L)
    {u v : ι → ℂ} (hu : ∀ a, ‖u a‖ ≤ 2) (hv : ∀ a, ‖v a‖ ≤ 2) (hx : ‖x‖ ≤ 1) :
    ‖Symmetric.trial (F.stepSeries t m n u) p s x -
      Symmetric.trial (F.stepSeries t m n v) p s x‖ ≤ variationCost L K / s := by
  have hd : 0 ≤ budget L K := zero_le_one.trans (le_max_left ..)
  have hm' (a : Fin s) : coefficients (F.stepSeries t m n u) s a 1 =
      coefficients (F.stepSeries t m n v) s a 1 := by
    simp only [Symmetric.coefficients,Fundamental.physical,Function.comp_apply,dilate,(h.solution hm u).first_symbol,
      (h.solution hm v).first_symbol]
  rw [Symmetric.trial,Symmetric.trial,← map_sub]
  refine ((contraction α s).le_opNorm _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) contraction_le).trans ?_
  refine ((h.controlled_small hw hR hs hm hn hu).difference
    (h.controlled_small hw hR hs hm hn hv) (Doublet.order_pos ..) hm' hx).trans ?_
  unfold variationCost
  conv_rhs => rw [show 512 * budget L K ^ 2 = 256 * budget L K ^ 2 * 2 * 1 ^ 2 by ring,
    show Real.exp (4*budget L K) = Real.exp (4*budget L K*1) by rw [mul_one]]
  gcongr

lemma Tested.shift_cost (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hs : 4 ≤ s) (hm : m ≤ n) (hn : n-m ≤ L)
    (i : ι) (hc : ‖c‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖deriv (F.moved t p s m n x i c) 0‖ ≤ variationCost L K / s := by
  have H := norm_difference_of_paths (F.moved_diff t p s m n x i c)
    (differentiable_const (F.model t p s m n x)) (D:=variationCost L K / s) ?_
  · simpa using H
  intro w hw'
  refine h.variation hw hR hs hm hn ?_ (fun _ => by norm_num) hx
  intro a
  by_cases he : a = i
  · rw [he,insert,Function.update_self]
    refine (norm_add_le ..).trans ?_
    rw [norm_one,norm_mul]
    linarith [mul_le_mul hc hw' (norm_nonneg _) (by norm_num)]
  · simp [insert,Function.update_of_ne he]

lemma Tested.end_cost (h : F.Tested t r) (hw : F.Windows t L K)
    (hR : Ready L K b p s) (hs : 4 ≤ s) (hm : m ≤ n) (hn : n-m ≤ L)
    (i : ι) (hc : ‖c‖ ≤ 1) (hx : ‖x‖ < b) :
    ‖F.incoming t p s m n x i c‖ ≤ 2 * variationCost L K / s ∧
    ‖F.outgoing t p s m n x i c‖ ≤ 2 * variationCost L K / s := by
  have hi := (near_inverse (h.model_near hw hR hm hn hx)).2
  have he := h.shift_cost hw hR hs hm hn i hc (hx.le.trans hR.small)
  have hv := variationCost_nonneg L K
  exact ⟨(norm_mul_le ..).trans ((mul_le_mul hi he (norm_nonneg _) (by norm_num)).trans_eq
    (by ring)),(norm_mul_le ..).trans ((mul_le_mul he hi (norm_nonneg _) (by positivity)).trans_eq
    (by ring))⟩

end Cartesian.Family
end Kpz.Yangian.Corrected
