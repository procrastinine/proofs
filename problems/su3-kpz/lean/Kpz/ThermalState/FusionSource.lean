import Kpz.ThermalState.FusionPole
import Kpz.ThermalState.FusionConcavity

/-!
# No nonzero hierarchy direction can cancel the physical source
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


open ThermalHierarchy

/-- A real function with holomorphic extension across the upper strip. -/
def Extends (f : ℝ → ℝ) : Prop :=
  ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H half ∧ ∀ u : ℝ, H u = (f u : ℂ)

lemma source_singular {m : Family d} {i : RowIndex d} {G : ℂ → ℂ}
    (h : Pole (m i) 0 G) {c : Flows} (hc : c ≠ 0) :
    ¬ Extends (source m c i) := by
  rintro ⟨W,hW,hw⟩
  have hn := Finsupp.support_nonempty_iff.mpr hc
  let M := c.support.max' hn
  have hm : M ∈ c.support := Finset.max'_mem _ _
  choose H hH using h.higher
  let A := fun z : ℂ => (z-tip)^(M+1) * W z
  let R := fun n (z : ℂ) => (c n:ℂ) * ((-1:ℂ)^n * ((z-tip)^(M-n) * H n z))
  have ha : AnalyticOnNhd ℂ A half := by
    intro z hz
    exact ((analyticAt_id.sub analyticAt_const).pow _).mul (hW z hz)
  have hr : AnalyticOnNhd ℂ (fun z => ∑ n ∈ c.support, R n z) half := by
    intro z hz
    exact Finset.analyticAt_fun_sum c.support fun n _ =>
      analyticAt_const.mul (analyticAt_const.mul
        (((analyticAt_id.sub analyticAt_const).pow _).mul ((hH n).numerator z hz)))
  have he (u : ℝ) : A u = ∑ n ∈ c.support, R n u := by
    rw [show A u = ((u:ℂ)-tip)^(M+1) * W u from rfl,hw,source_coord,
      Complex.ofReal_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hx : M-n + (n+1) = M+1 := by
      have hle : n ≤ M := Finset.le_max' _ _ hn
      omega
    have hd : iteratedDeriv n (m i) (u:ℂ) =
        ((iteratedDeriv n (m i) (u:ℂ)).re : ℂ) :=
      Complex.ext rfl ((hH n).real u)
    unfold R
    rw [(hH n).value,← mul_assoc _ (_ ^ (n+1)),← pow_add,hx]
    push_cast
    rw [← hd]
    ring
  have hh := half_identity ha hr he
  rw [Finset.sum_eq_single M] at hh
  · have hx := Finsupp.mem_support_iff.mp hm
    simp [A,R,hx,(hH M).nonzero] at hh
  · intro j hj hne
    have ht : j < M := lt_of_le_of_ne (Finset.le_max' _ _ hj) hne
    simp [R,zero_pow (Nat.sub_pos_of_lt ht).ne']
  · exact fun hn => (hn hm).elim

lemma Regular.first_real {Z : ℝ → Family d} (h : Regular Z)
    (t : ℝ) (i : RowIndex d) (u : ℝ) :
    Fusion.first Z t i u = (realPart (Fusion.first Z t) i u : ℂ) := by
  have hr : (variation Z t i u).im = 0 :=
    zero_imag_deriv (h.holomorphic.derivative t i (inside_real u))
      (fun x => (h.positive x i u).2)
  refine Complex.ext rfl ?_
  simp [Fusion.first,Complex.div_im,hr,(h.positive t i u).2]

lemma source_visible {m : Family d} {i : RowIndex d} {G : ℂ → ℂ}
    (h : Pole (m i) 0 G) {c : Flows} (hc : c ≠ 0)
    {Z : ℝ → Family d} (hz : Regular Z) (t : ℝ) :
    ∃ u : ℝ, tilt (realPart (first Z t)) (source m c) i u ≠ 0 := by
  by_contra! hn
  apply source_singular h hc
  let F := fun (S : Finset (RowIndex d)) (z : ℂ) => ∑ j ∈ S, first Z t j z
  have ha (S : Finset (RowIndex d)) : AnalyticOnNhd ℂ (F S) half := by
    intro z hx
    exact Finset.analyticAt_fun_sum _ fun j _ => hz.first.slice t j (half_inside hx)
  refine ⟨fun z => F (H i) z - F (V i) z,fun z hx => (ha _ z hx).sub (ha _ z hx),?_⟩
  intro u
  have he : source m c i u =
      horizontal (realPart (first Z t)) i u - vertical (realPart (first Z t)) i u := by
    have h₀ := hn u
    unfold tilt at h₀
    linarith
  rw [he,Complex.ofReal_sub,horizontal,vertical,Complex.ofReal_sum,Complex.ofReal_sum]
  simp only [F,← hz.first_real]

theorem strict_flow {m : Family d} {i : RowIndex d} {G : ℂ → ℂ}
    (h : Pole (m i) 0 G) {a c : Flows} (hc : c ≠ 0)
    {Z : ℝ → Family d} (hz : Regular Z)
    (he : ∀ t, Equation (Z t) (source m (a+t • c)))
    (t : ℝ)
    (ht : Small (tilt (logarithm (Z t)) (source m (a+t • c))))
    {J : ℝ} (hd : Expansion (second Z t) J) :
    0 < J := by
  simp only [source_line] at he ht
  exact strict_curvature hz he t ht hd ⟨i,source_visible h hc hz t⟩

end Kpz.ThermalState.Fusion
