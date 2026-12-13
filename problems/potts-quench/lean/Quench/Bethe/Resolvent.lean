module

public import Quench.Bethe.CriticalFamily
public import Quench.Rapidities.Jacobian

/-!
# Resolvent and crossing identity for the actual finite equations
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe

open MeasureTheory Set Real
open scoped ComplexConjugate


variable {γ : ℝ} {n : ℕ} {u : Fin n → ℝ} {p : ℝ × ℝ}

theorem phaseAngle_abs (γ a x : ℝ) : |phaseAngle γ a x| ≤ 1/2 := by
  unfold phaseAngle
  rw [abs_div,abs_of_pos pi_pos,div_le_iff₀ pi_pos]
  have h (t : ℝ) : |arctan t| ≤ 1/2*π := by
    apply abs_le.mpr
    constructor <;> linarith [neg_pi_div_two_lt_arctan t,arctan_lt_pi_div_two t]
  apply h

theorem ray_bound (γ : ℝ) (u : Fin n → ℝ) (x : ℝ) : |ray γ u x| ≤ 3*n/2 := by
  unfold ray counting
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*(n:ℝ) by positivity)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (phaseAngle_abs _ _ _) (by positivity))
    ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun j _ => phaseAngle_abs γ 1 (x-u j))))).trans
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

/-- At fixed size no bound on the rapidities is needed. Rescale the
bounded discrepancy for the convolution estimate. -/
theorem ray_resolvent (hg : γ ∈ Set.Icc 0 (π/2)) (u : Fin n → ℝ) :
    Integrable (discrepancy u (ray γ u)) ∧
    ∀ x, ray γ u x = 2*(n:ℝ)*cumulative x +
      ∫ y, smoothing (phaseP γ) (x-y) * discrepancy u (ray γ u) y := by
  let c := 2*(n:ℝ)+1
  have hc : 0 < c := by unfold c; positivity
  let D := discrepancy u (ray γ u)
  let d := fun y => D y/c
  let z := fun y => ray γ u y/c
  let R := smoothing (phaseP γ)
  have h := critical_kernel hg.1 hg.2
  have hd : Measurable d := ((ray_diff hg u).continuous.measurable.sub
    (count_measurable u)).div_const _
  have hb : ∀ x, ‖d x‖ ≤ 1 := by
    intro x
    unfold d
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hc,div_le_one hc]
    unfold c D discrepancy
    exact (abs_sub _ _).trans (by linarith [ray_bound γ u x,count_bound u x])
  have ht : Tendsto d atTop (𝓝 0) := by
    have he := (ray_top hg u).sub
      (tendsto_const_nhds.congr' ((count_top u).mono fun _ h => h.symm))
    simpa [d,D,discrepancy] using he.div_const c
  have hz : Tendsto z atTop (𝓝 (2*n/c/4)) := by
    rw [show 2*(n:ℝ)/c/4=n/2/c by ring]
    exact (ray_top hg u).div_const c
  have hs (t : ℝ) : HasDerivAt z (2*n/c*density t + remainder R d t) t := by
    have h1 := (phaseDressing γ hg.1 hg.2).dressed_slope u (ray γ u)
      (ray_deriv hg u) (ray_bound γ u) t
    convert ((ray_diff hg u t).hasDerivAt.div_const c) using 1
    rw [h1]
    simp only [remainder,R,d,D,← mul_div_assoc,integral_div]
    ring
  have he := dressed_from_tail h.resolvent h.smooth h.derivative hd hb ht hz hs
  have hn : (∫ s, ‖R s‖) < 1 := by
    have hp := phase_positive hg
    simp_rw [R,norm_of_nonneg (hp.nonneg _),h.mass]
    linarith [h.half hp]
  have hi : Integrable d := by
    refine integrable_of_dressing h.resolvent hn hd hb ((free_integrable u).div_const c) ?_
    intro x
    have hh := he x
    rw [convolution_flip d R x] at hh
    change (ray γ u x - count u x)/c = (2*n*cumulative x-count u x) / c + _
    unfold z at hh
    linear_combination hh
  refine ⟨?_,fun x => ?_⟩
  · convert hi.mul_const c using 1
    ext1 x
    exact (div_mul_cancel₀ _ hc.ne').symm
  · have hx := he x
    simp only [z,d,D,← mul_div_assoc,integral_div] at hx
    field_simp at hx
    exact hx

theorem ray_crossing (h : Good p u) (hp : p ∈ region)
    {x : ℝ} {j : Fin n} (he : ray p.1 u x = quantum j + p.2) : 0 < deriv (ray p.1 u) x :=
  h.crossing hp (phaseDressing p.1 hp.1.1 hp.1.2) he

end Quench.Bethe
end
