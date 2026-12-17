import Kpz.ThermalState.FusionAsymptotic

/-!
# Uniform decay of the source for every finite flow
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


theorem Orbit.order {f : ScalarField} {c : ℂ} (h : Orbit d f c) :
    Fraction 4 (reduced d f) := by
  induction h with
  | zero => exact (Fraction.zero 4).congr (Large.of_forall fun _ _ => by simp [reduced])
  | seed a =>
    have h := (pair_order (tip*a.val)).mul (pair_order (tip*((a.val:ℂ)+2)))
    exact (h.left.smul (d:ℂ)⁻¹).congr ((reduced_seed a).mono fun _ _ he => he.symm)
  | add _ _ hi hj =>
    exact (hi.add hj).congr (Large.of_forall fun n z => by simp [reduced];ring)
  | smul _ c hi =>
    exact (hi.smul c).congr (Large.of_forall fun n z => by simp [reduced];ring)
  | shift _ v hi =>
    exact (hi.shift 0 v).congr (Large.of_forall fun _ _ => rfl)

lemma TailBound.tendsto {f : ScalarField} {j : ℕ} (h : TailBound (4+j) f) :
    Tendsto (fun x : ℕ × ℝ => f x.1 x.2) widths (𝓝 0) := by
  obtain ⟨C,L,hC,hL⟩ := h
  have hw : Tendsto Prod.fst widths atTop := tendsto_comap
  have ht := (inverseSquare_zero.comp hw).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [(width_limit.comp hw).eventually (eventually_ge_atTop L)] with x hx
  have hu := extent_width x.1 (x.2:ℂ)
  have hl : L ≤ extent x.1 (x.2:ℂ) := le_trans hx hu
  have hn : cone x.1 (x.2:ℂ) := by simp [cone,extent]; positivity
  refine (hL x.1 _ hn hl).1.trans ?_
  change _ ≤ C*inverseSquare x.1
  have h₁ : (1:ℝ) ≤ x.1+1 := by simp
  have he : 1 ≤ extent x.1 (x.2:ℂ) := h₁.trans hu
  have hd : ((x.1:ℝ)+1)^4 ≤ extent x.1 (x.2:ℂ) ^ (4+j) :=
    (pow_le_pow_left₀ (by positivity) hu _).trans (pow_le_pow_right₀ he (by omega))
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hd).trans_eq ?_
  unfold inverseSquare
  field_simp

theorem LaplaceData.decay {X : Layers d} {M : Means} {b m : ℕ}
    (h : LaplaceData X M b m) (he : TraceRelation d M) (hd : 2 ≤ d) (hb : b < d)
    (a : Jet.Plane d) (j : ℕ) :
    TailBound (4+j) (fun n => iteratedDeriv j (view X a n)) := by
  have hr := ((h.total he hd hb a).order).mass_derivative a j
  simp only [restore] at hr
  exact hr

open ThermalHierarchy in
theorem small_source {F : Family d}
    (h : ∀ a : Jet.Plane d, ∀ j : ℕ,
      TailBound (4+j) (fun n => iteratedDeriv j (F (a,n)))) (c : Flows) :
    Small (source F c) := by
  intro a
  simp only [source_coord]
  have he (j : ℕ) (_ : j ∈ c.support) :=
    ((Complex.continuous_re.tendsto _ |>.comp (h a j).tendsto).const_mul
      ((-1:ℝ)^j)).const_mul (c j)
  simpa only [Function.comp_def,Complex.zero_re,mul_zero,Finset.sum_const_zero]
    using tendsto_finsetSum c.support he

end Kpz.ThermalState.Fusion
