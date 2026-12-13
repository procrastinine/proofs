module

public import Kpz.Profile.WaveUniformFixed

/-!
# Separating finitely many rapidities

Adding a small multiple of each index to its rapidity makes the
rapidities pairwise distinct. For a list of unit multipliers, continuity
of each entry in the integrated squared chord gives continuity of the
product, even when the limiting list has repeated entries.
-/

@[expose] public section

noncomputable section

open Real Filter Set MeasureTheory
open scoped Topology

namespace Kpz.Headline.Static

variable {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]

def moved (u : Fin m → ℝ) (e : ℝ) (i : Fin m) := u i + e*i.val

lemma moved_tendsto (u : Fin m → ℝ) (i : Fin m) :
    Tendsto (fun e => moved u e i) (𝓝 0) (𝓝 (u i)) := by
  have h : Continuous fun e => moved u e i := by unfold moved; fun_prop
  simpa [moved] using h.tendsto 0

theorem moved_injective (u : Fin m → ℝ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Function.Injective (moved u e) := by
  have h : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i j, moved u e i = moved u e j → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : u i = u j
    · filter_upwards [self_mem_nhdsWithin] with e he heq
      apply Fin.ext
      have he₀ : 0 < e := he
      rw [moved,moved,h] at heq
      exact_mod_cast mul_left_cancel₀ he₀.ne' (add_left_cancel heq)
    have hne := ((moved_tendsto u i).sub (moved_tendsto u j)).eventually
      (eventually_ne_nhds (sub_ne_zero.mpr h))
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds hne] with e he heq
    exact absurd (sub_eq_zero.mpr heq) he
  exact h.mono fun _ he _ _ h' => he _ _ h'

def perturbed (F : Ω → Fin m → ℝ → ℂ) (u : Fin m → ℝ) (L : List (Fin m)) (e : ℝ)
    (y : Ω) := (L.map fun i => F y i (moved u e i)).prod

omit [MeasurableSpace Ω] in
lemma perturbed_unit {F : Ω → Fin m → ℝ → ℂ}
    (hu : ∀ y i b, ‖F y i b‖ = 1) (u : Fin m → ℝ) (L : List (Fin m))
    (e : ℝ) (y : Ω) : ‖perturbed F u L e y‖ = 1 := by
  induction L with
  | nil => simp [perturbed]
  | cons i L ih =>
    change ‖F y i _ * perturbed F u L e y‖ = _
    rw [norm_mul,hu,ih,mul_one]

lemma perturbed_measurable {F : Ω → Fin m → ℝ → ℂ}
    (hm : ∀ i b, Measurable (fun y => F y i b)) (u : Fin m → ℝ) (L : List (Fin m))
    (e : ℝ) : Measurable (perturbed F u L e) := by
  induction L with
  | nil => exact measurable_const
  | cons i L ih => exact (hm i (moved u e i)).mul ih

lemma chord_product {a b c d : ℂ} (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) :
    ‖a*b-c*d‖^2 ≤ 2*‖a-c‖^2 + 2*‖b-d‖^2 := by
  have h := norm_sub_le_norm_sub_add_norm_sub (a*b) (c*b) (c*d)
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,hb,hc,mul_one,one_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (by nlinarith only [sq_nonneg (‖a-c‖-‖b-d‖)])

theorem perturbed_continuous (μ : Measure Ω) (F : Ω → Fin m → ℝ → ℂ)
    (u : Fin m → ℝ) (L : List (Fin m)) (hu : ∀ y i b, ‖F y i b‖ = 1)
    (hm : ∀ i b, Measurable (fun y => F y i b))
    (hi : ∀ i b, Integrable (fun y => ‖F y i b - F y i (u i)‖^2) μ)
    (hc : ∀ i, Tendsto (fun b => ∫ y, ‖F y i b - F y i (u i)‖^2 ∂μ) (𝓝 (u i)) (𝓝 0)) :
    let g := fun e y => ‖perturbed F u L e y-perturbed F u L 0 y‖^2
    (∀ e, Integrable (g e) μ) ∧
      Tendsto (fun e => ∫ y, g e y ∂μ) (𝓝 0) (𝓝 0) := by
  induction L with
  | nil => simp [perturbed]
  | cons i L ih =>
    intro g
    let f := fun e y => ‖F y i (moved u e i)-F y i (u i)‖^2
    let h := fun e y => ‖perturbed F u L e y-perturbed F u L 0 y‖^2
    let a := fun e y => 2*f e y + 2*h e y
    have ha (e) : Integrable (a e) μ :=
      ((hi i (moved u e i)).const_mul _).add ((ih.1 e).const_mul _)
    have hb (e y) : g e y ≤ a e y := by
      change ‖F y i (moved u e i)*perturbed F u L e y -
        F y i (moved u 0 i)*perturbed F u L 0 y‖^2 ≤ _
      rw [show moved u 0 i = u i by simp [moved]]
      exact chord_product (perturbed_unit hu u L e y) (hu y i _)
    have hi' (e) : Integrable (g e) μ := by
      have hme : Measurable (g e) :=
        ((perturbed_measurable hm u (i::L) e).sub
          (perturbed_measurable hm u (i::L) 0)).norm.pow_const 2
      refine (ha e).mono' hme.aestronglyMeasurable (.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (by unfold g; positivity)]
      exact hb e y
    refine ⟨hi',squeeze_zero (fun e => integral_nonneg fun _ => sq_nonneg _)
      (fun e => integral_mono (hi' e) (ha e) (hb e)) ?_⟩
    have hl := (((hc i).comp (moved_tendsto u i)).const_mul 2).add (ih.2.const_mul 2)
    rw [mul_zero,add_zero] at hl
    refine hl.congr' (.of_forall fun e => ?_)
    change _ = ∫ y, 2*f e y+2*h e y ∂μ
    rw [integral_add ((hi i _).const_mul _) ((ih.1 e).const_mul _),
      integral_const_mul,integral_const_mul]
    rfl

end Kpz.Headline.Static
