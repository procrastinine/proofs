module

public import Quench.Rapidities.PrimitiveLimit

/-!
# A translation-invariant estimate before any tail integrability
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {D A : ℝ → ℝ}

/-- Translates of a single bounded interval. The supremum below is finite
for every bounded test, before we know the test is integrable. -/
def localMass (D : ℝ → ℝ) (a b t : ℝ) := ∫ x in Set.Ioc a b, ‖D (x-t)‖

theorem bounded_interval (hm : Measurable D) (hb : ∀ x, ‖D x‖ ≤ 1) (a b : ℝ) :
    IntegrableOn D (Set.Ioc a b) := by
  have h : IntegrableOn (fun _x => (1:ℝ)) (Set.Ioc a b) volume :=
    integrableOn_const (by simp)
  exact h.mono' hm.aestronglyMeasurable (.of_forall hb)

theorem localMass_bdd (hm : Measurable D) (hb : ∀ x, ‖D x‖ ≤ 1) (a b : ℝ) :
    BddAbove (Set.range (localMass D a b)) := by
  refine ⟨∫ _x in Set.Ioc a b, (1:ℝ),?_⟩
  rintro _ ⟨t,rfl⟩
  have hi := bounded_interval (hm.comp (measurable_id.sub (measurable_const (a := t))))
    (fun _ => hb _) a b
  exact integral_mono hi.norm (integrableOn_const (by simp)) (fun _ => hb _)

theorem scaled_rectangle (hr : Integrable R) (hm : Measurable D)
    (hb : ∀ x, ‖D x‖ ≤ 1) (a b t : ℝ) :
    Integrable (fun w : ℝ × ℝ => ‖R w.2‖ * ‖D (w.1-t-w.2)‖)
      ((volume.restrict (Set.Ioc a b)).prod volume) := by
  have hi : Integrable (fun _x => (1:ℝ)) (volume.restrict (Set.Ioc a b)) :=
    integrableOn_const (by simp)
  have hj := hi.mul_prod hr.norm
  simp only [one_mul] at hj
  exact hj.mul_bdd (hm.comp ((measurable_fst.sub measurable_const).sub
    measurable_snd)).norm.aestronglyMeasurable (.of_forall fun _ => by rw [norm_norm];exact hb _)

theorem localMass_convolution (hr : Integrable R) (hm : Measurable D)
    (hb : ∀ x, ‖D x‖ ≤ 1) (a b t : ℝ) :
    (∫ x in Set.Ioc a b, ∫ s, ‖R s‖ * ‖D (x-t-s)‖) ≤
      (∫ s, ‖R s‖) * (⨆ u, localMass D a b u) := by
  have hi := scaled_rectangle hr hm hb a b t
  rw [← integral_prod _ hi,integral_prod_symm _ hi,← integral_mul_const]
  refine integral_mono hi.integral_prod_right (hr.norm.mul_const _) fun s => ?_
  change (∫ x in Set.Ioc a b, ‖R s‖ * ‖D (x-t-s)‖) ≤ _
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simp_rw [sub_sub]
  exact le_ciSup (localMass_bdd hm hb a b) (t+s)

theorem localMass_bound (hr : Integrable R) (hm : Measurable D)
    (hb : ∀ x, ‖D x‖ ≤ 1) (ha : Integrable A)
    (he : ∀ x, D x = A x + ∫ s, R s * D (x-s)) (a b t : ℝ) :
    localMass D a b t ≤ (∫ x, ‖A x‖) + (∫ s, ‖R s‖) * (⨆ u, localMass D a b u) := by
  have hi := bounded_interval (hm.comp (measurable_id.sub (measurable_const (a := t))))
    (fun _ => hb _) a b
  have hj := (ha.comp_sub_right t).norm.integrableOn (s := Set.Ioc a b)
  have hk := (scaled_rectangle hr hm hb a b t).integral_prod_left
  have ht : (∫ x in Set.Ioc a b, ‖A (x-t)‖) ≤ ∫ x, ‖A x‖ := by
    rw [← integral_sub_right_eq_self (fun x => ‖A x‖) t]
    exact setIntegral_le_integral (ha.comp_sub_right t).norm (.of_forall fun _ => norm_nonneg _)
  refine le_trans ?_ (add_le_add ht (localMass_convolution hr hm hb a b t))
  rw [← integral_add hj hk]
  refine integral_mono hi.norm (hj.add hk) fun x => ?_
  change ‖D (x-t)‖ ≤ ‖A (x-t)‖ + ∫ s, ‖R s‖ * ‖D (x-t-s)‖
  rw [he (x-t)]
  simp_rw [← norm_mul]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_integral_le_integral_norm _))

/-- A spatial convolution with absolute mass below one cannot hide a
nonintegrable bounded solution of an inhomogeneous integral equation. -/
theorem integrable_of_dressing (hr : Integrable R) (hr' : (∫ s, ‖R s‖) < 1)
    (hm : Measurable D) (hb : ∀ x, ‖D x‖ ≤ 1) (ha : Integrable A)
    (he : ∀ x, D x = A x + ∫ s, R s * D (x-s)) : Integrable D := by
  refine integrable_of_intervalIntegral_norm_bounded ((∫ x, ‖A x‖)/(1-(∫ s, ‖R s‖)))
    (fun _ => bounded_interval hm hb _ _) tendsto_neg_atTop_atBot tendsto_id ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  let M := ⨆ u, localMass D (-t) t u
  have hu : M ≤ (∫ x, ‖A x‖) + (∫ s, ‖R s‖)*M :=
    ciSup_le (fun u => localMass_bound hr hm hb ha he _ _ u)
  have hv : localMass D (-t) t 0 ≤ M := le_ciSup (localMass_bdd hm hb _ _) 0
  change (∫ x in (-t)..t, ‖D x‖) ≤ _
  rw [intervalIntegral.integral_of_le (neg_le_self ht)]
  simp only [localMass,sub_zero] at hv
  exact hv.trans ((le_div_iff₀ (sub_pos.mpr hr')).mpr (by linarith))

end Quench.Bethe
end
