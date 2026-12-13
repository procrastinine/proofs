module

public import Quench.Rapidities.Symmetry

/-!
# Weak convergence with two marked coordinates
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

variable {ι : Type*} {l : Filter ι} {D : ι → ℝ → ℝ} {J : ℝ × ℝ → ℝ}

theorem oneMark_limit (hj : Integrable J (volume.prod volume))
    (hd : ∀ᶠ i in l, Measurable (D i) ∧ ∀ x, ‖D i x‖ ≤ 1)
    (hw : ∀ f : ℝ → ℝ, Integrable f →
      Tendsto (fun i => ∫ x, f x * D i x) l (𝓝 ((∫ x, f x) * c))) :
    Tendsto (fun i => oneMark J (D i)) l (𝓝 ((∫ w, J w ∂volume.prod volume) * c)) := by
  rw [integral_prod_symm _ hj]
  refine (hw _ hj.integral_prod_right).congr' ?_
  filter_upwards [hd] with i hi
  have ht : Integrable (fun w => J w * D i w.2) (volume.prod volume) :=
    hj.mul_bdd (hi.1.comp measurable_snd).aestronglyMeasurable (.of_forall fun _ => hi.2 _)
  rw [oneMark,integral_prod_symm _ ht]
  simp only [integral_mul_const]

/-- In the inner variable the convergence is weak. Its error converges
strongly in the outer variable, so a second bounded mark costs nothing. -/
theorem twoMarks_limit [l.IsCountablyGenerated] (hj : Integrable J (volume.prod volume))
    (hd : ∀ᶠ i in l, Measurable (D i) ∧ ∀ x, ‖D i x‖ ≤ 1)
    (hw : ∀ f : ℝ → ℝ, Integrable f →
      Tendsto (fun i => ∫ x, f x * D i x) l (𝓝 ((∫ x, f x) * c))) :
    Tendsto (fun i => twoMarks J (D i)) l (𝓝 ((∫ w, J w ∂volume.prod volume) * c^2)) := by
  let q (x : ℝ) := ∫ y, J (x,y)
  let t (i : ι) (x : ℝ) := ∫ y, J (x,y) * D i y
  let err (i : ι) (x : ℝ) := (t i x - q x*c) * D i x
  have hq : Integrable q := hj.integral_prod_left
  have ht : ∀ᶠ i in l, Integrable (fun w => J w * D i w.2) (volume.prod volume) :=
    hd.mono fun _ hi =>
      hj.mul_bdd (hi.1.comp measurable_snd).aestronglyMeasurable (.of_forall fun _ => hi.2 _)
  have hi : ∀ᶠ i in l, Integrable (err i) := by
    filter_upwards [hd,ht] with i h₀ h₁
    exact (h₁.integral_prod_left.sub (hq.mul_const c)).mul_bdd
      h₀.1.aestronglyMeasurable (.of_forall h₀.2)
  have hlim : Tendsto (fun i => ∫ x, err i x) l (𝓝 0) := by
    have he : (0:ℝ) = ∫ _x : ℝ, (0:ℝ) := by simp
    rw [he]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => (∫ y, ‖J (x,y)‖) * (1+‖c‖))
      (hi.mono fun _ hi => hi.aestronglyMeasurable) ?_
      (hj.norm.integral_prod_left.mul_const _) ?_
    · filter_upwards [hd] with i h₀
      filter_upwards [hj.prod_right_ae] with x hx
      refine norm_product_one ?_ (h₀.2 _)
      rw [mul_add,mul_one]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · have hi := hx.mul_bdd h₀.1.aestronglyMeasurable (.of_forall h₀.2)
        exact (norm_integral_le_integral_norm _).trans (integral_mono hi.norm hx.norm
          (fun y => norm_product_one le_rfl (h₀.2 _)))
      · exact norm_product (norm_integral_le_integral_norm _) le_rfl
    · filter_upwards [hj.prod_right_ae] with x hx
      have h₀ : Tendsto (fun i => t i x - q x*c) l (𝓝 0) := by
        simpa only [sub_self] using (hw _ hx).sub_const ((∫ y, J (x,y))*c)
      exact h₀.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
        (hd.mono (fun _ hi => hi.2 x)))
  have he : (∫ w, J w ∂volume.prod volume) * c^2 = 0 + (∫ x, q x) * c * c := by
    rw [integral_prod _ hj]
    unfold q
    ring
  rw [he]
  refine (hlim.add ((hw q hq).mul_const c)).congr' ?_
  filter_upwards [hd,ht,hi] with i h₀ h₁ h₂
  have hu : Integrable (fun w => J w * D i w.2 * D i w.1) (volume.prod volume) :=
    h₁.mul_bdd (h₀.1.comp measurable_fst).aestronglyMeasurable
    (.of_forall fun w => h₀.2 w.1)
  have hv := hq.mul_bdd h₀.1.aestronglyMeasurable (.of_forall h₀.2)
  rw [twoMarks,integral_prod _ hu,← integral_mul_const,← integral_add h₂ (hv.mul_const c)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [err,t,integral_mul_const]
  ring

end Quench.Bethe
end
