module

public import Kpz.Profile.WaveAngleLift

/-!
# Recentring an angular estimate

An affine change of the shift that fixes the strip edge preserves
the ratio used to estimate chord lengths. Consequently a lift on
any subinterval obeys the same defect inequality, relative to the
argument at the left endpoint of the interval.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace Kpz.Profile.Cut.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {K T b : ℝ} {H : Ω → ℝ → ℝ}

def IntervalControl (μ : Measure Ω) (H : Ω → ℝ → ℝ) (K b T : ℝ) : Prop :=
  ∀ x y : ℝ, b ≤ x → x < y → y ≤ T → Increment μ H K x y

lemma chord_offset (x y z : ℝ) : ‖unit (y-z)-unit (x-z)‖ = ‖unit y-unit x‖ := by
  rw [← chord,sub_sub_sub_cancel_right,chord]

lemma IntervalControl.restrict {u : ℝ} (h : IntervalControl μ H K b T)
    (hu : u ≤ T) : IntervalControl μ H K b u :=
  fun x y hx hy h' => h x y hx hy (h'.trans hu)

lemma IntervalControl.endpoint (h : IntervalControl μ H K b T)
    (hK : 0 ≤ K) (hb : b ≤ T) (hT : T < 1) :
    Integrable (fun w => ‖unit (H w T)-unit (H w b)‖^2) μ ∧
      ∫ w, ‖unit (H w T)-unit (H w b)‖^2 ∂μ ≤ K := by
  rcases hb.eq_or_lt with he|he
  · subst b
    simp [hK]
  obtain ⟨hi,hv⟩ := h b T le_rfl he le_rfl
  exact ⟨hi,hv.trans (mul_le_of_le_one_right hK (pow_le_one₀
    (ratio_pos he hT).le (ratio_le_one he hT)))⟩

theorem IntervalControl.bound (h : IntervalControl μ H K b T)
    (hK : 0 ≤ K) (hb : 0 ≤ b) (hbT : b ≤ T) (hT : T < 1)
    (hm : ∀ t, Measurable (fun w => H w t))
    (hc : ∀ w, ContinuousOn (H w) (Icc 0 T)) :
    Integrable (fun w => defect (H w T-H w b)) μ ∧
      ∫ w, |defect (H w T-H w b)| ∂μ ≤ 3*K*(Real.log (1-b)-Real.log (1-T)) := by
  rcases hbT.eq_or_lt with he|he
  · subst b
    simp
  let g := fun x => b+(1-b)*x
  let r := (T-b)/(1-b)
  have hp : 0 < 1-b := by linarith
  have hr : 0 < r := div_pos (sub_pos.mpr he) hp
  have hr' : r < 1 := (div_lt_one hp).mpr (by linarith)
  have g₀ : g 0 = b := by simp [g]
  have g₁ : g r = T := by unfold g r; field_simp; ring
  have g' : StrictMono g := fun x y hxy =>
    add_lt_add_right (mul_lt_mul_of_pos_left hxy hp) b
  let F := fun w x => H w (g x)-H w b
  have hF : IntervalControl μ F K 0 r := by
    intro x y hx hxy hy
    obtain ⟨hi,hv⟩ := h (g x) (g y) (g₀.symm.le.trans (g'.monotone hx))
      (g' hxy) ((g'.monotone hy).trans g₁.le)
    have hρ : ratio (g x) (g y) = ratio x y := by
      have e₁ : g y-g x = (1-b)*(y-x) := by unfold g; ring
      have e₂ : 2-g x-g y = (1-b)*(2-x-y) := by unfold g; ring
      rw [ratio,ratio,e₁,e₂,mul_div_mul_left _ _ hp.ne']
    simp only [F,Increment,chord_offset]
    exact ⟨hi,hρ ▸ hv⟩
  have hcont (w : Ω) : ContinuousOn (F w) (Icc 0 r) := by
    have hg : Continuous g := by unfold g; fun_prop
    exact ((hc w).comp hg.continuousOn (fun x (hx : x ∈ Icc 0 r) =>
      ⟨hb.trans (g₀.symm.le.trans (g'.monotone hx.1)),
        (g'.monotone hx.2).trans g₁.le⟩)).sub continuousOn_const
  have hl := lift (μ := μ) (H := F) hK hr hr' ((hm _).sub (hm _))
    (.of_forall hcont) (fun w => by simp [F,g₀])
    (fun n j hj hpos => hF _ _ le_rfl hpos
      ((mesh_order hr hj).2.1.le.trans (mesh_order hr hj).2.2))
    (fun n j hj => hF _ _ (mesh_order hr hj).1 (mesh_order hr hj).2.1
      (mesh_order hr hj).2.2)
  have hlog : -Real.log (1-r) = Real.log (1-b)-Real.log (1-T) := by
    rw [show 1-r = (1-T)/(1-b) by unfold r; field_simp; ring,
      Real.log_div (by linarith) hp.ne']
    ring
  simpa only [F,g₁,hlog] using hl

end Kpz.Profile.Cut.Angle
