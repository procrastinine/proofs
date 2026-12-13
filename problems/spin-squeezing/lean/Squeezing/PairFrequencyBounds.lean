module

public import Squeezing.PairFrequencyLimit

@[expose] public section

/-!
# Uniform comparison of duration and variance at finite size

Bounding the duration by an integral works at every mesh. In the
opposite direction, samples up to unit rescaled frequency ensure a
lower bound as soon as the mesh is at most one half. These estimates
also cover bounded observation times.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency

open Filter MeasureTheory Set
open scoped Topology

variable {d : ℕ} {h N γ W g t : ℝ} {f E : ℝ → ℝ}

theorem sample_integrable (d : ℕ) (hh : 0 < h) (he : Envelope f E) :
    IntegrableOn (sample d h f) (Ioi 0) := by
  apply Integrable.mono' he.integrable (sample_measurable _ _ _).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact sample_bound d hh he hx

theorem cap_sum_upper (d : ℕ) (hh : 0 < h) (hγ : 0 < γ) (hu : γ < 2) :
    sum d h (cap γ) ≤ 2/(2-γ) := by
  have he := cap_envelope hγ hu
  rw [←sample_integral d hh,←cap_integral hγ hu]
  exact setIntegral_mono_on (sample_integrable d hh he) he.integrable measurableSet_Ioi
    fun _ hx => (le_abs_self _).trans (sample_bound d hh he hx)

theorem shape_sum_lower (hh : 0 < h) (hmesh : h ≤ 1/2) (hwidth : 1 ≤ d*h)
    (hγ : 0 < γ) (hu : γ < 2) : 1/16 ≤ sum d h (shape γ) := by
  have hi := sample_integrable d hh (shape_envelope hγ hu)
  have hl : Ioc (0:ℝ) (1/2) ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have he (x : ℝ) (hx : x ∈ Ioc (0:ℝ) (1/2)) : 1/8 ≤ sample d h (shape γ) x := by
    rw [sample_inside _ hh hx.1.le (by linarith [hx.2])]
    obtain ⟨h₁,h₂⟩ := right_bounds hh hx.1.le
    exact shape_lower hγ _ ⟨hx.1.trans_le h₁,by linarith [hx.2]⟩
  have hp (x : ℝ) : 0 ≤ sample d h (shape γ) x := Finset.sum_nonneg fun _ _ =>
    indicator_nonneg (fun _ _ => kernel_nonneg _) _
  have hb := setIntegral_mono_on
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (hi.mono_set hl) measurableSet_Ioc he
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left (by norm_num : (0:ℝ)≤1/2),
    smul_eq_mul] at hb
  rw [←sample_integral _ hh]
  exact (show (1:ℝ)/16 = 1/2*(1/8) by ring).le.trans (hb.trans
    (setIntegral_mono_set hi (Eventually.of_forall hp)
      (Eventually.of_forall fun _ hx => hl hx)))

theorem shape_sum_upper (d : ℕ) (hh : 0 < h) (hγ : 0 < γ) (hu : γ < 2) :
    sum d h (shape γ) ≤ 2*sum d h (cap γ) := by
  rw [sum,sum,mul_left_comm 2]
  apply mul_le_mul_of_nonneg_left _ hh.le
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hp : 0 < right h j.val := by unfold right; positivity
  exact (le_abs_self _).trans ((shape_envelope hγ hu).bounded _ _ hp le_rfl)

theorem cap_sum_lower (d : ℕ) (hh : 0 < h) (hmesh : h ≤ 1/2)
    (hγ : 0 < γ) (hu : γ < 2) :
    (2-γ)*sum d h (cap γ) ≤ 32*sum d h (shape γ) := by
  by_cases hw : 1 ≤ d*h
  · have ht := cap_sum_upper d hh hγ hu
    rw [le_div_iff₀ (sub_pos.mpr hu)] at ht
    linarith only [ht,shape_sum_lower hh hmesh hw hγ hu]
  rw [sum,sum,mul_left_comm (2-γ),mul_left_comm 32]
  apply mul_le_mul_of_nonneg_left _ hh.le
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hx : right h j.val ∈ Ioc (0:ℝ) 1 := by
    rw [right]
    exact ⟨by positivity,(mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt :
      (j.val:ℝ)+1 ≤ d) hh.le).trans (lt_of_not_ge hw).le⟩
  rw [cap_small hγ hx.1 hx.2]
  linarith only [hγ,shape_lower hγ _ hx]

theorem duration_upper (hN : 0 < N) (hd : 0 < d) (hγ : 0 < γ) (hu : γ < 2)
    (hW : 0 < W) (ht : 0 < t) :
    R2 N d γ W t ≤ 1 + duration γ W (2*d/N)*t^(2-γ) := by
  have he := R2_eq hN hd hγ hW ht
  rw [div_eq_iff (by positivity : t^(2-γ) ≠ 0),add_mul,div_mul_cancel₀ _ (by positivity)] at he
  rw [he,duration]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cap_sum_upper _ (mesh_pos hd γ hW ht) hγ hu) (by positivity)) (by positivity)) _

theorem comparison (hN : 0 < N) (hd : 0 < d) (hγ : 0 < γ) (hu : γ < 2)
    (hW : 0 < W) (g : ℝ) (ht : 0 < t) (hm : mesh d γ W t ≤ 1/2) :
    (2-γ)*g^2*(R2 N d γ W t-1) ≤ 32*D N d γ W g t ∧
    D N d γ W g t ≤ 2*g^2*(R2 N d γ W t-1) := by
  have hp := mesh_pos hd γ hW ht
  have he := R2_eq hN hd hγ hW ht
  have hf := D_eq hN hd hγ hW g ht
  rw [div_eq_iff (by positivity : t^(2-γ) ≠ 0),add_mul,div_mul_cancel₀ _ (by positivity)] at he
  rw [div_eq_iff (by positivity : t^(2-γ) ≠ 0)] at hf
  rw [he,hf,add_sub_cancel_left]
  constructor
  · linear_combination ((2*(d:ℝ)/N)/W^γ*g^2*t^(2-γ)) * cap_sum_lower d hp hm hγ hu
  · linear_combination ((2*(d:ℝ)/N)/W^γ*g^2*t^(2-γ)) * shape_sum_upper d hp hγ hu

end Squeezing.PairNoise.Frequency
