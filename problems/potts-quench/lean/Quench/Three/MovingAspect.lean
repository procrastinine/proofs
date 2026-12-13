module

public import Quench.Three.TorusLimit

/-!
# Convergence with a moving temperature and arbitrary integer lengths
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three

open Real Matrix Spectral Spatial

variable {a b t L : ℝ} {ι : Type*} {N : ι → ℕ} {f : Filter ι}

theorem torus_continuous (ha : 0 < a) : ContinuousAt torusLimit a := by
  have h₁ := Modular.count_summable (half_pos ha)
  have h₂ := Modular.count_summable (show 0 < a+1 by linarith)
  unfold ContinuousAt torusLimit Modular.transform
  simp only [Modular.Label.weight,Modular.Label.tilt,mul_zero,sinh_zero,cosh_zero,zero_mul,
    one_mul,add_zero]
  refine tendsto_tsum_of_dominated_convergence (h₁.add h₂) (fun i => ?_) ?_
  · exact ContinuousAt.tendsto (by fun_prop)
  filter_upwards [le_mem_nhds (half_lt_self ha),ge_mem_nhds (lt_add_one a)] with s hs ht
  intro i
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le)]
  rcases le_total 0 i.rate with hi|hi
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) hi)) (Nat.cast_nonneg _)
  exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonpos_right (neg_le_neg ht) hi)) (Nat.cast_nonneg _))

theorem scaledHeat_continuous (ha : 0 < a) : ContinuousAt scaledHeat a :=
  ContinuousAt.mul (by fun_prop) (torus_continuous ha)

theorem heat_moving {u : ι → ℝ} (hn : Tendsto N f atTop) (ha : 0 < a)
    (hu : Tendsto (fun i => u i / N i) f (𝓝 a)) :
    Tendsto (fun i => heatSize Colour ell (N i) (u i)) f (𝓝 (scaledHeat a)) := by
  have hp := hn.eventually (eventually_gt_atTop 0)
  have h := (scaledHeat_continuous ha).tendsto
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    have hd : ∀ᶠ t in 𝓝[>] a, b < scaledHeat t :=
      (h.eventually (lt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,ht,hb'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and hd).exists
    have ha' : a < t := ht
    filter_upwards [hp,hu.eventually_le_const ha',
      hn.eventually ((heat_all (ha.trans ha')).eventually (lt_mem_nhds hb'))] with i hi hi' h'
    exact lt_of_lt_of_le h' (heatSize_mono ell_pos.le ell_upper (N i)
      ((div_le_iff₀ (by positivity)).mp hi'))
  intro b hb
  have hd : ∀ᶠ t in 𝓝[<] a, 0 < t ∧ scaledHeat t < b :=
    ((lt_mem_nhds ha).and (h.eventually (gt_mem_nhds hb))).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht',hb'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and hd).exists
  have ha' : t < a := ht
  filter_upwards [hp,hu.eventually (le_mem_nhds ha'),
    hn.eventually ((heat_all ht').eventually (gt_mem_nhds hb'))] with i hi hi' h'
  exact lt_of_le_of_lt (heatSize_mono ell_pos.le ell_upper (N i)
    ((le_div_iff₀ (by positivity)).mp hi')) h'

theorem ring_moving {u : ι → ℝ} (hn : Tendsto N f atTop) (ha : 0 < a)
    (hu : Tendsto (fun i => u i / N i) f (𝓝 a)) :
    Tendsto (fun i => ring Colour (bulkEnergy Colour) (u i/velocity ell) (N i))
      f (𝓝 (torusLimit a)) := by
  have h := (hu.mul (vacuum_limit.comp hn)).rexp.mul (heat_moving hn ha hu)
  rw [scaledHeat,← mul_assoc,← exp_add,show a*(2*π/15)+ -(2*π/15)*a = 0 by ring,
    exp_zero,one_mul] at h
  refine h.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  rw [calibrated.partition,Function.comp_apply]
  congr 2
  field_simp

end Quench.Potts.Three
end
