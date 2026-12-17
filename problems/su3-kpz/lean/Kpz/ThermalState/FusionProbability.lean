import Kpz.ThermalState.FusionLowest

/-!
# The large-width limit of the fusion probability
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


/-- The limit in the width is uniform over the whole rapidity line. -/
def widths : Filter (ℕ × ℝ) := comap Prod.fst atTop

def Small (g : Field d) : Prop :=
  ∀ a : Jet.Plane d, Tendsto (fun x : ℕ × ℝ => g (a,x.1) x.2) widths (𝓝 0)

lemma Small.of_bound {g : Field d} (h : ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ i u, N ≤ i.2 → |g i u| ≤ ε) : Small g := by
  intro a
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N,hN⟩ := h (ε/2) (half_pos hε)
  refine eventually_comap.mpr ?_
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (hN (a,x.1) x.2 (hx.symm ▸ hn)) (half_lt_self hε)

lemma width_limit : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

lemma coefficient_limit (a : Jet.Plane d) :
    Tendsto (fun n => base (a,n) / inverseSquare n) atTop (𝓝 (amplitude a)) := by
  have h₁ (r : ℝ) : Tendsto (fun n : ℕ => 1+r*((n:ℝ)+1)⁻¹) atTop (𝓝 1) := by
    simpa using (width_limit.inv_tendsto_atTop.const_mul r).const_add 1
  have he : (fun n => base (a,n) / inverseSquare n) = fun n : ℕ =>
      amplitude a / ((1+height a*((n:ℝ)+1)⁻¹)*(1+(d-(height a:ℝ))*((n:ℝ)+1)⁻¹)) := by
    funext n
    unfold base inverseSquare amplitude branch width
    dsimp
    have hw : 0 < (n:ℝ)+1 := by positivity
    generalize hw' : (n:ℝ)+1 = s at *
    rw [show 1+(height a:ℝ)*s⁻¹=(s+height a)*s⁻¹ by field_simp,
        show 1+(d-(height a:ℝ))*s⁻¹=(s+d-height a)*s⁻¹ by field_simp;ring]
    simp only [div_eq_mul_inv,mul_inv,inv_inv,←inv_pow]
    ring
  rw [he]
  simpa [Pi.div_def] using tendsto_const_nhds (x:=amplitude a) |>.div
    ((h₁ (height a)).mul (h₁ (d-(height a:ℝ)))) (by norm_num)

lemma base_limit (a : Jet.Plane d) : Tendsto (fun n => base (a,n)) atTop (𝓝 0) := by
  have h := (coefficient_limit a).mul inverseSquare_zero
  simp only [mul_zero,div_mul_cancel₀ _ (inverseSquare_pos _).ne'] at h
  exact h

lemma Small.tail {Z : Family d} {B : Field d} (h : Small (tilt (logarithm Z) B)) :
    TailControl (probability Z B) := by
  apply eventually_all.mpr
  intro a
  have hw : Tendsto Prod.fst widths atTop := tendsto_comap
  have hp := (base_limit a).comp hw
  have he := (h a).rexp
  have ha : Tendsto
      (fun x : ℕ × ℝ => probability Z B (a,x.1) x.2 / inverseSquare x.1)
      widths (𝓝 (amplitude a)) := by
    have hh := (((coefficient_limit a).comp hw).mul he).div
      (((tendsto_const_nhds (x:=(1:ℝ))).sub hp).add (hp.mul he)) (by norm_num)
    simp only [Real.exp_zero,sub_zero,add_zero,mul_one,div_one] at hh
    refine hh.congr (fun x => ?_)
    unfold probability tilted
    dsimp [Function.comp_def]
    ring
  have ht := ha.eventually (Icc_mem_nhds (a:=amplitude a-1/16)
    (b:=amplitude a+1/16) (by linarith) (by linarith))
  filter_upwards [eventually_comap.mp ht] with n hn u
  have hh := hn (n,u) rfl
  exact ⟨(le_div_iff₀ (inverseSquare_pos n)).mp hh.1,
    (div_le_iff₀ (inverseSquare_pos n)).mp hh.2⟩

end Kpz.ThermalState.Fusion
