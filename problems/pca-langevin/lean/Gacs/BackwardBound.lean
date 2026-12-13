import Gacs.OutputLaw

/-!
# Uniform bounds from absorption at diagonal columns

Pull an observation back through a finite semigroup. Some columns give
probability laws, so their norm is known at every time. Only the other
columns have to satisfy a weighted comparison. A maximum principle then
bounds the observed norm uniformly in the duration of the experiment.
-/

open Filter Topology Set

noncomputable section

namespace Gacs.Readout

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]

def size (v : Vec Y) : ℝ := mass (fun _ => 1) v

theorem size_eq (v : Vec Y) : size v = ∑ y, ‖v y‖ := by simp [size,mass]

theorem size_continuous : Continuous (size (Y := Y)) := mass_continuous _

theorem size_add (u v : Vec Y) : size (u+v) ≤ size u + size v :=
  mass_add (fun _ => zero_le_one) ..

theorem size_sub (u v : Vec Y) : size (u-v) ≤ size u + size v :=
  mass_sub (fun _ => zero_le_one) ..

theorem size_linear {w : X → ℝ} (F : Vec X →ₗ[ℂ] Vec Y) {b : ℝ}
    (h : ∀ i, size (F (atom i)) ≤ b * w i) (v : Vec X) :
    size (F v) ≤ b * mass w v := by
  conv => lhs; rw [← atom_decomp v,map_sum]
  apply (mass_sum (fun _ => zero_le_one) ..).trans
  rw [mass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,mass_scale,mul_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)

theorem left_slope (u : ℝ → Vec Y) {x y c : ℝ} (hy : y < x) (hc : 0 ≤ c) :
    (x-y)⁻¹ * (size (u x)-size (u y)) ≤
      size (slope u x y + c • u x) - c * size (u x) := by
  have hp : 0 < x-y := by linarith
  have he : (x-y) • (slope u x y + c • u x) + u y = (1+(x-y)*c) • u x := by
    rw [slope_def_module, show y-x = -(x-y) by ring, inv_neg, neg_smul,smul_add,smul_neg,
      smul_inv_smul₀ hp.ne',add_smul (1:ℝ), one_smul, mul_smul]
    abel
  have hh := mass_add (w := fun _ => (1:ℝ)) (fun _ => zero_le_one)
    ((x-y) • (slope u x y + c • u x)) (u y)
  rw [he,mass_smul _ _ hp.le,mass_smul _ _ (by positivity)] at hh
  rw [inv_mul_le_iff₀ hp]
  unfold size
  linarith

theorem left_derivative (u : ℝ → Vec Y) {t c b : ℝ} {v : Vec Y}
    (ht : 0 < t) (hc : 0 ≤ c) (hd : HasDerivAt u v t)
    (hb : ∀ y ∈ Ico 0 t, b * (t-y) ≤ size (u t)-size (u y)) :
    b ≤ size (v+c • u t) - c * size (u t) := by
  have hl : Tendsto (fun y => size (slope u t y + c • u t) - c * size (u t))
      (𝓝[<] t) (𝓝 (size (v+c • u t) - c * size (u t))) :=
    (size_continuous.continuousAt.tendsto.comp
      ((hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)).add_const (c • u t))).sub_const _
  refine ge_of_tendsto hl ?_
  filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds ht).filter_mono nhdsWithin_le_nhds]
    with y hy hy'
  apply le_trans _ (left_slope u hy hc)
  rw [le_inv_mul_iff₀ (by exact sub_pos.mpr hy : 0 < t-y),mul_comm]
  exact hb y ⟨hy'.le,hy⟩

theorem pullback_bound (L : Op X) (F : Vec X →ₗ[ℂ] Vec Y) {c T : ℝ} (hc : 0 ≤ c)
    (ht : 0 ≤ T) {w : X → ℝ} (hw : ∀ i, 0 < w i)
    (h₀ : ∀ i, size (F (atom i)) ≤ w i)
    (hb : ∀ i, (∀ t : ℝ, 0 ≤ t → size (F (evolution L (atom i) t)) ≤ w i) ∨
      mass w (L (atom i) + c • atom i) ≤ c * w i) (a : X) :
    size (F (evolution L (atom a) T)) ≤ w a := by
  let Q := fun t => F.comp (flow L t)
  let u := fun (i : X) (t : ℝ) => Q t (atom i)
  have hd (i : X) (t : ℝ) : HasDerivAt (u i) (Q t (L (atom i))) t := by
    let C := (F.restrictScalars ℝ).toContinuousLinearMap
    have he := (hasDerivAt_const t C).clm_apply (evolves_right L (atom i) t)
    rw [zero_apply,zero_add] at he
    exact he
  have hcont (i : X) : Continuous (u i) :=
    continuous_iff_continuousAt.mpr fun t => (hd i t).continuousAt
  suffices h : size (u a T)/w a ≤ 1 by
    change size (u a T) ≤ w a
    simpa only [one_mul] using (div_le_iff₀ (hw a)).mp h
  apply le_of_forall_pos_le_add
  intro ε hε
  let d := ε/(1+T)
  have hpos : 0 < d := by unfold d; positivity
  let p := fun i t => size (u i t)/w i - d*t
  have hm (i : X) : ∃ t ∈ Icc 0 T, IsMaxOn (p i) (Icc 0 T) t :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht)
      ((((size_continuous.comp (hcont i)).div_const _).sub
        (continuous_const.mul continuous_id')).continuousOn)
  choose τ hτ hM using hm
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => p i (τ i))
    ⟨a,Finset.mem_univ _⟩
  let t := τ i
  have hmax (j : X) (s : ℝ) (hs : s ∈ Icc 0 T) : p j s ≤ p i t :=
    le_trans (hM j hs) (hi j (Finset.mem_univ _))
  have ht' : t ∈ Icc 0 T := hτ i
  suffices h : p i t ≤ 1 by
    have hdT : d * T ≤ ε := by
      calc
        _ ≤ d * (1+T) := by nlinarith
        _ = ε := div_mul_cancel₀ _ (by linarith : 1+T ≠ 0)
    have hn := le_trans (hmax a T ⟨ht,le_rfl⟩) h
    unfold p at hn
    linarith
  by_contra! he
  have hv : w i < size (u i t) := by
    have hu : 1 < size (u i t)/w i := he.trans_le
      (sub_le_self _ (mul_nonneg hpos.le ht'.1))
    simpa using (lt_div_iff₀ (hw i)).mp hu
  have ht0 : 0 < t := by
    refine lt_of_le_of_ne ht'.1 ?_
    intro he'
    rw [← he'] at hv
    change w i < size (F (evolution L (atom i) 0)) at hv
    rw [evolution_zero] at hv
    exact hv.not_ge (h₀ i)
  rcases hb i with hi|hi
  · exact hv.not_ge (hi t ht0.le)
  let b := size (u i t)/w i
  have heq : b * w i = size (u i t) := div_mul_cancel₀ _ (hw i).ne'
  have hbi (j : X) : size (Q t (atom j)) ≤ b * w j := by
    apply (div_le_iff₀ (hw j)).mp
    exact (sub_le_sub_iff_right (d*t)).mp (hmax j t ht')
  have hb₀ : 0 ≤ b := div_nonneg ((hw i).le.trans hv.le) (hw i).le
  have he₁ := (size_linear (Q t) hbi _).trans (mul_le_mul_of_nonneg_left hi hb₀)
  rw [map_add,LinearMap.map_smul_of_tower, mul_left_comm b c,heq] at he₁
  have he₂ := left_derivative (u i) (b := d * w i) ht0 hc (hd i t) (by
    intro y hy
    have hp := hmax i y ⟨hy.1,hy.2.le.trans ht'.2⟩
    unfold p at hp
    have hj : d*(t-y) ≤ (size (u i t)-size (u i y))/w i := by
      rw [sub_div]; linarith
    rw [show d * w i * (t-y) = d*(t-y)*w i by ring]
    exact (le_div_iff₀ (hw i)).mp hj)
  exact (mul_pos hpos (hw i)).not_ge (he₂.trans (sub_nonpos.mpr he₁))

end Gacs.Readout
