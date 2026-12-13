import Gacs.BackwardBound

/-!
# Comparing an observed flow to another linear evolution

Insert the comparison at an intermediate time and differentiate in
that time. A bound on the error at each cut is then integrated once.
The bound on future observations can involve only the columns visible
to the final observer.
-/

open Filter Topology Set

noncomputable section

namespace Gacs.Readout

variable {X Y : Type*} [Fintype X] [Fintype Y]

theorem affine_bound (u : ℝ → Vec Y) (d : ℝ → Vec Y)
    (hd : ∀ t, HasDerivAt u (d t) t)
    {a b k T : ℝ} (ht : 0 ≤ T) (h₀ : size (u 0) ≤ a)
    (hh : ∀ t ∈ Ico 0 T, size (d t) ≤ b + k*t) :
    size (u T) ≤ a + b*T + k*T^2/2 := by
  let B := fun t : ℝ => a + b*t + k*t^2/2
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hb : ∀ t, HasDerivAt B (b+k*t) t := by
    intro t
    unfold B
    have he := (((hasDerivAt_id' t).const_mul b).const_add a).add
      ((((hasDerivAt_id' t).pow 2).const_mul k).div_const 2)
    convert he using 1
    norm_num
    ring
  apply image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun t => size (u t)) (B := B) (B' := fun t => b+k*t)
    ((size_continuous.comp hc).continuousOn)
    (by simpa [B]) (by unfold B; fun_prop) (fun x _ => (hb x).hasDerivWithinAt)
    _ (show T ∈ Icc 0 T from ⟨ht,le_rfl⟩)
  intro x hx r hr
  have he : Tendsto (fun z => size (slope u x z)) (𝓝[>] x) (𝓝 (size (d x))) :=
    size_continuous.continuousAt.tendsto.comp
      ((hd x).tendsto_slope.mono_left (nhdsGT_le_nhdsNE x))
  apply Eventually.frequently
  filter_upwards [he.eventually (gt_mem_nhds ((hh x hx).trans_lt hr)), self_mem_nhdsWithin]
    with z hz ha
  have h := slope_bound (w := fun _ => (1:ℝ)) (fun _ => zero_le_one) u
    (c := 0) ha (by simp)
  simp only [zero_smul,add_zero,zero_mul,sub_zero] at h
  rw [slope_def_module, smul_eq_mul]
  exact h.trans_lt hz

theorem switch_derivative (L : Op X) (P : Op Y) (D : Vec Y →ₗ[ℂ] Vec X)
    (F : Vec X →ₗ[ℂ] Vec Y) (v : Vec Y) (T t : ℝ) :
    HasDerivAt (fun u => F (evolution L (D (evolution P v u)) (T-u)))
      (F (evolution L (D (P (evolution P v t)) - L (D (evolution P v t))) (T-t))) t := by
  let A := realMap L
  let C := (D.restrictScalars ℝ).toContinuousLinearMap
  let Z := (F.restrictScalars ℝ).toContinuousLinearMap
  have h₁ := (hasDerivAt_const t C).clm_apply (evolves P v t)
  rw [zero_apply,zero_add] at h₁
  have hs := (hasDerivAt_id' t).const_sub T
  have h₂ := (hasDerivAt_exp_smul_const A (T-t)).scomp t hs
  have h₃ := (hasDerivAt_const t Z).clm_apply (h₂.clm_apply h₁)
  rw [zero_apply,zero_add] at h₃
  simp only [Function.comp_apply,neg_smul,one_smul,neg_apply,mul_apply_eq_comp,← sub_eq_neg_add,← map_sub] at h₃
  exact h₃

theorem compare (L : Op X) (P : Op Y) (D : Vec Y →ₗ[ℂ] Vec X)
    (F : Vec X →ₗ[ℂ] Vec Y) (u : Vec X) (v : Vec Y)
    {a b k T : ℝ} (ht : 0 ≤ T) {w : X → ℝ}
    (ho : ∀ t, 0 ≤ t → ∀ y, size (F (evolution L y t)) ≤ mass w y)
    (hD : ∀ z, F (D z) = z) (h₀ : mass w (D v - u) ≤ a)
    (hh : ∀ t ∈ Ico 0 T, mass w (D (P (evolution P v t)) - L (D (evolution P v t))) ≤ b + k*t) :
    size (F (evolution L u T) - evolution P v T) ≤ a + b*T + k*T^2/2 := by
  let p := fun t => F (evolution L (D (evolution P v t)) (T-t)) - F (evolution L u T)
  let d := fun t => F (evolution L (D (P (evolution P v t)) - L (D (evolution P v t))) (T-t))
  have he (t) : HasDerivAt p (d t) t :=
    (switch_derivative L P D F v T t).sub_const _
  have hpa : size (p 0) ≤ a := by
    unfold p
    rw [evolution_zero, sub_zero, ← map_sub]
    change size (F (flow L T (D v) - flow L T u)) ≤ _
    rw [← map_sub]
    exact (ho T ht _).trans h₀
  have hpd (t) (hx : t ∈ Ico 0 T) : size (d t) ≤ b + k*t :=
    (ho _ (sub_nonneg.mpr hx.2.le) _).trans (hh t hx)
  have hf := affine_bound p d he ht hpa hpd
  unfold p size at hf
  rw [sub_self,evolution_zero,hD,← mass_neg,neg_sub] at hf
  exact hf

end Gacs.Readout
