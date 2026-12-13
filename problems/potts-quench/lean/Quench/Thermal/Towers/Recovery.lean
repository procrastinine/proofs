module

public import Quench.Thermal.Towers.Mass

/-!
# Recovering the individual moments

Cap a growing observable at a finite level before applying the
correlation bound. Removing the cap supplies a product moment of every
order below γ for the upper family. After exclusion the lower family
is exactly proportional to the product of two invariant laws.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

namespace Offsets

variable (o : Offsets) {r : ℝ}

def cap (r : ℝ) (n i : ℕ) := o.v r (min n i)

theorem cap_mono (hr : 0 ≤ r) (n : ℕ) : Monotone (o.cap r n) :=
  fun _ _ hij => o.v_mono hr (min_le_min le_rfl hij)

theorem cap_nonneg (hr : o.Strip r) (n i : ℕ) : 0 ≤ o.cap r n i := (o.v_pos hr _).le

theorem cap_bounded (hr : r ∈ Ioo 0 o.γ) (n : ℕ) : Bound ones (o.cap r n) := by
  have hu := o.strip_pos hr
  refine bounded_of_le (o.v_pos hu n).le fun i => ?_
  rw [abs_of_nonneg (o.cap_nonneg hu n i)]
  exact o.v_mono hr.1.le (min_le_left n i)

theorem mean_cap (hr : r ∈ Ioo 0 o.γ) (n : ℕ) :
    o.mean (o.cap r n) ∈ Icc 0 (o.mean (o.v r)) := by
  have hu := o.strip_pos hr
  refine ⟨tsum_nonneg fun i => mul_nonneg (o.law_pos i).le (o.cap_nonneg hu _ _),
    (o.mean_sum (o.cap_bounded hr n)).tsum_le_tsum (fun i => ?_) (o.law_moment hu hr.2)⟩
  exact mul_le_mul_of_nonneg_left (o.v_mono hr.1.le (min_le_right _ _)) (o.law_pos _).le

theorem cap_limit (hr : r ∈ Ioo 0 o.γ) (i : ℕ) :
    Tendsto (fun n => act o.E (o.cap r n) i) atTop (𝓝 (-o.coeff r i * o.v r i)) := by
  have hu := o.strip_pos hr
  have hh := o.E_hasSum hr.1.le hu i
  rw [← hh.tsum_eq]
  refine tendsto_tsum_of_dominated_convergence hh.summable.norm (fun j => ?_)
    (.of_forall fun n j => ?_)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hn
    rw [cap,min_eq_right hn]
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (o.cap_nonneg hu _ _),
    Real.norm_of_nonneg (o.v_pos hu _).le]
  exact mul_le_mul_of_nonneg_left (o.v_mono hr.1.le (min_le_right _ _)) (norm_nonneg _)

end Offsets

theorem pair_spike (ν : Matrix) (i j : ℕ) : pair ν (spike i) (spike j) = ν i j := by
  unfold pair total
  rw [tsum_eq_single (i,j)]
  · simp [term,tensor,spike]
  rintro ⟨k,l⟩ hkl
  by_cases hk : k = i
  · have hl : l ≠ j := fun he => hkl (Prod.ext hk he)
    simp [term,tensor,spike,hl]
  simp [term,tensor,spike,hk]

namespace Compatible

variable {ν μ : Matrix} {o : Offsets} {r s : ℝ}

theorem recover (h : Compatible o ν μ) (hw : Moment ν ones)
    (hs : o.Strip s) (hp : 0 < s) (hu : Moment μ (o.v s))
    (hr : r ∈ Ioo 0 o.γ) : Moment μ (o.v r) := by
  let u (i : ℕ) := o.coeff r i * o.v r i
  let f (n : ℕ) := act o.E (o.cap r n)
  have hm (n i : ℕ) : f n i ≤ 0 :=
    o.E_mono (o.cap_bounded hr n) (o.cap_mono hr.1.le n) i
  have hc (n : ℕ) : Bound (o.v s) (f n) :=
    ((o.E_bounded hs hp).map (o.cap_bounded hr n)).act
  have ht : Moment μ u := by
    refine h.upper.fatou (C := o.mean (o.v r) * o.mean (o.v r) * mass ν)
      (f := fun n => tensor (f n) (f n))
      (fun n i j => mul_nonneg_of_nonpos_of_nonpos (hm n i) (hm n j))
      (fun n => h.upper.test hu (hc n) (hc n)) (fun n => ?_)
      (fun i j => by
        simpa only [neg_mul,mul_neg,neg_neg,tensor,u,f] using (o.cap_limit hr i).mul (o.cap_limit hr j))
    have hb := o.mean_cap hr n
    refine (h.upper_bound hw hs hp hu (o.cap_bounded hr n) (o.cap_mono hr.1.le n)
      (o.cap_nonneg (o.strip_pos hr) n)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hb.2 hb.2 hb.1 (hb.1.trans hb.2)) h.lower.mass_nonneg
  have hv := o.strip_pos hr
  obtain ⟨κ,hκ,hk⟩ := o.coeff_lower hr.1 hv
  refine h.upper.moment ht ⟨_,(inv_pos.mpr hκ).le,fun i => ?_⟩
  rw [abs_of_pos (o.v_pos hv i),le_inv_mul_iff₀ hκ]
  exact mul_le_mul_of_nonneg_right (hk i) (o.v_pos hv _).le

theorem factor (h : Compatible o ν μ) (hw : Moment ν ones) (he : ∀ i j, μ i j = 0)
    (i j : ℕ) : ν i j = o.law i * o.law j * mass ν := by
  have hh : Moment μ (o.v (o.γ/2)) := by
    unfold Moment FiniteTest term
    simp [he]
  have hl := h.lower.pair_limit hw (spike_bound i) (spike_bound j)
    (o.iter_spike i) (o.iter_spike j)
  refine tendsto_nhds_unique tendsto_const_nhds (hl.congr fun n => ?_)
  induction n with
  | zero => exact pair_spike ν i j
  | succ n ih =>
    have hp := half_pos o.γ_pos
    rw [Offsets.iter,Offsets.iter,h.source_step hw (o.strip_pos ⟨hp,half_lt_self o.γ_pos⟩)
      hp hh (o.iter_bounded (spike_bound i) n) (o.iter_bounded (spike_bound j) n),ih]
    simp [pair,total,term,he]

theorem rigidity (h : Compatible o ν μ) (hr : o.Strip r) (hw : Moment ν (o.v r))
    (hs : o.Strip s) (hp : 0 < s) (hu : Moment μ (o.v s)) :
    Moment ν ones ∧ (∀ i j, μ i j = 0) ∧
      ∀ i j, ν i j = o.law i * o.law j * mass ν := by
  have hm := h.finite_mass hr hw hs hp hu
  have hb := h.recover hm hs hp hu (r := 3*o.γ/4) ⟨by linarith [o.γ_pos],by linarith [o.γ_pos]⟩
  have he := o.exclusion h.upper h.Q (by linarith [o.γ_pos]) (by linarith [o.γ_pos]) hb
  exact ⟨hm,he,h.factor hm he⟩

end Compatible

end Quench.Tower
end
