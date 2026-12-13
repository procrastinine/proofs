import Gacs.SpinEnvelope

/-!
# Smoothing of the full family of partial traces

This estimate is uniform in the number of sites and in the number of
interaction terms. It starts with the real coefficient ODE, with
depolarization at rate one at each site, a local skew matrix for each
interaction and a bound on their weighted strengths through a site.
-/

open Filter Topology Real Set

noncomputable section

namespace Gacs.Depolarization

theorem max_bound {J : Type*} [Fintype J] {T b : ℝ}
    (f : J → ℝ → ℝ) (hT : 0 ≤ T)
    (init : ∀ i, f i 0 ≤ b)
    (cont : ∀ i, ContinuousOn (f i) (Icc 0 T))
    (dec : ∀ i t, t ∈ Ioc 0 T → (∀ j, f j t ≤ f i t) →
      ∃ a, HasDerivAt (f i) a t ∧ a ≤ 0)
    (j : J) : f j T ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let d := ε / (1+T)
  have hd : 0 < d := by unfold d; positivity
  let p := fun i (t : ℝ) => f i t - d*t
  have hm (i : J) : ∃ t ∈ Icc 0 T, IsMaxOn (p i) (Icc 0 T) t :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT)
      ((cont i).sub (continuous_const.mul continuous_id').continuousOn)
  choose τ hτ hmax using hm
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => p i (τ i))
    ⟨j,Finset.mem_univ _⟩
  let t := τ i
  have ht : t ∈ Icc 0 T := hτ i
  have hall (k : J) (u : ℝ) (hu : u ∈ Icc 0 T) : p k u ≤ p i t :=
    (hmax k hu).trans (hi k (Finset.mem_univ _))
  suffices he : p i t ≤ b by
    have hx := (hall j T ⟨hT,le_rfl⟩).trans he
    have eq : d * (1+T) = ε := div_mul_cancel₀ _ (by linarith : 1+T ≠ 0)
    unfold p at hx
    linarith
  rcases ht.1.eq_or_lt with h0 | hpos
  · simpa [p, ← h0] using init i
  have hpeak (k : J) : f k t ≤ f i t := (sub_le_sub_iff_right (d*t)).mp (hall k t ht)
  obtain ⟨a,ha,hle⟩ := dec i t ⟨hpos,ht.2⟩ hpeak
  have hl : Tendsto (slope (f i) t) (𝓝[<] t) (𝓝 a) :=
    ha.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)
  have had : d ≤ a := by
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin,
      (lt_mem_nhds hpos).filter_mono nhdsWithin_le_nhds] with u hu hu'
    have hut : u < t := hu
    have hh := hall i u ⟨hu'.le,hut.le.trans ht.2⟩
    unfold p at hh
    rw [slope_def_field, le_div_iff_of_neg (by linarith : u-t < 0)]
    linarith
  linarith

def scale (w ε t : ℝ) := 1 + (w^2-1) * exp (-decay w ε * t)

theorem scale_ge {w : ℝ} (hw : 1 < w) (ε t : ℝ) : 1 ≤ scale w ε t := by
  exact le_add_of_nonneg_right (mul_nonneg (by nlinarith) (exp_pos _).le)

theorem scale_le {w ε t : ℝ} (hw : 1 < w) (hκ : 0 ≤ decay w ε) (ht : 0 ≤ t) :
    scale w ε t ≤ w^2 := by
  have he := exp_le_one_iff.mpr (show -decay w ε*t ≤ 0 from
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) ht)
  unfold scale
  nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ w^2 - 1 by nlinarith)]

theorem scale_deriv (w ε t : ℝ) :
    HasDerivAt (scale w ε) (-decay w ε * (scale w ε t - 1)) t := by
  have h := ((((hasDerivAt_id' t).const_mul (-decay w ε)).exp).const_mul
    (w^2-1)).const_add 1
  unfold scale
  convert h using 1
  ring

theorem quotient_sign {f z : ℝ → ℝ} {t a b : ℝ} {n : ℕ}
    (h : HasDerivAt f a t) (k : HasDerivAt z b t) (hz : 0 < z t)
    (hs : a * z t ≤ f t * n * b) :
    ∃ r, HasDerivAt (fun u => f u / z u ^ n) r t ∧ r ≤ 0 := by
  refine ⟨_, h.fun_div (k.fun_pow n) (by positivity), ?_⟩
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  apply sub_nonpos.mpr
  cases n with
  | zero =>
    have hu : a ≤ 0 := le_of_mul_le_mul_right (by simpa using hs) hz
    simpa using hu
  | succ n =>
    have he := mul_le_mul_of_nonneg_right hs (pow_nonneg hz.le n)
    rw [Nat.succ_sub_one, pow_succ]
    linarith

variable {X P I : Type*} [DecidableEq X] [Fintype X] [Fintype P] [Fintype I]
  {s : P → Finset X} {w ε T b : ℝ}

/-- An initially exponential bound on every partial trace decreases
to a bound with base arbitrarily close to one. -/
theorem smoothing (hw : 1 < w) (hκ : 0 ≤ decay w ε) (hT : 0 ≤ T)
    (d : ℝ → I → Turn s) (budget : ∀ t ∈ Icc 0 T, Through (d t) w ε)
    (v : ℝ → P → ℝ)
    (evolves : ∀ t ∈ Icc 0 T, ∀ p, HasDerivAt (fun u => v u p) (drift (d t) (v t) p) t)
    (initial : ∀ S, energy s S (v 0) ≤ b * (w^2)^S.card)
    (S : Finset X) :
    energy s S (v T) ≤ b * (scale w ε T)^S.card := by
  let f := fun S t => energy s S (v t) / scale w ε t ^ S.card
  have hp (t : ℝ) : 0 < scale w ε t := zero_lt_one.trans_le (scale_ge hw ε t)
  apply (div_le_iff₀ (pow_pos (hp T) S.card)).mp
  apply max_bound f hT _ _ _ S
  · intro A
    rw [show f A 0 = energy s A (v 0) / (w^2)^A.card by simp [f,scale]]
    exact (div_le_iff₀ (pow_pos (pow_pos (zero_lt_one.trans hw) 2) A.card)).mpr (initial A)
  · intro A t ht
    have he := derivative (d t) v (evolves t ht) A
    exact (he.fun_div ((scale_deriv w ε t).fun_pow A.card)
      (pow_pos (hp t) _).ne').continuousAt.continuousWithinAt
  · intro A t ht hm
    have ht' : t ∈ Icc 0 T := ⟨ht.1.le,ht.2⟩
    have hpeak : Peak s (v t) A (scale w ε t) := fun B =>
      (div_le_div_iff₀ (pow_pos (hp t) B.card) (pow_pos (hp t) A.card)).mp (hm B)
    exact quotient_sign (derivative (d t) v (evolves t ht') A) (scale_deriv w ε t)
      (hp t) (hpeak.rate_scaled (scale_ge hw ε t) hw (scale_le hw hκ ht.1.le)
        (budget t ht') hκ)

def smoothTime (w ε : ℝ) (n : ℕ) := log n / decay w ε

theorem scale_at {n : ℕ} (hn : 1 ≤ n) (hw : 1 < w) (hκ : 0 < decay w ε) :
    scale w ε (smoothTime w ε n) ^ n ≤ exp (w^2 - 1) := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  have he : scale w ε (smoothTime w ε n) = 1 + (w^2-1)/(n : ℝ) := by
    rw [scale, smoothTime, neg_mul, mul_div_cancel₀ _ hκ.ne', exp_neg, exp_log hn', div_eq_mul_inv]
  calc
    _ ≤ (exp ((w^2-1)/(n : ℝ))) ^ n := by
      refine pow_le_pow_left₀ (zero_le_one.trans (scale_ge hw _ _)) ?_ _
      rw [he, add_comm]
      exact add_one_le_exp _
    _ = _ := by rw [← exp_nat_mul, mul_div_cancel₀ _ hn'.ne']

/-- At logarithmic time the final squared norm is bounded independently
of the size of the array when §b§ is. -/
theorem after_log (hw : 1 < w) (hκ : 0 < decay w ε) (hn : 1 ≤ Fintype.card X)
    (hb : 0 ≤ b)
    (d : ℝ → I → Turn s)
    (budget : ∀ t ∈ Icc 0 (smoothTime w ε (Fintype.card X)), Through (d t) w ε)
    (v : ℝ → P → ℝ)
    (evolves : ∀ t ∈ Icc 0 (smoothTime w ε (Fintype.card X)), ∀ p,
      HasDerivAt (fun u => v u p) (drift (d t) (v t) p) t)
    (initial : ∀ S, energy s S (v 0) ≤ b * (w^2)^S.card) :
    ∑ p, v (smoothTime w ε (Fintype.card X)) p ^ 2 ≤ b * exp (w^2-1) := by
  have ht : 0 ≤ smoothTime w ε (Fintype.card X) :=
    div_nonneg (log_nonneg (by exact_mod_cast hn)) hκ.le
  have h := smoothing hw hκ.le ht d budget v evolves initial Finset.univ
  rw [Finset.card_univ] at h
  simpa [energy,part] using h.trans (mul_le_mul_of_nonneg_left (scale_at hn hw hκ) hb)

end Gacs.Depolarization
