import Kpz.Singlet.Gauss.CutLaw

/-!
# The law of the transferred charge on the infinite chain

* `exists_transferLim`, `transferLim`: at a fixed time the laws of the charge transferred through a cut converge
  weakly when both parts of the open chain grow; the limit does not depend on the lengths (`tendsto_cutLaw`);
* `tendsto_transferLim`, `tendsto_transferLim_moment`: on the scale `√χ t^{1/4}` the law on the infinite chain
  converges weakly to the law of `(2𝒟)^{1/4} √|G₁| G₂`, with all absolute moments;
* `tendsto_open_transfer`, `tendsto_open_transfer_moment`: the same for open chains whose two parts are at least
  `transferRate d * t` sites long, without an upper bound on the lengths.

The characteristic functions in different volumes are exponentially close (`norm_charFun_cutLaw_sub_le`). Since the
transferred charge is at most of the order of the volume, the moments are close as well (`exists_cut_moment_le`).
-/

noncomputable section

open Filter Topology MeasureTheory ProbabilityTheory Kpz.TraceState

namespace Kpz.Singlet

open Branch (chi chi_nonneg)

variable {d : ℕ} [NeZero d]

/-- The number of sites on each side of the cut, per unit of time, which determines the transferred charge. -/
def transferRate (d : ℕ) [NeZero d] : ℝ := max (depthRate d) (32 * d)

lemma transferRate_pos : 0 < transferRate d := lt_of_lt_of_le (depthRate_pos (d := d)) (le_max_left _ _)

/-- The volume error beyond the light cone. -/
lemma cutErr_le {R : ℕ} {t : ℝ} (hR : 32 * d * |t| ≤ R) : cutErr d R t ≤ 64 * bondK d * (R / 2 ^ R) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hb : 0 ≤ bondK d := opN_nonneg _
  have ht0 := abs_nonneg t
  have ht : |t| ≤ R := by nlinarith
  have hexp : Real.exp (16 * d * |t|) ≤ 2 ^ R := by
    have h1 : Real.exp (1 / 2) ≤ 2 := by
      have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    calc Real.exp (16 * d * |t|) ≤ Real.exp (R * (1 / 2)) := Real.exp_le_exp.2 (by linarith)
      _ = Real.exp (1 / 2) ^ R := by rw [← Real.exp_nat_mul]
      _ ≤ 2 ^ R := pow_le_pow_left₀ (Real.exp_nonneg _) h1 R
  have h4 : (4 : ℝ) ^ R = 2 ^ R * 2 ^ R := by rw [← mul_pow]; norm_num
  unfold cutErr
  rw [h4]
  have h2R : (0 : ℝ) < 2 ^ R := by positivity
  calc 64 * bondK d * |t| * Real.exp (16 * d * |t|) / (2 ^ R * 2 ^ R)
      ≤ 64 * bondK d * R * 2 ^ R / (2 ^ R * 2 ^ R) := by gcongr
    _ = _ := by field_simp

/-- An exponential beats every power. -/
lemma exists_pow_le_two_pow (p : ℕ) : ∃ S : ℝ, 0 ≤ S ∧ ∀ R : ℕ, (R : ℝ) ^ p / 2 ^ R ≤ S := by
  obtain ⟨S, hS⟩ := (tendsto_pow_const_div_const_pow_of_one_lt p (show (1 : ℝ) < 2 by norm_num)).bddAbove_range
  exact ⟨S, le_trans (by positivity) (hS ⟨0, rfl⟩), fun R => hS ⟨R, rfl⟩⟩

lemma integrable_cutLaw (q : Fin d → ℝ) (L n : ℕ) (t : ℝ) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (cutLaw q L n t : Measure ℝ) :=
  integrable_pairLaw t _ (by fun_prop : Continuous fun x : ℝ => x ^ k).stronglyMeasurable

/-- The moments for a cut and for the middle cut of a shorter chain. -/
lemma exists_cut_moment_sub_le (q : Fin d → ℝ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L n R : ℕ) (t : ℝ), 2 ≤ R → R ≤ n →
    n + R ≤ L → min n (L - n) ≤ 2 * R → 32 * d * |t| ≤ R →
    |∫ x, x ^ (2 * k) ∂(cutLaw q L n t : Measure ℝ) - ∫ x, x ^ (2 * k) ∂(cutLaw q (2 * R) R t : Measure ℝ)| ≤
      C / (R : ℝ) ^ 2 := by
  have hb : 0 ≤ bondK d := opN_nonneg _
  have hQ := Colour.qn_nonneg q
  obtain ⟨S, hS0, hS⟩ := exists_pow_le_two_pow (2 * k * (k + 2) + 3)
  obtain ⟨a, ha⟩ : ∃ a, a = 4 * (Colour.qn q + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  refine ⟨4 ^ k * a ^ (2 * k) * (64 * bondK d) * S + 2 * (k * a ^ (2 * k)), by positivity,
    fun L n R t hR hn hL hmin ht => ?_⟩
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (a * (R : ℝ) ^ (k + 2))⁻¹ := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθR : θ * (a * R) ≤ 1 := by
    rw [hθ, inv_mul_le_iff₀ (by positivity), mul_one]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hR1 (by omega)) ha0.le
  have b1 : ∀ᵐ x ∂(cutLaw q L n t : Measure ℝ), |x| ≤ a * R := by
    refine (ae_cutLaw_le q (by omega : n ≤ L) t).mono fun x hx => hx.trans ?_
    have h1 : ((min n (L - n) : ℕ) : ℝ) ≤ 2 * R := by exact_mod_cast hmin
    rw [ha]; nlinarith
  have b2 : ∀ᵐ x ∂(cutLaw q (2 * R) R t : Measure ℝ), |x| ≤ a * R := by
    refine (ae_cutLaw_le q (by omega : R ≤ 2 * R) t).mono fun x hx => hx.trans ?_
    have h1 : ((min R (2 * R - R) : ℕ) : ℝ) ≤ 2 * R := by exact_mod_cast (by omega : min R (2 * R - R) ≤ 2 * R)
    rw [ha]; nlinarith
  have h := abs_moment_sub_le (norm_charFun_cutLaw_sub_le q hR hn hL t) hθ0 hθR b1 b2 k
  refine h.trans ?_
  have e1 : 1 / θ ^ (2 * k) = a ^ (2 * k) * (R : ℝ) ^ (2 * k * (k + 2)) := by
    rw [hθ, inv_pow, one_div, inv_inv, mul_pow, ← pow_mul]; congr 2; ring
  have e2 : θ ^ 2 * (a * R) ^ (2 * k + 2) = a ^ (2 * k) / (R : ℝ) ^ 2 := by
    rw [hθ, inv_pow, mul_pow, mul_pow, ← pow_mul, show (k + 2) * 2 = 2 * k + 2 + 2 by ring, pow_add (R : ℝ) (2 * k + 2) 2,
      pow_add a (2 * k) 2]
    field_simp
  have h1 := cutErr_le ht
  have h2 : 4 ^ k * cutErr d R t / θ ^ (2 * k) ≤ 4 ^ k * a ^ (2 * k) * (64 * bondK d) * S / (R : ℝ) ^ 2 := by
    calc 4 ^ k * cutErr d R t / θ ^ (2 * k) = 4 ^ k * cutErr d R t * (1 / θ ^ (2 * k)) := by ring
      _ ≤ 4 ^ k * (64 * bondK d * (R / 2 ^ R)) * (1 / θ ^ (2 * k)) := by gcongr
      _ = 4 ^ k * a ^ (2 * k) * (64 * bondK d) * ((R : ℝ) ^ (2 * k * (k + 2) + 3) / 2 ^ R) / (R : ℝ) ^ 2 := by
          rw [e1, pow_add (R : ℝ) (2 * k * (k + 2)) 3]; field_simp
      _ ≤ _ := by gcongr; exact hS R
  calc _ ≤ 4 ^ k * a ^ (2 * k) * (64 * bondK d) * S / (R : ℝ) ^ 2 + 2 * (k * (a ^ (2 * k) / (R : ℝ) ^ 2)) := by
        rw [mul_assoc (k : ℝ), e2]; linarith
    _ = _ := by ring

/-- **Beyond the light cone the moments do not grow with the volume.** -/
theorem exists_cut_moment_le (q : Fin d → ℝ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L n R : ℕ) (t : ℝ), 2 ≤ R → R ≤ n →
    n + R ≤ L → 32 * d * |t| ≤ R → ∫ x, x ^ (2 * k) ∂(cutLaw q L n t : Measure ℝ) ≤
      ∫ x, x ^ (2 * k) ∂(cutLaw q (2 * R) R t : Measure ℝ) + C := by
  obtain ⟨C, hC0, hC⟩ := exists_cut_moment_sub_le q k
  -- the middle cuts of longer and longer chains
  have hmid : ∀ (R : ℕ) (t : ℝ), 2 ≤ R → 32 * d * |t| ≤ R → ∀ m, R ≤ m →
      ∫ x, x ^ (2 * k) ∂(cutLaw q (2 * m) m t : Measure ℝ) ≤
        ∫ x, x ^ (2 * k) ∂(cutLaw q (2 * R) R t : Measure ℝ) + C * (1 / ((R : ℝ) - 1) - 1 / ((m : ℝ) - 1)) := by
    intro R t hR ht m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hR.trans hm
      have h1 := (abs_le.1 (hC (2 * (m + 1)) (m + 1) m t (by omega) (by omega) (by omega) (by omega)
        (ht.trans (by exact_mod_cast hm)))).2
      have h2 : C / (m : ℝ) ^ 2 ≤ C * (1 / ((m : ℝ) - 1) - 1 / m) := by
        rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ hC0
        have hm1 : 0 < (m : ℝ) - 1 := by linarith
        have hm0 : (0 : ℝ) < m := by linarith
        rw [div_sub_div _ _ hm1.ne' hm0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast
      rw [show (m : ℝ) + 1 - 1 = m by ring]
      have h3 : C * (1 / ((R : ℝ) - 1) - 1 / m) =
          C * (1 / ((R : ℝ) - 1) - 1 / ((m : ℝ) - 1)) + C * (1 / ((m : ℝ) - 1) - 1 / m) := by ring
      linarith
  refine ⟨2 * C, by positivity, fun L n R t hR hn hL ht => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, m = min n (L - n) := ⟨_, rfl⟩
  have hRm : R ≤ m := by omega
  have h1 := (abs_le.1 (hC L n m t (by omega) (by omega) (by omega) (by omega)
    (ht.trans (by exact_mod_cast hRm)))).2
  have h2 := hmid R t hR ht m hRm
  have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hR.trans hRm
  have h3 : C / (m : ℝ) ^ 2 ≤ C * (1 / ((m : ℝ) - 1)) := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith) (by nlinarith)) hC0
  have h4 : C * (1 / ((R : ℝ) - 1)) ≤ C * 1 :=
    mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) hC0
  have h5 : C * (1 / ((R : ℝ) - 1) - 1 / ((m : ℝ) - 1)) = C * (1 / ((R : ℝ) - 1)) - C * (1 / ((m : ℝ) - 1)) := by ring
  linarith

/-! ### The law on the infinite chain -/

/-- At a fixed time the laws of the transferred charge converge when the chain grows. -/
theorem exists_transferLim (q : Fin d → ℝ) (t : ℝ) :
    ∃ ν : ProbabilityMeasure ℝ, Tendsto (fun n => cutLaw q (2 * n) n t) atTop (𝓝 ν) := by
  obtain ⟨C, hC0, hC⟩ := exists_cut_moment_le q 1
  obtain ⟨R, hR⟩ : ∃ R, R = max 2 ⌈32 * d * |t|⌉₊ := ⟨_, rfl⟩
  have hR2 : 2 ≤ R := by rw [hR]; exact le_max_left _ _
  have hRt : 32 * d * |t| ≤ R := (Nat.le_ceil _).trans (Nat.cast_le.2 (by rw [hR]; exact le_max_right _ _))
  refine exists_limit_of_charFun (fun n => integrable_cutLaw q _ _ t 2) ?_ fun u => ?_
  · refine IsBoundedUnder.bddAbove_range ⟨∫ x, x ^ (2 * 1) ∂(cutLaw q (2 * R) R t : Measure ℝ) + C, ?_⟩
    rw [eventually_map]
    filter_upwards [eventually_ge_atTop R] with n hn
    simpa using hC (2 * n) n R t hR2 hn (by omega) hRt
  · refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (fun R => cutErr d (max 2 R) t + if R < 2 then 2 else 0)
      (fun n m hnm => ?_) ?_)
    · have h2 : ∀ N, ‖charFun (cutLaw q (2 * N) N t : Measure ℝ) u‖ ≤ 1 := fun N => norm_charFun_le_one u
      rcases Nat.lt_or_ge n 2 with h | h
      · rw [ite_eq_left h, dist_eq_norm]
        have := cutErr_nonneg d (max 2 n) t
        exact (norm_sub_le _ _).trans (by linarith [h2 n, h2 m])
      · rw [ite_eq_right (by omega), add_zero, max_eq_right h, dist_comm, dist_eq_norm]
        exact norm_charFun_cutLaw_sub_le q h hnm (by omega) t u
    · refine (tendsto_cutErr d t).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      rw [ite_eq_right (by omega), add_zero, max_eq_right hn]

/-- **The law of the charge transferred through one bond of the infinite chain.** -/
def transferLim (q : Fin d → ℝ) (t : ℝ) : ProbabilityMeasure ℝ := (exists_transferLim q t).choose

lemma tendsto_cutLaw_middle (q : Fin d → ℝ) (t : ℝ) :
    Tendsto (fun n => cutLaw q (2 * n) n t) atTop (𝓝 (transferLim q t)) := (exists_transferLim q t).choose_spec

/-- The characteristic function on the infinite chain and in a finite volume. -/
theorem norm_charFun_transferLim_sub_le (q : Fin d → ℝ) {R : ℕ} (hR : 2 ≤ R) (t u : ℝ) :
    ‖charFun (transferLim q t : Measure ℝ) u - charFun (cutLaw q (2 * R) R t : Measure ℝ) u‖ ≤ cutErr d R t := by
  have h := ((ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 (tendsto_cutLaw_middle q t) u).sub_const
    (charFun (cutLaw q (2 * R) R t : Measure ℝ) u)).norm
  refine le_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop R] with n hn
  exact norm_charFun_cutLaw_sub_le q hR hn (by omega) t u

/-- The limit does not depend on the lengths of the two parts of the open chain, as long as both grow. -/
theorem tendsto_cutLaw (q : Fin d → ℝ) (t : ℝ) {L n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hL : Tendsto (fun j => L j - n j) atTop atTop) :
    Tendsto (fun j => cutLaw q (L j) (n j) t) atTop (𝓝 (transferLim q t)) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun u => ?_
  have hmin : Tendsto (fun j => min (n j) (L j - n j)) atTop atTop := Filter.tendsto_atTop.2 fun b =>
    ((tendsto_atTop.1 hn b).and (tendsto_atTop.1 hL b)).mono fun j h => le_min h.1 h.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun j => 2 * cutErr d (min (n j) (L j - n j)) t) atTop (𝓝 0) := by
    have := ((tendsto_cutErr d t).comp hmin).const_mul 2
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [hmin.eventually_ge_atTop 2] with j hj
  have h1 := norm_charFun_cutLaw_sub_le q hj (min_le_left _ _) (by omega : n j + min (n j) (L j - n j) ≤ L j) t u
  have h2 := norm_charFun_transferLim_sub_le q hj t u
  rw [norm_sub_rev] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)

/-- The even moments on the infinite chain. -/
theorem exists_transferLim_moment_le (q : Fin d → ℝ) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (t : ℝ), 2 ≤ R →
    32 * d * |t| ≤ R → Integrable (fun x : ℝ => x ^ (2 * k)) (transferLim q t : Measure ℝ) ∧
      ∫ x, x ^ (2 * k) ∂(transferLim q t : Measure ℝ) ≤
        ∫ x, x ^ (2 * k) ∂(cutLaw q (2 * R) R t : Measure ℝ) + C := by
  obtain ⟨C, hC0, hC⟩ := exists_cut_moment_le q k
  refine ⟨C, hC0, fun R t hR ht => integrable_pow_of_limit (tendsto_cutLaw_middle q t) ?_⟩
  filter_upwards [eventually_ge_atTop R] with n hn
  exact ⟨integrable_cutLaw q _ _ t _, hC (2 * n) n R t hR hn (by omega) ht⟩

/-! ### The scaling limit -/

/-- The length of the reference chains. -/
def refN (d : ℕ) [NeZero d] (t : ℝ) : ℕ := ⌈transferRate d * t⌉₊

lemma refN_spec : ∀ᶠ t in atTop, depthRate d * t ≤ refN d t ∧ (refN d t : ℝ) ≤ (transferRate d + 1) * t ∧
    2 ≤ refN d t ∧ 32 * d * |t| ≤ refN d t := by
  have hr := transferRate_pos (d := d)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2 / transferRate d)] with t ht ht2
  have h1 : transferRate d * t ≤ refN d t := Nat.le_ceil _
  have h2 : (refN d t : ℝ) < transferRate d * t + 1 := Nat.ceil_lt_add_one (by positivity)
  have h3 : 2 ≤ transferRate d * t := by rw [div_le_iff₀ hr] at ht2; linarith
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) h1, by linarith,
    by exact_mod_cast h3.trans h1, ?_⟩
  rw [abs_of_nonneg (by linarith)]
  exact le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)) h1

/-- The scaling limit of a family of laws of transferred charges: on the scale `√χ t^{1/4}` they converge weakly to
the law of `(2𝒟)^{1/4} √|G₁| G₂` with independent standard Gaussians, and all absolute moments converge. -/
structure TransferScaling (hd : 3 ≤ d) (χ : ℝ) (ρ : ℝ → ProbabilityMeasure ℝ) : Prop where
  law : Tendsto (fun t => scaleLaw (√χ * t ^ (1 / 4 : ℝ))⁻¹ (ρ t)) atTop (𝓝 (mixedGauss √(2 * diffCoef hd)))
  moments : ∀ s : ℝ, 0 < s → Tendsto (fun t => (∫ x, |x| ^ s ∂(ρ t : Measure ℝ)) / (χ ^ (s / 2) * t ^ (s / 4)))
    atTop (𝓝 ((2 * diffCoef hd) ^ (s / 4) * ((∫ x, |x| ^ (s / 2) ∂(gaussianReal 0 1)) *
      ∫ x, |x| ^ s ∂(gaussianReal 0 1))))

/-- Only the laws at large times matter. -/
lemma TransferScaling.congr {hd : 3 ≤ d} {χ : ℝ} {ρ ρ' : ℝ → ProbabilityMeasure ℝ} (h : TransferScaling hd χ ρ)
    (he : ∀ᶠ t in atTop, ρ t = ρ' t) : TransferScaling hd χ ρ' where
  law := h.law.congr' (he.mono fun t ht => by simp only [ht])
  moments s hs := (h.moments s hs).congr' (he.mono fun t ht => by simp only [ht])

/-- Laws whose characteristic functions and moments are close to those of the reference chains have the same
scaling limit. -/
theorem tendsto_of_close (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (hχ : 0 < chi q)
    {ρ : ℝ → ProbabilityMeasure ℝ}
    (h1 : ∀ᶠ t in atTop, ∀ u, ‖charFun (ρ t : Measure ℝ) u -
      charFun (cutLaw q (2 * refN d t) (refN d t) t : Measure ℝ) u‖ ≤ cutErr d (refN d t) t)
    (h2 : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, Integrable (fun x : ℝ => x ^ (2 * k)) (ρ t : Measure ℝ) ∧
      ∫ x, x ^ (2 * k) ∂(ρ t : Measure ℝ) ≤
        ∫ x, x ^ (2 * k) ∂(cutLaw q (2 * refN d t) (refN d t) t : Measure ℝ) + C) :
    TransferScaling hd (chi q) ρ := by
  have hN : ∀ᶠ t in atTop, depthRate d * t ≤ refN d t ∧ (refN d t : ℝ) ≤ (transferRate d + 1) * t :=
    refN_spec.mono fun t h => ⟨h.1, h.2.1⟩
  have hr := transferRate_pos (d := d)
  have hNtop : Tendsto (refN d) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop hr)
  have hDf : 0 ≤ 2 * diffCoef hd := by
    unfold diffCoef; have := dB_nonneg hd; positivity
  have herr : Tendsto (fun t => cutErr d (refN d t) t) atTop (𝓝 0) := by
    have h3 : Tendsto (fun R : ℕ => 64 * bondK d * ((R : ℝ) / 2 ^ R)) atTop (𝓝 0) := by
      have := (tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 2 by norm_num)).const_mul (64 * bondK d)
      simpa using this
    exact squeeze_zero' (Eventually.of_forall fun t => cutErr_nonneg _ _ _)
      (refN_spec.mono fun t h => cutErr_le h.2.2.2) (h3.comp hNtop)
  have hw : Tendsto (fun t => scaleLaw (√(chi q) * t ^ (1 / 4 : ℝ))⁻¹ (ρ t)) atTop
      (𝓝 (mixedGauss √(2 * diffCoef hd))) := by
    refine tendsto_of_seq_tendsto fun x hx => ProbabilityMeasure.tendsto_of_tendsto_charFun fun θ => ?_
    have h4 := (tendsto_charFun_charge hd hq hχ (refN d) hN θ).comp hx
    have h5 : Tendsto (fun j => charFun (scaleLaw (√(chi q) * (x j) ^ (1 / 4 : ℝ))⁻¹ (ρ (x j)) : Measure ℝ) θ -
        charFun (chargeLaw q (refN d (x j)) (x j) : Measure ℝ) θ) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ((hx.eventually h1).mono fun j hj => ?_) (herr.comp hx)
      rw [charFun_scaleLaw, chargeLaw, charFun_scaleLaw]; exact hj _
    have h6 := h5.add h4
    rw [zero_add] at h6
    exact h6.congr fun j => sub_add_cancel _ _
  refine ⟨hw, fun s hs => ?_⟩
  have h := tendsto_scaled_moment hχ (Real.sqrt_nonneg _) hw (fun k => ?_) hs
  · have e : √(2 * diffCoef hd) ^ (s / 2) = (2 * diffCoef hd) ^ (s / 4) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hDf]; congr 1; ring
    rwa [e] at h
  · obtain ⟨C, hC0, hC⟩ := h2 k
    obtain ⟨C₀, hC₀0, hC₀⟩ := exists_charge_pow_le (d := d) hd k
    obtain ⟨C', hCe⟩ : ∃ C', C' = C₀ * chi q ^ k := ⟨_, rfl⟩
    have hC0' : 0 ≤ C' := by rw [hCe]; positivity
    have hC' := hC₀ q hq
    rw [← hCe] at hC'
    refine ⟨C' * (transferRate d + 2) ^ ((k : ℝ) / 2) + C, ?_⟩
    filter_upwards [hC, hN, eventually_ge_atTop (1 : ℝ)] with t hCt hNt ht1
    have ht0 : 0 < t := by linarith
    refine ⟨hCt.1, hCt.2.trans ?_⟩
    have h7 : ∫ x, x ^ (2 * k) ∂(cutLaw q (2 * refN d t) (refN d t) t : Measure ℝ) ≤
        C' * (((transferRate d + 2) * t) ^ ((k : ℝ) / 2)) := by
      rw [cutLaw, ProbabilityMeasure.coe_mk, integral_pairLaw t _ (by fun_prop : Measurable fun x : ℝ => x ^ (2 * k))]
      refine (hC' (refN d t) t).trans (mul_le_mul_of_nonneg_left ?_ hC0')
      exact Real.rpow_le_rpow (by positivity) (by linarith [hNt.2]) (by positivity)
    rw [Real.mul_rpow (by positivity) ht0.le] at h7
    have h8 : 1 ≤ t ^ ((k : ℝ) / 2) := Real.one_le_rpow ht1 (by positivity)
    nlinarith

/-- **Transfer law on the infinite chain** (cor:transfer-law-infinite): the charge that crosses one bond up to the
time `t`, divided by `√χ t^{1/4}`, converges in law to `(2𝒟)^{1/4} √|G₁| G₂` with independent standard Gaussians,
and all absolute moments converge. -/
theorem tendsto_transferLim (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (hχ : 0 < chi q) :
    TransferScaling hd (chi q) (transferLim q) := by
  refine tendsto_of_close hd hq hχ (refN_spec.mono fun t h u => norm_charFun_transferLim_sub_le q h.2.2.1 t u)
    fun k => ?_
  obtain ⟨C, hC0, hC⟩ := exists_transferLim_moment_le q k
  exact ⟨C, hC0, refN_spec.mono fun t h => hC _ t h.2.2.1 h.2.2.2⟩

/-- **Transfer law on long open chains** (cor:transfer-law-infinite, last statement): the same limits for a cut that
divides an open chain into two parts with at least `transferRate d * t + 1` sites. The parts may be much longer. -/
theorem tendsto_open_transfer (hd : 3 ≤ d) {q : Fin d → ℝ} (hq : ∑ a, q a = 0) (hχ : 0 < chi q) {L n : ℝ → ℕ}
    (hn : ∀ᶠ t in atTop, transferRate d * t + 1 ≤ n t)
    (hL : ∀ᶠ t in atTop, transferRate d * t + 1 + n t ≤ L t) :
    TransferScaling hd (chi q) (fun t => cutLaw q (L t) (n t) t) := by
  have hr := transferRate_pos (d := d)
  have hsp : ∀ᶠ t in atTop, refN d t ≤ n t ∧ n t + refN d t ≤ L t := by
    filter_upwards [hn, hL, eventually_ge_atTop (0 : ℝ)] with t h1 h2 ht
    have h3 : (refN d t : ℝ) < transferRate d * t + 1 := Nat.ceil_lt_add_one (by positivity)
    constructor
    · exact_mod_cast (h3.le.trans h1)
    · have : ((n t + refN d t : ℕ) : ℝ) ≤ L t := by push_cast; linarith
      exact_mod_cast this
  refine tendsto_of_close hd hq hχ ?_ fun k => ?_
  · filter_upwards [hsp, refN_spec (d := d)] with t h1 h2 u
    exact norm_charFun_cutLaw_sub_le q h2.2.2.1 h1.1 h1.2 t u
  · obtain ⟨C, hC0, hC⟩ := exists_cut_moment_le q k
    refine ⟨C, hC0, ?_⟩
    filter_upwards [hsp, refN_spec (d := d)] with t h1 h2
    exact ⟨integrable_cutLaw q _ _ t _, hC _ _ _ t h2.2.2.1 h1.1 h1.2 h2.2.2.2⟩

end Kpz.Singlet
