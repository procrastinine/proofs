import Kpz.Experiment.WallSummable

/-!
# The product state in infinite volume (thm:wall (i), lem:singlet-response)

For a vector `A` of `ℋ` whose word coefficients decay faster than every exponential of the word
diameter, the product state with one-site density `1 + μ s_x q` is the absolutely convergent
word series `ω_μ(A) = Σ_w μ^{|supp w|} Re(conj(ρ_w) A_w)` (`productState`); on vectors
supported in a finite interval it is the finite-volume product state (`productState_local`).
For every Hermitian nearest-neighbour bond `η`, `𝒫_μ(t) = ω_μ(N_t)` (`polarization`) and:

* `frame_polarization_limit`: `ω^{Λ_n}_μ(A_n) → 𝒫_μ(t)` for `Λ_n = [1-n, n]` (the finite-volume
  step of the proof of thm:wall);
* `polarization_eq_limit`: `ω^{Λ_n}_μ(N_t) → 𝒫_μ(t)`;
* `hasDerivAt_polarization_words`: `μ ↦ 𝒫_μ(t)` is differentiable at `0`, with derivative the sum
  over the one-letter words (`firstPolarization`), and `frame_derivative_limit`: the
  finite-volume derivatives converge to it.

The permutation chain is the swap bond: `wallTransfer q t μ = 𝒫_μ(t)` for `swapBond d`.
-/

noncomputable section
open Filter Set Finset Matrix Real MeasureTheory
open scoped Topology InnerProductSpace
namespace Kpz.Experiment

open Kpz.Rows Kpz.Setting Kpz.Transport
variable {d : ℕ} [NeZero d]

/-- **The product state `ω_μ` with one-site density `1 + μ s_x q`** (thm:wall, lem:singlet-response),
on vectors of `ℋ`, as its word expansion: `ω_μ(A) = Σ_w μ^{|supp w|} Re(conj(ρ_w) A_w)`, where
`ρ_w = Π_{x ∈ supp w} s_x c_{w_x}(q)` (`wallWord`; `c_a(q)` is the coefficient of `q` on the
one-site basis matrix `a`), so that `μ^{|supp w|} ρ_w` is the coefficient of the product density
on the word `w`. -/
def productState (q : Matrix (Fin d) (Fin d) ℂ) (μ : ℝ) (A : Hs d) : ℝ :=
  ∑' w : Word d, μ ^ w.support.card * wallAmplitude q A w

/-- On a vector supported in the frame `[b, b+L)`, `ω_μ` is the normalized trace against the
product density `⊗_{b ≤ x < b+L} (1 + μ s_x q_x)`. -/
theorem productState_local {q : Matrix (Fin d) (Fin d) ℂ} (hq : trace q = 0) (μ : ℝ) {b : ℤ}
    {L : ℕ} {A : Hs d} (hA : A ∈ HL (Iv b L)) : productState q μ A = wallExpectation q μ b L A := by
  rw [wallExpectation_sum hq, productState]
  refine tsum_eq_sum fun w hw => ?_
  have h0 : A w = 0 := hA w (fun h => hw (mem_wds.mpr h))
  simp [wallAmplitude, h0]

/-- `𝒫_μ(t) = ω_μ(∫_0^t τ_u(j_0) du)` for the chain of the bond `η` (thm:wall, lem:singlet-response). -/
def polarization (η : Bond d) (q : Matrix (Fin d) (Fin d) ℂ) (t μ : ℝ) : ℝ :=
  productState q μ (η.Nt q t)

/-- The infinite-volume polarization transferred by the wall product state of the permutation
chain. -/
abbrev wallTransfer (q : Matrix (Fin d) (Fin d) ℂ) (t μ : ℝ) : ℝ := polarization (swapBond d) q t μ

lemma wallTransfer_eq (q : Matrix (Fin d) (Fin d) ℂ) (t μ : ℝ) :
    wallTransfer q t μ = ∑' w : Word d, μ^w.support.card*wallAmplitude q (Nt q t) w := by
  rw [wallTransfer, polarization, productState, Nt_swap]

/-- The one-letter part of the word expansion. -/
def firstWallWord (q : Matrix (Fin d) (Fin d) ℂ) (A : Hs d) (w : Word d) : ℝ :=
  if w.support.card=1 then wallAmplitude q A w else 0

/-- The sum over the one-letter words, the derivative of `μ ↦ 𝒫_μ(t)` at `μ = 0`. -/
def firstPolarization (η : Bond d) (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) : ℝ :=
  ∑' w : Word d, firstWallWord q (η.Nt q t) w

section Infinite

variable (η : Bond d) {q : Matrix (Fin d) (Fin d) ℂ}

theorem summable_polarization (t μ : ℝ) :
    Summable (fun w : Word d => μ ^ w.support.card * wallAmplitude q (η.Nt q t) w) := by
  obtain ⟨g, hg, H⟩ := frame_summable_majorant η q t (max 1 |μ|) (le_max_left _ _)
  apply Summable.of_norm_bounded hg
  intro w
  exact (by rw [Real.norm_eq_abs, abs_mul, abs_pow]; gcongr; exact le_max_right 1 |μ| :
    _ ≤ _).trans (H w).1

/-- `μ ↦ 𝒫_μ(t)` is differentiable at `μ = 0`, with derivative the sum over the one-letter
words. -/
theorem hasDerivAt_polarization_words (t : ℝ) :
    HasDerivAt (polarization η q t) (firstPolarization η q t) 0 := by
  obtain ⟨g, hg, H⟩ := frame_summable_majorant η q t 1 le_rfl
  let f (μ : ℝ) (w : Word d) := (μ⁻¹ * (μ ^ w.support.card - (0 : ℝ) ^ w.support.card)) *
    wallAmplitude q (η.Nt q t) w
  have hf (w : Word d) : Tendsto (fun μ => f μ w) (𝓝[≠] 0)
      (𝓝 (firstWallWord q (η.Nt q t) w)) := by
    have hp := (hasDerivAt_pow w.support.card (0 : ℝ)).tendsto_slope_zero
    have h := hp.mul_const (wallAmplitude q (η.Nt q t) w)
    cases e : w.support.card with
    | zero => simp [f, firstWallWord, e]
    | succ n => cases n with
      | zero => simpa [f, firstWallWord, e, smul_eq_mul] using! h
      | succ n => simpa [f, firstWallWord, e, smul_eq_mul] using! h
  have hb : ∀ᶠ μ : ℝ in 𝓝[≠] 0, ∀ w, ‖f μ w‖ ≤ g w := by
    have hsmall : ∀ᶠ μ : ℝ in 𝓝[≠] 0, |μ| < 1 := eventually_nhdsWithin_of_eventually_nhds
      ((continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1)))
    filter_upwards [hsmall, self_mem_nhdsWithin] with μ hm hne
    change μ ≠ 0 at hne
    intro w
    have h := (H w).1
    simp only [one_pow, one_mul] at h
    change ‖(μ⁻¹ * (μ ^ w.support.card - 0 ^ w.support.card)) *
      wallAmplitude q (η.Nt q t) w‖ ≤ _
    cases e : w.support.card with
    | zero =>
      simp only [pow_zero, sub_self, mul_zero, zero_mul, norm_zero]; exact (abs_nonneg _).trans h
    | succ n =>
      rw [zero_pow (by omega), sub_zero, pow_succ', ← mul_assoc, inv_mul_cancel₀ hne, one_mul,
        Real.norm_eq_abs, abs_mul, abs_pow]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hm.le)).trans h
  have hsum := tendsto_tsum_of_dominated_convergence hg hf hb
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  apply hsum.congr'
  filter_upwards with μ
  simp only [zero_add, smul_eq_mul, polarization, productState,
    ← (summable_polarization η t μ).tsum_sub (summable_polarization η t 0), ← tsum_mul_left]
  exact tsum_congr (fun _ => by dsimp [f]; ring)

private theorem frame_words (w : Word d) : ∀ᶠ n : ℕ in atTop, w ∈ wds (1-(n:ℤ)) (2*n) := by
  filter_upwards [bond_exhaustion (Setting.bd w)] with n hn
  apply mem_wds.mpr
  intro x hx
  have h := natAbs_le_bd (Finset.mem_coe.mp hx)
  change _ ≤ _ ∧ _ < _
  omega

private theorem finite_words_limit (t : ℝ) (f : Word d → ℝ) (g : Word d → ℝ)
    (hg : Summable g) (H : ∀ (n : ℕ) (w : Word d),
      |f w * wallAmplitude q (η.frameTransfer q (1 - (n : ℤ)) (2 * n) t) w| ≤ g w) :
    Tendsto (fun n : ℕ => ∑ w ∈ wds (1 - (n : ℤ)) (2 * n),
      f w * wallAmplitude q (η.frameTransfer q (1 - (n : ℤ)) (2 * n) t) w) atTop
        (𝓝 (∑' w : Word d, f w * wallAmplitude q (η.Nt q t) w)) := by
  classical
  let F (n : ℕ) (w : Word d) := if w ∈ wds (1 - (n : ℤ)) (2 * n) then
    f w * wallAmplitude q (η.frameTransfer q (1 - (n : ℤ)) (2 * n) t) w else 0
  have hc (w : Word d) : Continuous (fun A : Hs d => f w * wallAmplitude q A w) := by
    have hw : Continuous (fun A : Hs d => A w) := by
      have he : (fun A : Hs d => A w) = (innerSL ℂ (ew w) : Hs d →L[ℂ] ℂ) :=
        funext (fun A => (inner_ew_left w A).symm)
      rw [he]; exact (innerSL ℂ (ew w)).continuous
    exact continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul hw))
  have he (n : ℕ) : (∑' w : Word d, F n w) = ∑ w ∈ wds (1 - (n : ℤ)) (2 * n),
      f w * wallAmplitude q (η.frameTransfer q (1 - (n : ℤ)) (2 * n) t) w := by
    rw [tsum_eq_sum (s := wds (1 - (n : ℤ)) (2 * n)) (fun w hw => by simp [F, hw])]
    exact Finset.sum_congr rfl (fun w hw => by simp [F, hw])
  simp_rw [← he]
  apply tendsto_tsum_of_dominated_convergence hg
  · intro w
    apply ((hc w).continuousAt.tendsto.comp (η.tendsto_frameTransfer t)).congr'
    filter_upwards [frame_words w] with n hn
    simp [F, hn]
  · exact Eventually.of_forall (fun n w => by
      by_cases h : w ∈ wds (1 - (n : ℤ)) (2 * n)
      · simpa [F, h, Real.norm_eq_abs] using H n w
      · simp [F, h]; exact (abs_nonneg _).trans (H n w))

/-- **The finite-volume step** (proof of thm:wall): for every real `μ`,
`ω^{Λ_n}_μ(A_n) → 𝒫_μ(t)` as `n → ∞`. -/
theorem frame_polarization_limit (hq : trace q = 0) (t μ : ℝ) :
    Tendsto (fun n : ℕ => wallExpectation q μ (1 - (n : ℤ)) (2 * n)
      (η.frameTransfer q (1 - (n : ℤ)) (2 * n) t)) atTop (𝓝 (polarization η q t μ)) := by
  obtain ⟨g, hg, H⟩ := frame_summable_majorant η q t (max 1 |μ|) (le_max_left _ _)
  simp_rw [wallExpectation_sum hq]
  apply finite_words_limit η t _ g hg
  intro n w
  rw [abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 |μ|) _)
    (abs_nonneg _)).trans ((H w).2 _ _)

/-- The frames `Λ_n` exhaust the words. -/
lemma tendsto_wds_frames :
    Tendsto (fun n : ℕ => (wds (1 - (n : ℤ)) (2 * n) : Finset (Word d))) atTop atTop := by
  refine Filter.tendsto_atTop_finset_of_monotone (fun m n hmn w hw => ?_) (fun w => ?_)
  · have h := mem_wds.mp hw
    refine mem_wds.mpr fun x hx => ?_
    have := h hx
    simp only [Iv, Set.mem_ofPred_eq] at this ⊢
    push_cast at this ⊢
    omega
  · exact (frame_words w).exists

/-- **The infinite-volume product state is the limit of the finite-volume ones**:
`𝒫_μ(t) = ω_μ(N_t) = lim_n ω^{Λ_n}_μ(N_t)`. -/
theorem polarization_eq_limit (hq : trace q = 0) (t μ : ℝ) :
    Tendsto (fun n : ℕ => wallExpectation q μ (1 - (n : ℤ)) (2 * n) (η.Nt q t)) atTop
      (𝓝 (polarization η q t μ)) := by
  simp_rw [wallExpectation_sum hq]
  exact ((summable_polarization η t μ).hasSum).comp tendsto_wds_frames

/-- The derivatives at `μ = 0` of the finite-volume product states on `A_n` converge to the sum
over the one-letter words. -/
theorem frame_derivative_limit (t : ℝ) :
    Tendsto (fun n : ℕ => ∑ w ∈ wds (1 - (n : ℤ)) (2 * n), firstWallWord q
      (η.frameTransfer q (1 - (n : ℤ)) (2 * n) t) w) atTop (𝓝 (firstPolarization η q t)) := by
  obtain ⟨g, hg, H⟩ := frame_summable_majorant η q t 1 le_rfl
  have he (A : Hs d) (w : Word d) : firstWallWord q A w
      = (if w.support.card = 1 then (1 : ℝ) else 0) * wallAmplitude q A w := by
    by_cases h : w.support.card = 1 <;> simp [firstWallWord, h]
  simp only [firstPolarization, he]
  apply finite_words_limit η t _ g hg
  intro n w
  have h := (H w).2 (1 - (n : ℤ)) (2 * n)
  simp only [one_pow, one_mul] at h
  split_ifs <;> simp only [one_mul, zero_mul, abs_zero]
  · exact h
  · exact (abs_nonneg _).trans h

end Infinite

end Kpz.Experiment
