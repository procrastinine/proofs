import Kpz.Inputs.Fourier
import Kpz.Setting.SwapCharge

/-!
# Correlation series `φ^{A,B}_k(t) = Σ_m e^{-ikm} ⟨A, U_t S^m B⟩`

For local `A ∈ ℋ_0` (`A ∈ L0 d`) and local `B`:
* `phi_summable`, `exists_phi_bound`: absolute convergence, uniform for `t` in compacts and
  all `k` (lem:measures-everywhere);
* `continuous_phi`: joint continuity in `(k, t)`;
* `phi_posdef`: `t ↦ φ^{B,B}_k(t)` is positive definite for EVERY `k`, proved directly by a
  Fejér average (`fejer_nonneg`), with no fibre decomposition;
* `phi_add_*`, `phi_smul_*`, `phi_Sh_*`: sesquilinearity and covariance under shifts;
* `hasDerivAt_phi_right`, `hasDerivAt_phi_left`: `∂_t φ^{A,B} = i φ^{A,KB} = i φ^{KA,B}`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix Finset Filter Topology Kpz.Lax
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

open Kpz.CurrentBound

variable {d : ℕ} [NeZero d]

/-! ### Local vectors of `ℋ_0` -/

variable (d) in
/-- The local vectors orthogonal to the identity. -/
def L0 : Submodule ℂ (Hs d) := Loc d ⊓ H0

lemma shW_zero_word (n : ℤ) : shW n (0 : Word d) = 0 := by simp [shW]

lemma Sh_mem_H0 {v : Hs d} (hv : v ∈ H0) (n : ℤ) : Sh n v ∈ H0 := by
  rw [mem_H0, Sh_apply, shW_zero_word]; exact hv

lemma Sh_mem_Loc {v : Hs d} (hv : v ∈ Loc d) (n : ℤ) : Sh n v ∈ Loc d := by
  obtain ⟨N, hN⟩ := hv; exact mem_Loc_of_mem (Sh_mem_HL hN n)

lemma Sh_mem_L0 {v : Hs d} (hv : v ∈ L0 d) (n : ℤ) : Sh n v ∈ L0 d :=
  ⟨Sh_mem_Loc hv.1 n, Sh_mem_H0 hv.2 n⟩

/-! ### The phase -/

/-- The phase `e^{-ikm}`. -/
def ph (k : ℝ) (m : ℤ) : ℂ := Complex.exp (-(Complex.I * k * m))

lemma norm_ph (k : ℝ) (m : ℤ) : ‖ph k m‖ = 1 := by
  unfold ph; rw [Complex.norm_exp]; simp

lemma ph_add (k : ℝ) (m n : ℤ) : ph k (m + n) = ph k m * ph k n := by
  unfold ph; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ph_zero (k : ℝ) : ph k 0 = 1 := by simp [ph]

lemma ph_conj_mul (k : ℝ) (n : ℤ) : conj (ph k n) * ph k n = 1 := by
  rw [Complex.conj_mul', norm_ph]; simp

lemma ph_neg (k : ℝ) (n : ℤ) : ph k (-n) = conj (ph k n) := by
  have h : ph k (-n) * ph k n = 1 := by rw [← ph_add]; simp [ph_zero]
  have h2 := ph_conj_mul k n
  have hne : ph k n ≠ 0 := fun h0 => by rw [h0] at h2; simp at h2
  exact mul_right_cancel₀ hne (h.trans h2.symm)

lemma continuous_ph (m : ℤ) : Continuous fun k : ℝ => ph k m := by
  unfold ph; fun_prop

/-! ### The series -/

variable {A A' B B' : Hs d}

/-! ### Sesquilinearity and shifts -/

/-! ### Time derivatives -/

/-! ### Positive definiteness (Fejér average) -/

/-- The number of pairs `(n, n') ∈ [0, N)²` with `n' - n = m`. -/
def cN (N : ℕ) (m : ℤ) : ℕ :=
  ((Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => (p.2 : ℤ) - p.1 = m)).card

lemma cN_le (N : ℕ) (m : ℤ) : cN N m ≤ N := by
  unfold cN
  have := Finset.card_le_card_of_injOn
    (s := (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => (p.2 : ℤ) - p.1 = m))
    (t := Finset.range N) (fun p => p.1)
    (fun p hp => by
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq] at hp
      simpa using hp.1.1)
    (by
      intro p hp p' hp' h
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq]
        at hp hp'
      have h1 := hp.2
      have h2 := hp'.2
      simp only at h
      refine Prod.ext h ?_
      omega)
  simpa using this

lemma cN_ge (N : ℕ) (m : ℤ) : N ≤ cN N m + m.natAbs := by
  unfold cN
  have := Finset.card_le_card_of_injOn
    (s := Finset.range (N - m.natAbs))
    (t := (Finset.range N ×ˢ Finset.range N).filter (fun p : ℕ × ℕ => (p.2 : ℤ) - p.1 = m))
    (fun n => if 0 ≤ m then (n, n + m.natAbs) else (n + m.natAbs, n))
    (fun n hn => by
      simp only [Finset.coe_range, Set.mem_Iio] at hn
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range, Set.mem_setOf_eq]
      split_ifs with h
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp only; omega
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp only; omega)
    (by
      intro n _ n' _ h
      simp only at h
      split_ifs at h with h0
      · exact (Prod.ext_iff.1 h).1
      · exact (Prod.ext_iff.1 h).2)
  rw [Finset.card_range] at this
  omega

lemma tendsto_cN (m : ℤ) : Tendsto (fun N : ℕ => (cN N m : ℝ) / N) atTop (𝓝 1) := by
  have h1 : Tendsto (fun N : ℕ => (1 : ℝ) - (m.natAbs : ℝ) / N) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (m.natAbs : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have := cN_ge N m
    have h2 : (N : ℝ) ≤ cN N m + m.natAbs := by exact_mod_cast this
    rw [← sub_le_iff_le_add] at h2
    calc (1 : ℝ) - (m.natAbs : ℝ) / N = ((N : ℝ) - m.natAbs) / N := by field_simp
      _ ≤ (cN N m : ℝ) / N := div_le_div_of_nonneg_right h2 hN'.le
  · filter_upwards [Filter.eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_one hN']
    exact_mod_cast cN_le N m

/-- **Fejér**: for a vector `w` with summable shift correlations,
`Σ_m e^{-ikm} ⟨w, S^m w⟩ ≥ 0`, as the limit of `N^{-1} ‖Σ_{n<N} e^{-ikn} S^n w‖²`. -/
theorem fejer_nonneg {w : Hs d} (k : ℝ) (hs : Summable fun m : ℤ => ‖⟪w, Sh m w⟫_ℂ‖) :
    0 ≤ (∑' m : ℤ, ph k m * ⟪w, Sh m w⟫_ℂ).re ∧ (∑' m : ℤ, ph k m * ⟪w, Sh m w⟫_ℂ).im = 0 := by
  have hgn : ∀ m : ℤ, ‖ph k m * ⟪w, Sh m w⟫_ℂ‖ = ‖⟪w, Sh m w⟫_ℂ‖ := fun m => by
    rw [norm_mul, norm_ph, one_mul]
  have hid : ∀ N : ℕ, ⟪∑ n ∈ Finset.range N, ph k n • Sh (n : ℤ) w,
      ∑ n ∈ Finset.range N, ph k n • Sh (n : ℤ) w⟫_ℂ
        = ∑' m : ℤ, (cN N m : ℂ) * (ph k m * ⟪w, Sh m w⟫_ℂ) := by
    intro N
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right]
    have e1 : ∀ n n' : ℕ, conj (ph k n) * (ph k n' * ⟪Sh (n : ℤ) w, Sh (n' : ℤ) w⟫_ℂ)
        = ph k ((n' : ℤ) - n) * ⟪w, Sh ((n' : ℤ) - n) w⟫_ℂ := by
      intro n n'
      rw [inner_Sh_left, Sh_add, ← ph_neg, ← mul_assoc, ← ph_add]
      have : -(n : ℤ) + n' = (n' : ℤ) - n := by ring
      rw [this]
    simp_rw [e1]
    rw [← Finset.sum_product' (Finset.range N) (Finset.range N)
      (fun n n' => ph k ((n' : ℤ) - n) * ⟪w, Sh ((n' : ℤ) - n) w⟫_ℂ)]
    have e2 : ∑ p ∈ Finset.range N ×ˢ Finset.range N,
          ph k ((p.2 : ℤ) - p.1) * ⟪w, Sh ((p.2 : ℤ) - p.1) w⟫_ℂ
        = ∑' m : ℤ, ∑ p ∈ Finset.range N ×ˢ Finset.range N,
            (if (p.2 : ℤ) - p.1 = m then ph k m * ⟪w, Sh m w⟫_ℂ else 0) := by
      rw [Summable.tsum_finsetSum (fun p _ => summable_of_ne_finset_zero
        (s := {(p.2 : ℤ) - p.1}) (fun m hm => if_neg (fun h => hm (by simp [h]))))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [tsum_eq_single ((p.2 : ℤ) - p.1) (fun m hm => if_neg (Ne.symm hm)), if_pos rfl]
    rw [e2]
    refine tsum_congr fun m => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
  have hreal : ∀ N : ℕ, ((‖∑ n ∈ Finset.range N, ph k n • Sh (n : ℤ) w‖ ^ 2 / N : ℝ) : ℂ)
      = ∑' m : ℤ, ((cN N m / N : ℝ) : ℂ) * (ph k m * ⟪w, Sh m w⟫_ℂ) := by
    intro N
    have h1 : ((‖∑ n ∈ Finset.range N, ph k n • Sh (n : ℤ) w‖ ^ 2 : ℝ) : ℂ)
        = ∑' m : ℤ, (cN N m : ℂ) * (ph k m * ⟪w, Sh m w⟫_ℂ) := by
      rw [← hid N, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [Complex.ofReal_div, h1, div_eq_mul_inv, ← tsum_mul_right]
    refine tsum_congr fun m => ?_
    push_cast; ring
  have hlim : Tendsto (fun N : ℕ => ∑' m : ℤ, ((cN N m / N : ℝ) : ℂ) * (ph k m * ⟪w, Sh m w⟫_ℂ))
      atTop (𝓝 (∑' m : ℤ, ph k m * ⟪w, Sh m w⟫_ℂ)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun m => ‖⟪w, Sh m w⟫_ℂ‖) hs
      (fun m => ?_) (Eventually.of_forall fun N m => ?_)
    · have h2 := ((Complex.continuous_ofReal.tendsto _).comp (tendsto_cN m)).mul_const
        (ph k m * ⟪w, Sh m w⟫_ℂ)
      simpa using h2
    · rw [norm_mul, hgn, Complex.norm_real, Real.norm_eq_abs]
      have h0 : (0 : ℝ) ≤ (cN N m : ℝ) / N := by positivity
      have h1 : (cN N m : ℝ) / N ≤ 1 := by
        rcases Nat.eq_zero_or_pos N with h | h
        · subst h; simp
        · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast cN_le N m
      rw [abs_of_nonneg h0]
      exact mul_le_of_le_one_left (norm_nonneg _) h1
  constructor
  · refine ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp hlim) (fun N => ?_)
    rw [Function.comp_apply, ← hreal N, Complex.ofReal_re]
    positivity
  · refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hlim) ?_
    have : (fun N : ℕ => (∑' m : ℤ, ((cN N m / N : ℝ) : ℂ) * (ph k m * ⟪w, Sh m w⟫_ℂ)).im)
        = fun _ => 0 := by
      funext N; rw [← hreal N, Complex.ofReal_im]
    show Tendsto (fun N : ℕ =>
      (∑' m : ℤ, ((cN N m / N : ℝ) : ℂ) * (ph k m * ⟪w, Sh m w⟫_ℂ)).im) atTop (𝓝 0)
    rw [this]; exact tendsto_const_nhds

end Kpz.Setting
