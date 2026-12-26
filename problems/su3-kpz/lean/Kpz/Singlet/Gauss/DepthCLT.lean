import Kpz.Singlet.Gauss.DepthVector
import Kpz.Singlet.Gauss.Rows

/-!
# The characteristic function of the depth difference

On the open Temperley–Lieb chain of `2n` sites let `A = (D_n - v n)/√t`, where `D_n` is the depth at the
middle cut, and let `Y = τ^Λ_t(A)`. If `n = N(t)` lies between two constant multiples of `t`, then

  `τ(e^{-iθA} e^{iθY}) → exp(-θ² d_B / 2)`,  `t → ∞`

(`tendsto_depth_trace`). The left side is the characteristic function of the depth difference
`(|x'_n| - |x_n|)/√t` in the two-measurement law.

`exists_local_pair` approximates `A` and `Y`: up to a small error in the normalized Hilbert–Schmidt
norm, `A` is a sum of translates of one local operator over the left half of the chain, and `Y - A` is a
finite sum of stripes (`exists_stripes`). The block central limit theorem applies to the approximations
(`family_chf`), and the variance is that of the transferred hidden charge, `V_σ(t)/t → d_B`.
-/

noncomputable section

open Filter Topology MeasureTheory Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.TraceState
open scoped InnerProductSpace ComplexConjugate Matrix

namespace Kpz.Singlet

variable {d : ℕ} [NeZero d]

/-- The number of sites on each side of the cut, per unit of time, that the argument needs. -/
def depthRate (d : ℕ) [NeZero d] : ℝ := max (depthSpeed d) (‖VE (tlB d)‖ + 2)

lemma depthRate_pos : 0 < depthRate d :=
  lt_of_lt_of_le (by have := norm_nonneg (VE (tlB d)); linarith : (0 : ℝ) < ‖VE (tlB d)‖ + 2) (le_max_right _ _)

/-- The centred depth at the cut `n`, on the scale `√t`. -/
def depA (n : ℕ) (t : ℝ) : Op d (2 * n) :=
  (((√t)⁻¹ : ℝ) : ℂ) • (depO n - ((vel d * n : ℝ) : ℂ) • (1 : Op d (2 * n)))

lemma depA_conjTranspose (n : ℕ) (t : ℝ) : (depA n t : Op d (2 * n))ᴴ = depA n t := by
  unfold depA depO
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, dg_conjTranspose,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

lemma evo_depA_sub (n : ℕ) (t : ℝ) :
    evo (tlH d (2 * n)) t (depA n t) - depA n t =
      (((√t)⁻¹ : ℝ) : ℂ) • (evo (tlH d (2 * n)) t (depO n) - depO n) := by
  have h1 : evo (tlH d (2 * n)) t (1 : Op d (2 * n)) = 1 :=
    evo_of_commute (Commute.one_right (tlH d (2 * n))) t
  unfold depA
  rw [evo_smul, evo_sub, evo_smul, h1, ← smul_sub, sub_sub_sub_cancel_right]

/-- The centred depth and the translates of a vector close to the hidden density. -/
lemma norm_depth_sub_translates_le (hd : 3 ≤ d) {n ρ : ℕ} (hρ : ρ ≤ n) (c : Kf d) :
    ‖Setting.emb (1 - (n : ℤ)) (2 * n) (depO (d := d) n) - ((vel d * n : ℝ) : ℂ) • (Setting.one : Hs d) -
      ∑ l ∈ Finset.Ioc ((ρ : ℤ) - n) 0, Sh l (c : Hs d)‖ ≤
      depthK + ρ * ‖aHid (d := d)‖ + √n * ‖aK hd - c‖ := by
  have h1 := norm_depthV_sub_le (d := d) hd (n := n) (L := 2 * n) (by omega)
  have hsplit : ∑ m ∈ Finset.Ioc (-(n : ℤ)) 0, Sh m (aHid (d := d)) =
      ∑ m ∈ Finset.Ioc (-(n : ℤ)) ((ρ : ℤ) - n), Sh m (aHid (d := d)) +
        ∑ m ∈ Finset.Ioc ((ρ : ℤ) - n) 0, Sh m (aHid (d := d)) := by
    rw [← Finset.sum_union]
    · refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
      simp only [Finset.mem_union, Finset.mem_Ioc]; omega
    · rw [Finset.disjoint_left]; intro x hx hx'
      rw [Finset.mem_Ioc] at hx hx'; omega
  have h2 : ‖∑ m ∈ Finset.Ioc (-(n : ℤ)) ((ρ : ℤ) - n), Sh m (aHid (d := d))‖ ≤ ρ * ‖aHid (d := d)‖ := by
    refine (norm_sum_le_of_le _ fun m _ => (LinearIsometryEquiv.norm_map (Sh (d := d) m) _).le).trans (le_of_eq ?_)
    rw [Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
    congr 2; omega
  have h3 : ‖∑ m ∈ Finset.Ioc ((ρ : ℤ) - n) 0, Sh m (aHid (d := d)) -
      ∑ l ∈ Finset.Ioc ((ρ : ℤ) - n) 0, Sh l (c : Hs d)‖ ≤ √n * ‖aK hd - c‖ := by
    have e : ∑ m ∈ Finset.Ioc ((ρ : ℤ) - n) 0, Sh m (aHid (d := d)) -
        ∑ l ∈ Finset.Ioc ((ρ : ℤ) - n) 0, Sh l (c : Hs d) =
        ∑ l ∈ Finset.Ioc ((ρ : ℤ) - n) 0, Sh l ((aK hd - c : Kf d) : Hs d) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← map_sub]; rfl
    rw [e]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [norm_sq_sum_Sh, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [Int.card_Ioc]
    exact_mod_cast (by omega : (0 - ((ρ : ℤ) - n)).toNat ≤ n)
  rw [hsplit] at h1
  obtain ⟨x, hx⟩ : ∃ x, x = Setting.emb (1 - (n : ℤ)) (2 * n) (depO (d := d) n) -
    ((vel d * n : ℝ) : ℂ) • (Setting.one : Hs d) := ⟨_, rfl⟩
  rw [← hx] at h1 ⊢
  have e : x - ∑ l ∈ Finset.Ioc ((ρ : ℤ) - n) 0, Sh l (c : Hs d) =
      (x - (∑ m ∈ Finset.Ioc (-(n : ℤ)) ((ρ : ℤ) - n), Sh m (aHid (d := d)) +
        ∑ m ∈ Finset.Ioc ((ρ : ℤ) - n) 0, Sh m (aHid (d := d)))) +
      ∑ m ∈ Finset.Ioc (-(n : ℤ)) ((ρ : ℤ) - n), Sh m (aHid (d := d)) +
      (∑ m ∈ Finset.Ioc ((ρ : ℤ) - n) 0, Sh m (aHid (d := d)) -
        ∑ l ∈ Finset.Ioc ((ρ : ℤ) - n) 0, Sh l (c : Hs d)) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  linarith

omit [NeZero d] in
/-- Finitely many local vectors have a common support. -/
lemma exists_common_support [NeZero d] (c : ℕ → Hs d) (hc : ∀ j, c j ∈ Loc d) (J : ℕ) :
    ∃ ρ : ℕ, ∀ j < J, c j ∈ HL (Iv (-(ρ : ℤ)) (2 * ρ + 1)) := by
  choose r hr using hc
  refine ⟨(Finset.range J).sup r, fun j hj => HL_mono ?_ (hr j)⟩
  have : r j ≤ (Finset.range J).sup r := Finset.le_sup (Finset.mem_range.2 hj)
  exact Iv_subset (by omega) (by push_cast; omega)

/-- A family in terms of sums of translates on the infinite chain. -/
lemma emb_famSum {n ρ J : ℕ} (g : ℕ → ℤ → ℝ) (M : ℕ → Op d (2 * ρ + 1)) (s : ℝ) :
    Setting.emb (1 - (n : ℤ)) (2 * n) (famSum n ρ J g M s) =
      (s : ℂ) • ∑ j ∈ Finset.range J, ∑ l ∈ Finset.Ioc ((ρ : ℤ) - n) (n - ρ),
        (g j l : ℂ) • Sh l (Setting.emb (-(ρ : ℤ)) (2 * ρ + 1) (M j)) := by
  unfold famSum
  rw [Setting.emb_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Setting.emb_smul, emb_rowSum]

/-- **Local approximation of the centred depth and of its evolution.** Up to an error `δ` in the
normalized Hilbert–Schmidt norm, both are weighted sums of translates of finitely many trace-zero
matrices, which do not depend on the time. -/
theorem exists_local_pair (hd : 3 ≤ d) {A : ℝ} (hA : 0 ≤ A) (N : ℝ → ℕ)
    (hN : ∀ᶠ t in atTop, depthRate d * t ≤ N t ∧ (N t : ℝ) ≤ A * t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (ρ J : ℕ) (M : ℕ → Op d (2 * ρ + 1)) (g h : ℝ → ℕ → ℤ → ℝ), (∀ j, TraceState.tau (M j) = 0) ∧
      (∀ t j l, |g t j l| ≤ 1) ∧ (∀ t j l, |h t j l| ≤ 1) ∧ ∀ᶠ t in atTop, ρ ≤ N t ∧
        n2 (depA (N t) t - famSum (N t) ρ J (g t) M (√t)⁻¹) ≤ δ ∧
        n2 (evo (tlH d (2 * N t)) t (depA (N t) t) - famSum (N t) ρ J (h t) M (√t)⁻¹) ≤ δ := by
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁, δ₁ = δ / (4 * (√A + 1)) := ⟨_, rfl⟩
  have hδ₁0 : 0 < δ₁ := by rw [hδ₁]; positivity
  have hδ₁A : √A * δ₁ ≤ δ / 4 := by
    rw [hδ₁, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.sqrt_nonneg A]
  have hδ₁1 : δ₁ ≤ δ / 4 := by
    rw [hδ₁, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.sqrt_nonneg A]
  obtain ⟨K, w, b, hw, hbL, hstr⟩ := exists_stripes (d := d) hd hδ₁0
  obtain ⟨c, hcL, hc⟩ := Metric.mem_closure_iff.1 (dense_D0 (d := d) (aK hd)) δ₁ hδ₁0
  rw [dist_eq_norm] at hc
  -- the family of local vectors
  obtain ⟨e, he⟩ : ∃ e : ℕ → Kf d, e = fun j => if j = 0 then c else b (j - 1) := ⟨_, rfl⟩
  have he0 : e 0 = c := by rw [he]; rfl
  have hes : ∀ j, e (j + 1) = b j := fun j => by rw [he]; simp
  have heL : ∀ j, (e j : Hs d) ∈ Loc d := fun j => by
    rcases j with _ | j
    · rw [he0]; exact hcL
    · rw [hes]; exact hbL j
  obtain ⟨ρ, hρ⟩ := exists_common_support (fun j => (e j : Hs d)) heL (K + 1)
  obtain ⟨M, hM⟩ : ∃ M : ℕ → Op d (2 * ρ + 1),
      M = fun j => if j < K + 1 then toMat (-(ρ : ℤ)) (2 * ρ + 1) (e j : Hs d) else 0 := ⟨_, rfl⟩
  have hMe : ∀ j < K + 1, Setting.emb (-(ρ : ℤ)) (2 * ρ + 1) (M j) = (e j : Hs d) := fun j hj => by
    rw [hM]; simp only [ite_eq_left hj]; exact emb_eq_of_mem (hρ j hj)
  have hMτ : ∀ j, TraceState.tau (M j) = 0 := fun j => by
    by_cases hj : j < K + 1
    · rw [tau_eq_tau_emb (-(ρ : ℤ)), hMe j hj]; exact (Kf_le_H0 (e j).2)
    · rw [hM]; simp only [ite_eq_right hj]; unfold TraceState.tau; simp
  -- the weights
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℝ → ℤ, m = fun j t => ⌊w j * t⌋ := ⟨_, rfl⟩
  have hm1 : ∀ j t, |(m j t : ℝ) - w j * t| ≤ 1 := fun j t => by
    rw [hm, abs_le]
    constructor <;> linarith [Int.floor_le (w j * t), Int.lt_floor_add_one (w j * t)]
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ → ℝ, g = fun j l => if j = 0 then (if l ≤ 0 then 1 else 0) else 0 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℕ → ℤ → ℝ, h = fun t j l => if j = 0 then (if l ≤ 0 then 1 else 0) else
      stripeW (m (j - 1) t) l := ⟨_, rfl⟩
  refine ⟨ρ, K + 1, M, fun _ => g, h, hMτ, fun _ j l => ?_, fun t j l => ?_, ?_⟩
  · rw [hg]; dsimp only; split_ifs <;> norm_num
  · rw [hh]; dsimp only
    split_ifs
    · norm_num
    · norm_num
    · exact abs_stripeW_le _ _
  obtain ⟨err, herr0, herr⟩ := exists_transfer_error (d := d) hd
  have hNinf : Tendsto N atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' atTop ?_
      (tendsto_id.const_mul_atTop (depthRate_pos (d := d))))
    filter_upwards [hN] with t ht using ht.1
  have hsq : Tendsto (fun t : ℝ => (√t)⁻¹ * (depthK + ρ * ‖aHid (d := d)‖)) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).mul_const (depthK + ρ * ‖aHid (d := d)‖)
    rwa [zero_mul] at this
  filter_upwards [hN, hstr m hm1, eventually_ge_atTop ((ρ : ℝ) + 1), eventually_ge_atTop (1 : ℝ),
    hNinf.eventually (eventually_ge_atTop (max 2 ρ)),
    (herr0.comp hNinf).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 4)),
    hsq.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < δ / 4))]
    with t hNt hst htρ ht1 hNρ herrt hsqt
  obtain ⟨n, hn⟩ : ∃ n, n = N t := ⟨_, rfl⟩
  rw [Function.comp_apply] at herrt
  rw [← hn] at hNt hNρ herrt ⊢
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < √t := Real.sqrt_pos.2 ht0
  have hs1 : (√t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ht1)
  have hρn : ρ ≤ n := (le_max_right _ _).trans hNρ
  have hrange : ∀ j < K, (ρ : ℤ) - n ≤ m j t ∧ m j t ≤ n - ρ := by
    intro j hj
    have h1 := hw j (Finset.mem_range.2 hj)
    have h2 : (‖VE (tlB d)‖ + 2) * t ≤ n := (mul_le_mul_of_nonneg_right (le_max_right _ _) ht0.le).trans hNt.1
    have h3 : |(m j t : ℝ)| ≤ (n : ℝ) - ρ := by
      have h4 := abs_sub_abs_le_abs_sub (m j t : ℝ) (w j * t)
      have h5 := hm1 j t
      rw [abs_mul, abs_of_pos ht0] at h4
      have h6 := mul_le_mul_of_nonneg_right h1 ht0.le
      linarith
    rw [abs_le] at h3
    constructor
    · have : ((ρ : ℤ) - n : ℝ) ≤ m j t := by push_cast; linarith [h3.1]
      exact_mod_cast this
    · have : (m j t : ℝ) ≤ ((n : ℤ) - ρ : ℝ) := by push_cast; exact h3.2
      exact_mod_cast this
  -- the two sums on the infinite chain
  have hG : Setting.emb (1 - (n : ℤ)) (2 * n) (famSum n ρ (K + 1) g M (√t)⁻¹) =
      (((√t)⁻¹ : ℝ) : ℂ) • ∑ l ∈ Finset.Ioc ((ρ : ℤ) - n) 0, Sh l (c : Hs d) := by
    rw [emb_famSum, Finset.sum_range_succ', hMe 0 (by omega), he0, hg]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, Complex.ofReal_zero, zero_smul,
      Finset.sum_const_zero, zero_add]
    rw [sum_leftW (by omega)]
  have hH : Setting.emb (1 - (n : ℤ)) (2 * n) (famSum n ρ (K + 1) (h t) M (√t)⁻¹) =
      (((√t)⁻¹ : ℝ) : ℂ) • (∑ j ∈ Finset.range K, stripe (m j t) (b j : Hs d) +
        ∑ l ∈ Finset.Ioc ((ρ : ℤ) - n) 0, Sh l (c : Hs d)) := by
    rw [emb_famSum, Finset.sum_range_succ', hMe 0 (by omega), he0, hh]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, ite_true, Nat.add_sub_cancel]
    rw [sum_leftW (by omega)]
    refine congrArg (fun x => (((√t)⁻¹ : ℝ) : ℂ) • (x + ∑ l ∈ Finset.Ioc ((ρ : ℤ) - n) 0, Sh l (c : Hs d)))
      (Finset.sum_congr rfl fun j hj => ?_)
    have hj' := Finset.mem_range.1 hj
    rw [hMe (j + 1) (by omega), hes]
    exact sum_stripeW (hrange j hj').1 (hrange j hj').2 (by omega) (by omega) _
  have hAemb : Setting.emb (1 - (n : ℤ)) (2 * n) (depA (d := d) n t) = (((√t)⁻¹ : ℝ) : ℂ) •
      (Setting.emb (1 - (n : ℤ)) (2 * n) (depO (d := d) n) - ((vel d * n : ℝ) : ℂ) • (Setting.one : Hs d)) := by
    unfold depA
    rw [Setting.emb_smul, Setting.emb_sub, Setting.emb_smul, setting_emb_one]
  have hE := norm_depth_sub_translates_le (d := d) hd hρn c
  have hbase : (√t)⁻¹ * (depthK + ρ * ‖aHid (d := d)‖ + √n * ‖aK hd - c‖) ≤ δ / 4 + δ / 4 := by
    have h1 : √(n : ℝ) ≤ √A * √t := by
      rw [← Real.sqrt_mul hA]; exact Real.sqrt_le_sqrt hNt.2
    have h2 : √(n : ℝ) * ‖aK hd - c‖ ≤ √A * √t * δ₁ :=
      mul_le_mul h1 hc.le (norm_nonneg _) (by positivity)
    have h3 : (√t)⁻¹ * (√A * √t * δ₁) = √A * δ₁ := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hs0).le
    rw [mul_add]
    linarith
  have hsn : ‖(((√t)⁻¹ : ℝ) : ℂ)‖ = (√t)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 hs0).le]
  refine ⟨hρn, ?_, ?_⟩
  · rw [← norm_emb_eq_n2 (1 - (n : ℤ)), Setting.emb_sub, hG, hAemb, ← smul_sub, norm_smul, hsn]
    refine (mul_le_mul_of_nonneg_left hE (inv_pos.2 hs0).le).trans (hbase.trans (by linarith))
  · have hT := herr n t ((le_max_left _ _).trans hNρ) ht0.le
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) ht0.le).trans hNt.1)
    have hY : Setting.emb (1 - (n : ℤ)) (2 * n) (evo (tlH d (2 * n)) t (depA (d := d) n t)) =
        Setting.emb (1 - (n : ℤ)) (2 * n) (depA (d := d) n t) + (((√t)⁻¹ : ℝ) : ℂ) •
          Setting.emb (1 - (n : ℤ)) (2 * n) (evo (tlH d (2 * n)) t (depO n) - depO n) := by
      rw [← Setting.emb_smul, ← evo_depA_sub, ← Setting.emb_add, add_sub_cancel]
    rw [← norm_emb_eq_n2 (1 - (n : ℤ)), Setting.emb_sub, hH, hY, hAemb, ← smul_add, ← smul_sub, norm_smul, hsn]
    obtain ⟨x, hx⟩ : ∃ x, x = Setting.emb (1 - (n : ℤ)) (2 * n) (depO (d := d) n) -
      ((vel d * n : ℝ) : ℂ) • (Setting.one : Hs d) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = Setting.emb (1 - (n : ℤ)) (2 * n)
      (evo (tlH d (2 * n)) t (depO (d := d) n) - depO n) := ⟨_, rfl⟩
    obtain ⟨z, hz⟩ : ∃ z, z = ∑ l ∈ Finset.Ioc ((ρ : ℤ) - n) 0, Sh l (c : Hs d) := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = ∑ j ∈ Finset.range K, stripe (m j t) (b j : Hs d) := ⟨_, rfl⟩
    rw [← hx, ← hz] at hE
    rw [← hy] at hT
    rw [← hs] at hst
    rw [← hx, ← hy, ← hz, ← hs]
    have e1 : x + y - (s + z) = (x - z) + (y + hidN t) - (hidN t + s) := by abel
    have h1 : ‖x + y - (s + z)‖ ≤ (depthK + ρ * ‖aHid (d := d)‖ + √n * ‖aK hd - c‖) + err n + δ₁ * √t := by
      rw [e1]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hE hT)) hst)
    have h0err : 0 ≤ err n := (norm_nonneg _).trans hT
    calc (√t)⁻¹ * ‖x + y - (s + z)‖ ≤ (√t)⁻¹ * ((depthK + ρ * ‖aHid (d := d)‖ + √n * ‖aK hd - c‖) +
          err n + δ₁ * √t) := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hs0).le
      _ = (√t)⁻¹ * (depthK + ρ * ‖aHid (d := d)‖ + √n * ‖aK hd - c‖) + (√t)⁻¹ * err n + δ₁ := by
          field_simp
      _ ≤ (δ / 4 + δ / 4) + 1 * (δ / 4) + δ / 4 := by
          refine add_le_add (add_le_add hbase (mul_le_mul hs1 herrt.le h0err zero_le_one)) hδ₁1
      _ = δ := by ring

/-! ### The limit -/

/-- The variance of the change of the depth is that of the transferred hidden charge. -/
lemma tendsto_n2_evo_depA_sub (hd : 3 ≤ d) (N : ℝ → ℕ) (hN : ∀ᶠ t in atTop, depthRate d * t ≤ N t) :
    Tendsto (fun t => n2 (evo (tlH d (2 * N t)) t (depA (N t) t) - depA (N t) t)) atTop (𝓝 √(dB hd)) := by
  obtain ⟨err, herr0, herr⟩ := exists_transfer_error (d := d) hd
  have hNinf : Tendsto N atTop atTop := by
    refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' atTop hN
      (tendsto_id.const_mul_atTop (depthRate_pos (d := d))))
  have h1 : Tendsto (fun t => √(hidV (d := d) t / t)) atTop (𝓝 √(dB hd)) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_hidV_atTop hd)
  refine tendsto_of_tendsto_of_dist h1 ?_
  refine squeeze_zero' (Eventually.of_forall fun t => dist_nonneg) ?_ (herr0.comp hNinf)
  filter_upwards [hN, hNinf.eventually (eventually_ge_atTop 2), eventually_ge_atTop (1 : ℝ)] with t hNt hN2 ht1
  have ht0 : 0 < t := by linarith
  have hs0 : 0 < √t := Real.sqrt_pos.2 ht0
  have hs1 : (√t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ht1)
  have hT := herr (N t) t hN2 ht0.le ((mul_le_mul_of_nonneg_right (le_max_left _ _) ht0.le).trans hNt)
  rw [evo_depA_sub, n2_smul, ← norm_emb_eq_n2 (1 - (N t : ℤ)), Complex.norm_real,
    Real.norm_of_nonneg (inv_pos.2 hs0).le]
  have e : √(hidV (d := d) t / t) = (√t)⁻¹ * ‖hidN (d := d) t‖ := by
    rw [hidV, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), div_eq_inv_mul]
  rw [e, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hs0), Function.comp_apply]
  have h2 := abs_norm_sub_norm_le (Setting.emb (1 - (N t : ℤ)) (2 * N t)
    (evo (tlH d (2 * N t)) t (depO (d := d) (N t)) - depO (N t))) (-hidN (d := d) t)
  rw [norm_neg, sub_neg_eq_add] at h2
  have h3 := h2.trans hT
  have h4 := (abs_nonneg _).trans h3
  rw [abs_sub_comm]
  exact (mul_le_mul hs1 h3 (abs_nonneg _) zero_le_one).trans (one_mul _).le

/-- **The characteristic function of the depth difference tends to that of a Gaussian** with variance
`d_B`, for cuts `N(t)` between two constant multiples of `t`. -/
theorem tendsto_depth_trace (hd : 3 ≤ d) {A : ℝ} (N : ℝ → ℕ)
    (hN : ∀ᶠ t in atTop, depthRate d * t ≤ N t ∧ (N t : ℝ) ≤ A * t) (θ : ℝ) :
    Tendsto (fun t => TraceState.tau (expI (depA (N t) t : Op d (2 * N t)) (-θ) *
        expI (evo (tlH d (2 * N t)) t (depA (N t) t)) θ)) atTop
      (𝓝 ((Real.exp (-(θ ^ 2 * dB hd / 2)) : ℝ) : ℂ)) := by
  have hd0 : 0 < d := by omega
  have hA : 0 ≤ A := by
    obtain ⟨t, ht, ht1⟩ := (hN.and (eventually_gt_atTop (0 : ℝ))).exists
    have h1 := (mul_pos (depthRate_pos (d := d)) ht1).le.trans (ht.1.trans ht.2)
    exact nonneg_of_mul_nonneg_left h1 ht1
  have hdB : 0 ≤ dB hd := integral_nonneg fun w => abs_nonneg w
  have hvar := tendsto_n2_evo_depA_sub hd N (hN.mono fun t ht => ht.1)
  have hcont : Continuous fun x : ℝ => Real.exp (-(θ ^ 2 * x ^ 2 / 2)) := by fun_prop
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := √(dB hd))) (ε / 4) (by positivity)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (η / 4) (ε / (8 * (|θ| + 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ η / 4 := by rw [hδ]; exact min_le_left _ _
  have hδ2 : |θ| * (δ + δ) ≤ ε / 4 := by
    have h1 : δ ≤ ε / (8 * (|θ| + 1)) := by rw [hδ]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg θ]
  obtain ⟨ρ, J, M, g, h, hM, hg, hh, hev⟩ := exists_local_pair hd hA N hN hδ0
  obtain ⟨T, hT⟩ := family_chf ρ J hM θ hA (ε := ε / 4) (by positivity)
  have hall : ∀ᶠ t in atTop, dist (TraceState.tau (expI (depA (N t) t : Op d (2 * N t)) (-θ) *
        expI (evo (tlH d (2 * N t)) t (depA (N t) t)) θ)) ((Real.exp (-(θ ^ 2 * dB hd / 2)) : ℝ) : ℂ) < ε := by
    filter_upwards [hev, hN, eventually_ge_atTop T,
      (Metric.tendsto_nhds.1 hvar) (η / 4) (by positivity)] with t ht hNt htT hvt
    obtain ⟨hρ, hX, hZ⟩ := ht
    obtain ⟨X, hXd⟩ : ∃ X, X = hermPart (famSum (N t) ρ J (g t) M (√t)⁻¹) := ⟨_, rfl⟩
    obtain ⟨Z, hZd⟩ : ∃ Z, Z = hermPart (famSum (N t) ρ J (h t) M (√t)⁻¹) := ⟨_, rfl⟩
    have hAh := depA_conjTranspose (d := d) (N t) t
    have hYh : (evo (tlH d (2 * N t)) t (depA (d := d) (N t) t))ᴴ = evo (tlH d (2 * N t)) t (depA (N t) t) := by
      rw [evo_conjTranspose tlH_conjTranspose, hAh]
    have hX' := (n2_sub_hermPart_le hAh _).trans hX
    have hZ' := (n2_sub_hermPart_le hYh _).trans hZ
    rw [← hXd] at hX'
    rw [← hZd] at hZ'
    have h1 := norm_tau_pair_sub_le hd0 hAh (by rw [hXd]; exact hermPart_conjTranspose _ : Xᴴ = X) hYh
      (by rw [hZd]; exact hermPart_conjTranspose _ : Zᴴ = Z) θ
    have h1' := h1.trans ((mul_le_mul_of_nonneg_left (add_le_add hX' hZ') (abs_nonneg θ)).trans hδ2)
    have h2 := hT t htT (N t) hρ hNt.2 (g t) (h t) (hg t) (hh t)
    rw [← hXd, ← hZd] at h2
    -- the variances
    have h3 : |n2 (Z - X) - √(dB hd)| < η := by
      have e1 : Z - X = (evo (tlH d (2 * N t)) t (depA (N t) t) - depA (N t) t) +
          ((depA (N t) t - X) - (evo (tlH d (2 * N t)) t (depA (N t) t) - Z)) := by abel
      have e2 : evo (tlH d (2 * N t)) t (depA (d := d) (N t) t) - depA (N t) t = (Z - X) +
          ((evo (tlH d (2 * N t)) t (depA (N t) t) - Z) - (depA (N t) t - X)) := by abel
      have b1 := n2_add_le (evo (tlH d (2 * N t)) t (depA (d := d) (N t) t) - depA (N t) t)
        ((depA (N t) t - X) - (evo (tlH d (2 * N t)) t (depA (N t) t) - Z))
      have b2 := n2_add_le (Z - X)
        ((evo (tlH d (2 * N t)) t (depA (d := d) (N t) t) - Z) - (depA (N t) t - X))
      have b3 := n2_sub_le (depA (N t) t - X) (evo (tlH d (2 * N t)) t (depA (d := d) (N t) t) - Z)
      have b4 := n2_sub_le (evo (tlH d (2 * N t)) t (depA (d := d) (N t) t) - Z) (depA (N t) t - X)
      rw [← e1] at b1
      rw [← e2] at b2
      rw [Real.dist_eq, abs_lt] at hvt
      rw [abs_lt]
      constructor <;> linarith [hvt.1, hvt.2]
    have h4 := hη' (x := n2 (Z - X)) (by rw [Real.dist_eq]; exact h3)
    rw [Real.sq_sqrt hdB, Real.dist_eq] at h4
    have h4' : ‖((Real.exp (-(θ ^ 2 * n2 (Z - X) ^ 2 / 2)) : ℝ) : ℂ) -
        ((Real.exp (-(θ ^ 2 * dB hd / 2)) : ℝ) : ℂ)‖ < ε / 4 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact h4
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (norm_sub_le_norm_sub_add_norm_sub _
      (TraceState.tau (expI X (-θ) * expI Z θ)) _) ?_
    have h5 := norm_sub_le_norm_sub_add_norm_sub (TraceState.tau (expI X (-θ) * expI Z θ))
      ((Real.exp (-(θ ^ 2 * n2 (Z - X) ^ 2 / 2)) : ℝ) : ℂ) ((Real.exp (-(θ ^ 2 * dB hd / 2)) : ℝ) : ℂ)
    linarith
  exact eventually_atTop.1 hall |>.imp fun a ha n hn => ha n hn.le

end Kpz.Singlet
