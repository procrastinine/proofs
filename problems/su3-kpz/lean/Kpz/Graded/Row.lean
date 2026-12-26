import Kpz.Graded.Size
import Kpz.ZeroMomentum.Channel
import Kpz.Yangian.Reflected

/-!
# The rows of the graded chain

* `rows`: for a Hermitian traceless charge `q ≠ 0` on the even colours the rows of the gates with `u ≠ 0` satisfy
  `ChannelRow`; the weights are `p_i (1 - ν_i)` with `Σ_i p_i = τ(Q²)`.
* `growing_rows`: there are `a, C, g > 0` and `s₀` such that the row with `u = s ≥ s₀` gives
  `a s ≤ C s² I_k([-v,v])^{1/2} + ∫_{|ω|≥v} dI_k/|ω|` and `a s D_k² ≤ ∫ |ω| dS_k` for every `v > 0` and every `k` with
  `s² D_k ≤ g`.
-/

noncomputable section

open Matrix Finset MeasureTheory Kpz.LaxFamily Kpz.Rows Kpz.CurrentBound Kpz.Setting Kpz.Lax Kpz.ZeroMomentum Kpz.Fibre
open scoped Kronecker

namespace Kpz.Graded

variable {d : ℕ} {odd : Fin d → Prop} [DecidablePred odd] [NeZero d]

/-! ### The charges of the chain -/

lemma bond_conserves {q : Matrix (Fin d) (Fin d) ℂ} (hq : Block odd q) : (bond odd).Conserves q := by
  change toCfg (swapM odd) * (loc 0 q + loc 1 q) = (loc 0 q + loc 1 q) * toCfg (swapM odd)
  rw [← toCfg_kron_one, ← toCfg_one_kron, ← toCfg_add, ← toCfg_mul, ← toCfg_mul]
  congr 1
  ext ⟨a, c⟩ ⟨b, e⟩
  have h1 := swapM_sum odd a c (fun y => (kroneckerMap (· * ·) q 1 + kroneckerMap (· * ·) 1 q : Matrix _ _ ℂ) y (b, e))
  have h2 := swapM_sum' odd b e (fun y => (kroneckerMap (· * ·) q 1 + kroneckerMap (· * ·) 1 q : Matrix _ _ ℂ) (a, c) y)
  simp only [smul_eq_mul] at h1 h2
  rw [Matrix.mul_apply, Matrix.mul_apply, h1, sum_congr rfl fun y _ => mul_comm _ _, h2]
  simp only [Matrix.add_apply, kronecker_apply, Matrix.one_apply]
  have g1 : ∀ x y z : Fin d, q x y * sg odd z x = q x y * sg odd z y := fun x y z => by
    rw [sg_comm odd z x, sg_comm odd z y, sg_block hq]
  by_cases hae : a = e <;> by_cases hcb : c = b
  · subst hae; subst hcb
    simp only [ite_true, mul_one, one_mul]
    rw [sg_comm odd c a, add_comm]
  · subst hae
    simp only [ite_true, hcb, ite_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    have := g1 c b a
    rw [sg_comm odd b a]; linear_combination this
  · subst hcb
    simp only [ite_true, hae, ite_false, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    have := g1 a e c
    rw [sg_comm odd a c]; linear_combination this
  · simp [hae, hcb]

lemma bond_reflection : rv (bond odd).h = (bond odd).h := by
  change rv (toCfg (swapM odd)) = toCfg (swapM odd)
  rw [Kpz.Yangian.rv_toCfg]
  congr 1
  ext ⟨a, c⟩ ⟨b, e⟩
  change (if c = b ∧ a = e then sg odd c a else 0) = if a = e ∧ c = b then sg odd a c else 0
  simp only [and_comm, sg_comm odd c a]

/-- A vanishing current forces a charge to be scalar, regardless of the colour parities. -/
lemma jcur2_ne_zero_of_trace (odd : Fin d → Prop) [DecidablePred odd] {q : Matrix (Fin d) (Fin d) ℂ} (hne : q ≠ 0) (h0 : trace q = 0) :
    (bond odd).jcur2 q ≠ 0 := fun h => by
  have h1 : toCfg (swapM odd * kroneckerMap (· * ·) 1 q - kroneckerMap (· * ·) 1 q * swapM odd) = 0 := by
    rw [toCfg_sub, toCfg_mul, toCfg_mul, toCfg_one_kron]
    exact (smul_eq_zero.1 h).resolve_left Complex.I_ne_zero
  have h2 : ∀ a c b e : Fin d, sg odd a c * ((if c = b then 1 else 0) * q a e) =
      sg odd b e * ((if a = e then 1 else 0) * q c b) := fun a c b e => by
    have g := congrFun (congrFun h1 (cfgEquiv d (a, c))) (cfgEquiv d (b, e))
    have g1 := swapM_sum odd a c (fun y => (kroneckerMap (· * ·) 1 q : Matrix _ _ ℂ) y (b, e))
    have g2 := swapM_sum' odd b e (fun y => (kroneckerMap (· * ·) 1 q : Matrix _ _ ℂ) (a, c) y)
    simp only [smul_eq_mul] at g1 g2
    rw [toCfg, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.mul_apply, g1, sum_congr rfl fun y _ => mul_comm _ _, g2] at g
    simp only [kronecker_apply, Matrix.one_apply] at g
    exact sub_eq_zero.1 g
  obtain ⟨x, y, hxy⟩ : ∃ x y, q x y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (Matrix.ext hcon)
  by_cases e : x = y
  · subst e
    have h3 : ∀ z, q z z = q x x := fun z => by
      have g := h2 x z z x
      rw [ite_eq_left rfl, ite_eq_left rfl, one_mul, one_mul, sg_comm odd z x] at g
      exact (mul_left_cancel₀ (show sg odd x z ≠ 0 by unfold sg; split <;> simp) g).symm
    have h4 : trace q = d * q x x := by
      rw [Matrix.trace, sum_congr rfl fun z _ => (by rw [diag_apply, h3 z] : q.diag z = q x x), sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [h0] at h4
    exact (mul_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne d)) hxy) h4.symm
  · have g := h2 x x x y
    rw [ite_eq_left rfl, ite_eq_right e, one_mul, zero_mul, mul_zero] at g
    exact (mul_ne_zero (show sg odd x x ≠ 0 by unfold sg; split <;> simp) hxy) g

lemma iota_pos_of_trace (odd : Fin d → Prop) [DecidablePred odd] {q : Matrix (Fin d) (Fin d) ℂ} (hH : qᴴ = q) (hne : q ≠ 0) (h0 : trace q = 0) :
    0 < (bond odd).iota q := by
  refine div_pos (pow_pos (lt_of_le_of_ne (norm_nonneg _) fun h => jcur2_ne_zero_of_trace odd hne h0 ?_) 2) (chi_pos hH hne)
  have h1 : nrmA ((bond odd).jcur2 q) = 0 := by rw [← norm_emb (0 : ℤ)]; exact h.symm
  rw [nrmA_eq, div_eq_zero_iff] at h1
  exact hn_eq_zero (h1.resolve_right (Real.sqrt_pos.2 (by have := NeZero.pos d; positivity)).ne')

lemma jcur2_ne_zero {q : Matrix (Fin d) (Fin d) ℂ} (_hq : OnEven odd q) (hne : q ≠ 0) (h0 : trace q = 0) :
    (bond odd).jcur2 q ≠ 0 := jcur2_ne_zero_of_trace odd hne h0

lemma iota_pos {q : Matrix (Fin d) (Fin d) ℂ} (_hq : OnEven odd q) (hH : qᴴ = q) (hne : q ≠ 0) (h0 : trace q = 0) :
    0 < (bond odd).iota q := iota_pos_of_trace odd hH hne h0

/-! ### The rows -/


lemma wt_self {s : ℕ} (hs : 1 ≤ s) : (s : ℝ) ^ 2 ≤ wt s s ∧ wt s s ≤ 2 * (s : ℝ) ^ 2 := by
  have h : (1 : ℝ) ≤ s := by exact_mod_cast hs
  unfold wt
  constructor <;> nlinarith

/-- **The rows of the graded chain.** -/
theorem rows (s : ℕ) {q : Matrix (Fin d) (Fin d) ℂ} (hq : OnEven odd q) (hH : qᴴ = q) (h0 : trace q = 0)
    (hne : q ≠ 0) [Nonempty (Sec odd s)] {u : ℝ} (hu : u ≠ 0) :
    ∃ (κ : Type) (_ : Fintype κ) (ν p : κ → ℝ), (∀ i, 0 ≤ p i) ∧
      ∑ i, p i = (Fintype.card (Sec odd s) : ℝ)⁻¹ * hs (total odd s q) ∧
      (∀ i, numEven odd / (d * wt s u) ≤ 1 - ν i) ∧ (∀ i, (u ^ 2 - ((s : ℝ) + 1) ^ 2 / 4) / wt s u ≤ ν i) ∧
      ChannelRow (gate odd s u) (bond odd) (total odd s q) q ν (fun i => p i * (1 - ν i)) ((2 * u / wt s u : ℝ) : ℂ) := by
  have hQ := total_mem s hq h0
  have hmem : ∀ n : ℕ, (gate odd s u).channel^[n] (total odd s q) ∈ adj odd s := fun n => by
    induction n with
    | zero => exact hQ
    | succ n ih => rw [Function.iterate_succ_apply']; exact channel_mem s u ih
  obtain ⟨κ, hκ, ν, p, hp, hm, he⟩ := matrix_moments (T := channelL odd s u) (fun A hA => channel_mem s u hA)
    (fun A hA B hB => channel_symm s u hA hB) hQ
  have hgap : ∀ i, numEven odd / (d * wt s u) ≤ 1 - ν i := fun i => by
    obtain ⟨A, hA, hne, hE⟩ := he i
    exact channel_gap s hA hne hE
  have hbot : ∀ i, (u ^ 2 - ((s : ℝ) + 1) ^ 2 / 4) / wt s u ≤ ν i := fun i => by
    obtain ⟨A, hA, hne, hE⟩ := he i
    exact channel_bottom s hA hne hE
  have hn := (total_size s hq hH h0 hne).1
  have hW := wt_pos s u
  have hrad : ∀ i, |ν i| < 1 := fun i => by
    have h1 : 0 < (numEven odd : ℝ) / (d * wt s u) := div_pos (by exact_mod_cast (by omega : 0 < numEven odd))
      (mul_pos (Nat.cast_pos.2 (NeZero.pos d)) hW)
    have h2 : -1 < (u ^ 2 - ((s : ℝ) + 1) ^ 2 / 4) / wt s u := by
      rw [lt_div_iff₀ hW]
      have := sq_pos_of_ne_zero hu
      unfold wt; linarith
    exact abs_lt.2 ⟨h2.trans_le (hbot i), by linarith [hgap i]⟩
  have hQH : (total odd s q)ᴴ = total odd s q := by rw [total_star, hH]
  rw [hQH] at hm
  have hmom : ∀ n : ℕ, Gate.tauA ((total odd s q - (gate odd s u).channel (total odd s q)) *
      (gate odd s u).channel^[n] (total odd s q)) =
        ∑ i, (((Fintype.card (Sec odd s) : ℝ)⁻¹ * p i * (1 - ν i) : ℝ) : ℂ) * (ν i : ℂ) ^ n := fun n => by
    have h1 : trace (total odd s q * (gate odd s u).channel^[n] (total odd s q)) = ∑ i, (p i : ℂ) * (ν i : ℂ) ^ n := hm n
    have h2 : trace (total odd s q * (gate odd s u).channel^[n + 1] (total odd s q)) =
        ∑ i, (p i : ℂ) * (ν i : ℂ) ^ (n + 1) := hm (n + 1)
    unfold Gate.tauA
    rw [sub_mul, trace_sub, channel_trace s u hQ (hmem n), ← Function.iterate_succ_apply' (gate odd s u).channel, h1, h2, ← sum_sub_distrib,
      mul_sum]
    refine sum_congr rfl fun i _ => ?_
    push_cast; ring
  refine ⟨κ, hκ, ν, fun i => (Fintype.card (Sec odd s) : ℝ)⁻¹ * p i, fun i => mul_nonneg (by positivity) (hp i), ?_, hgap,
    hbot, ⟨⟨_, _, drift odd s u⟩, gate_comm s hq.block u, hrad, fun i => ?_, fun n => ?_, fun n => ?_⟩⟩
  · rw [← mul_sum]
    congr 1
    apply Complex.ofReal_injective
    rw [← trace_star_self, hQH]
    have h1 : trace (total odd s q * total odd s q) = ∑ i, (p i : ℂ) * (ν i : ℂ) ^ 0 := hm 0
    rw [h1]
    simp
  · exact mul_nonneg (mul_nonneg (by positivity) (hp i)) (by linarith [(abs_lt.1 (hrad i)).2])
  · rw [charge_pairing s (hmem n).1 hq.block hH h0, hmom]
  · rw [current_pairing s (hmem n).1 hq.block hH h0, hmom]

omit [NeZero d] in
lemma OnEven.register {q : Matrix (Fin d) (Fin d) ℂ} (hq : OnEven odd q) (hne : q ≠ 0) (s : ℕ) :
    Nonempty (Sec odd s) := by
  obtain ⟨a₀, ha₀⟩ : ∃ a, ¬odd a := by
    by_contra hcon
    push Not at hcon
    exact hne (Matrix.ext fun a b => by
      by_contra h; exact (hq a b h).1 (hcon a))
  exact nonempty_sec odd ha₀ s

/-- The bound on the charge defect is uniform in momentum. Only the
lower bound on the flux requires a restriction on momentum. -/
theorem growing_channels {q : Matrix (Fin d) (Fin d) ℂ} (hq : OnEven odd q) (hH : qᴴ = q)
    (h0 : trace q = 0) (hne : q ≠ 0) :
    ∃ a C g : ℝ, 0 < a ∧ 0 < C ∧ 0 < g ∧ ∀ s : ℕ, 2 * d ≤ s →
      ∃ (κ : Type) (_ : Fintype κ) (ν A : κ → ℝ) (c : ℂ),
        ChannelRow (gate odd s s) (bond odd) (total odd s q) q ν A c ∧
        ∀ k, Real.sqrt (ChannelRow.defect q ν A k) ≤ C * (s : ℝ) ^ 2 ∧
          ((s : ℝ) ^ 2 * Dk k ≤ g → a * s ≤ ChannelRow.flux q ν A c k) := by
  have hn := (total_size 0 hq hH h0 hne).1
  have hχ := chi_pos hH hne
  have hhs := hs_pos hne
  obtain ⟨n, hnn⟩ : ∃ n : ℝ, n = numEven odd := ⟨_, rfl⟩
  have hn2 : 2 ≤ n := by rw [hnn]; exact_mod_cast hn
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  refine ⟨(chi q)⁻¹ * hs q / (8 * (n * (n + 1))), Real.sqrt ((chi q)⁻¹ * (4 * d / n) * hs q), n / (2 * d), by positivity,
    Real.sqrt_pos.2 (by positivity), by positivity, fun s hsd => ?_⟩
  have hs1 : 1 ≤ s := by have := NeZero.pos d; omega
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hs0 : (0 : ℝ) < s := by linarith
  have := hq.register hne s
  obtain ⟨κ, _, ν, p, hp, hsum, hgap, hbot, X⟩ := rows s hq hH h0 hne (u := s) hs0.ne'
  obtain ⟨-, D, hD, hDl, hDu⟩ := total_size s hq hH h0 hne
  have hcard : (0 : ℝ) < Fintype.card (Sec odd s) := Nat.cast_pos.2 Fintype.card_pos
  rw [← hnn] at hgap hDl hDu
  obtain ⟨hW1, hW2⟩ := wt_self hs1
  have hW := wt_pos s s
  -- the weights
  have hnd : (n : ℝ) * (n + 1) * D = Fintype.card (Sec odd s) * (n * (n + 1) * ((Fintype.card (Sec odd s) : ℝ)⁻¹ * D)) := by
    field_simp
  obtain ⟨E, hE⟩ : ∃ E, E = (Fintype.card (Sec odd s) : ℝ)⁻¹ * D := ⟨_, rfl⟩
  have hsum' : ∑ i, p i = E * hs q := by rw [hsum, hD, hE, mul_assoc]
  rw [← hE] at hnd
  have hE1 : (s : ℝ) ^ 2 / (4 * (n * (n + 1))) ≤ E := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (s : ℝ) / 2 ≤ ((s - d : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have : (2 * d : ℝ) ≤ s := by exact_mod_cast hsd
      linarith
    have h2 : ((s : ℝ) / 2) ^ 2 ≤ ((s - d : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [hnd, mul_comm (((s - d : ℕ) : ℝ) ^ 2)] at hDl
    have h3 := le_of_mul_le_mul_left hDl hcard
    nlinarith
  have hE2 : E ≤ (s : ℝ) ^ 2 := by
    rw [hnd, mul_comm _ (Fintype.card (Sec odd s) : ℝ)] at hDu
    have h3 := le_of_mul_le_mul_left hDu hcard
    have h4 : (s : ℝ) ^ 2 + n * s ≤ n * (n + 1) * (s : ℝ) ^ 2 := by
      have h5 : (s : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith
      have h6 : n * s ≤ n * (s : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h5 (by linarith)
      have h7 : (n + 1) * (s : ℝ) ^ 2 ≤ n * ((n + 1) * (s : ℝ) ^ 2) := le_mul_of_one_le_left (by positivity) (by linarith)
      linarith
    exact le_of_mul_le_mul_left (h3.trans h4) (by positivity)
  have hP1 : (s : ℝ) ^ 2 / (4 * (n * (n + 1))) * hs q ≤ ∑ i, p i := by
    rw [hsum']; exact mul_le_mul_of_nonneg_right hE1 hhs.le
  have hP2 : ∑ i, p i ≤ (s : ℝ) ^ 2 * hs q := by
    rw [hsum']; exact mul_le_mul_of_nonneg_right hE2 hhs.le
  have hg : ∀ i, n / (2 * d * (s : ℝ) ^ 2) ≤ 1 - ν i := fun i => by
    refine le_trans ?_ (hgap i)
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
  have hν0 : ∀ i, 0 ≤ ν i := fun i => by
    refine le_trans (div_nonneg ?_ hW.le) (hbot i)
    nlinarith
  have hg0 : 0 < n / (2 * d * (s : ℝ) ^ 2) := by positivity
  refine ⟨κ, inferInstance, ν, _, _, X, fun k => ?_⟩
  have hdef : Real.sqrt (ChannelRow.defect q ν (fun i => p i * (1 - ν i)) k) ≤
      Real.sqrt ((chi q)⁻¹ * (4 * d / n) * hs q) * (s : ℝ) ^ 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (s : ℝ) ^ 2 by positivity), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ((ChannelRow.defect_le hχ.le hp hν0 hg0 hg k).trans ?_)
    calc (chi q)⁻¹ * (2 / (n / (2 * d * (s : ℝ) ^ 2)) * ∑ i, p i) ≤
        (chi q)⁻¹ * (2 / (n / (2 * d * (s : ℝ) ^ 2)) * ((s : ℝ) ^ 2 * hs q)) := by gcongr
      _ = _ := by field_simp; norm_num
  refine ⟨hdef, fun hk => ?_⟩
  have hDk : ∀ i, Dk k ≤ 1 - ν i := fun i => by
    refine le_trans ?_ (hg i)
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hk
    linarith
  have hc : (s : ℝ)⁻¹ ≤ ‖((2 * s / wt s s : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_eq_one_div, div_le_div_iff₀ hs0 hW]
    nlinarith
  have hflux : (chi q)⁻¹ * hs q / (8 * (n * (n + 1))) * s ≤
      ChannelRow.flux q ν (fun i => p i * (1 - ν i)) ((2 * s / wt s s : ℝ) : ℂ) k := by
    refine le_trans ?_ (ChannelRow.le_flux hχ.le hp hν0 (fun i => by linarith [hg i]) hDk)
    calc (chi q)⁻¹ * hs q / (8 * (n * (n + 1))) * s =
        (chi q)⁻¹ * (s : ℝ)⁻¹ * (1 / 2 * ((s : ℝ) ^ 2 / (4 * (n * (n + 1))) * hs q)) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  exact hflux

/-- **The growth of the rows.** For every large `s` the row with `u = s` gives the following inequalities. -/
theorem growing_rows {q : Matrix (Fin d) (Fin d) ℂ} (hq : OnEven odd q) (hH : qᴴ = q) (h0 : trace q = 0) (hne : q ≠ 0) :
    ∃ a C g : ℝ, 0 < a ∧ 0 < C ∧ 0 < g ∧ ∀ (s : ℕ) (k : ℝ), 2 * d ≤ s → (s : ℝ) ^ 2 * Dk k ≤ g →
      (∀ v > 0, a * s ≤ C * (s : ℝ) ^ 2 * Real.sqrt (((bond odd).Ik q k (Set.Icc (-v) v)).toReal)
        + ∫ ω in {ω : ℝ | v ≤ |ω|}, |ω|⁻¹ ∂((bond odd).Ik q k)) ∧
      a * s * Dk k ^ 2 ≤ m1 ((bond odd).Sk q k) := by
  obtain ⟨a, C, g, ha, hC, hg, h⟩ := growing_channels hq hH h0 hne
  refine ⟨a, C, g, ha, hC, hg, fun s k hsd hk => ?_⟩
  have := hq.register hne s
  obtain ⟨κ, _, ν, A, c, X, hb⟩ := h s hsd
  have hdef := (hb k).1
  have hflux := (hb k).2 hk
  refine ⟨fun v hv => ?_, ?_⟩
  · refine hflux.trans ((X.row bond_reflection (bond_conserves hq.block) hH hne h0 (iota_pos hq hH hne h0) k hv).trans ?_)
    exact add_le_add (mul_le_mul_of_nonneg_right hdef (Real.sqrt_nonneg _)) le_rfl
  · exact (mul_le_mul_of_nonneg_right hflux (sq_nonneg _)).trans
      (X.floor (bond_conserves hq.block) hH hne h0 (iota_pos hq hH hne h0) k)

end Kpz.Graded
