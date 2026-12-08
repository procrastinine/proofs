import Kpz.CurrentBound.Leak

/-!
# Step 5 of prop:block and the abstract block theorem

`block_abstract` (Step 5 of the proof of prop:block): for `x ∈ 𝒜 ∩ Ran P_2`,
`‖𝒯^N x‖ ≤ ρ^N ‖x‖ + 8/(1-ρ) √r μ^J ‖x‖`, where `μ² = λ` bounds the blocks (`hκ`, eq:block-ab),
`ρ ≥ |c| + r c(2J) + ε₂ + 8μ` (Step 3), and `ε₂` bounds the diagonal blocks on `𝒜`
(Step 2; hypothesis `hH2`).  The proof is the Duhamel comparison of `𝒯` with the compressed
channel `L = P 𝒯 P`: `𝒯 z - L z = (1-P) 𝒯 z` for `z ∈ Ran P`, Step 4 bounds
`(1-P) 𝒯 P_i` by `4√r μ^{2(J+1-i)}`, and the weighted bound of Step 3 gives
`‖P_i L^m x‖ ≤ μ^{i-2} ρ^m ‖x‖` (also for `i ∈ {0,1}`, which removes the need for `P_0 𝒜 = 0`).
-/

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset

namespace Kpz.CurrentBound

open Kpz.Lax

lemma hn_iter_le {m : Type*} [Fintype m] [DecidableEq m] (f : Matrix m m ℂ → Matrix m m ℂ)
    (𝒜 : Set (Matrix m m ℂ)) (hf𝒜 : ∀ z ∈ 𝒜, f z ∈ 𝒜) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : ∀ z ∈ 𝒜, hn (f z) ≤ ρ * hn z) :
    ∀ (N : ℕ) {z : Matrix m m ℂ}, z ∈ 𝒜 → f^[N] z ∈ 𝒜 ∧ hn (f^[N] z) ≤ ρ ^ N * hn z
  | 0, z, hz => ⟨hz, by simp⟩
  | N + 1, z, hz => by
    obtain ⟨h1, h2⟩ := hn_iter_le f 𝒜 hf𝒜 hρ hf N hz
    rw [Function.iterate_succ_apply']
    refine ⟨hf𝒜 _ h1, (hf _ h1).trans ?_⟩
    rw [pow_succ, mul_comm (ρ ^ N) ρ, mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hρ

lemma hn_real_smul {m : Type*} [Fintype m] [DecidableEq m] (a : ℝ) (ha : 0 ≤ a)
    (M : Matrix m m ℂ) : hn (((a : ℝ) : ℂ) • M) = a * hn M := by
  rw [hn_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]

lemma leak_geom {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ≤ 1 / 2) (J : ℕ) :
    ∑ i ∈ range (J + 1), μ ^ (2 * (J + 1 - i)) * (μ ^ i / μ ^ 2) ≤ 2 * μ ^ J := by
  have e : ∀ i ∈ range (J + 1),
      μ ^ (2 * (J + 1 - i)) * (μ ^ i / μ ^ 2) = μ ^ J * μ ^ (J - i) := by
    intro i hi
    have hi' : i ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero _ hμ0.ne'
    rw [mul_div_assoc', div_eq_iff hμ2, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  have hr : ∑ i ∈ range (J + 1), μ ^ (J - i) = ∑ i ∈ range (J + 1), μ ^ i := by
    rw [← Finset.sum_range_reflect (fun i => μ ^ i) (J + 1)]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
  rw [hr, mul_comm]
  have hg := geom_le hμ0.le (by linarith) (J + 1)
  have h2 : 1 / (1 - μ) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  exact mul_le_mul_of_nonneg_right (hg.trans h2) (pow_nonneg hμ0.le _)

namespace Frame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d r : ℕ} {n : Type*} [Fintype n]
  [DecidableEq n]
variable (F : Frame ι d r n) [NeZero d]

lemma PSset_PSset_of_subset {𝒮 𝒯 : Finset (Finset (Fin r))} (h : 𝒮 ⊆ 𝒯)
    (Y : Matrix ι ι ℂ) : F.PSset 𝒯 (F.PSset 𝒮 Y) = F.PSset 𝒮 Y := by
  show ∑ S ∈ 𝒯, F.PS S (F.PSset 𝒮 Y) = ∑ S ∈ 𝒮, F.PS S Y
  simp_rw [F.PS_PSset]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp only [mem_filter]
  exact ⟨fun h' => h'.2, fun h' => ⟨h h', h'⟩⟩

lemma Pi_Pi_self (i : ℕ) (Y : Matrix ι ι ℂ) : F.Pi i (F.Pi i Y) = F.Pi i Y :=
  F.PSset_PSset_of_subset (subset_refl _) Y

lemma PSset_sum {κ : Type*} (𝒮 : Finset (Finset (Fin r))) (t : Finset κ)
    (f : κ → Matrix ι ι ℂ) : F.PSset 𝒮 (∑ i ∈ t, f i) = ∑ i ∈ t, F.PSset 𝒮 (f i) := by
  unfold PSset
  simp_rw [map_sum]
  exact Finset.sum_comm

lemma PSset_small_eq (J : ℕ) (Y : Matrix ι ι ℂ) :
    F.PSset (small r J) Y = ∑ i ∈ range (J + 1), F.Pi i Y := by
  unfold Pi PSset small
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [mem_range, Nat.lt_succ_iff]

lemma Pi_Lam (J i : ℕ) (hiJ : i ≤ J) (μ : ℝ) (Y : Matrix ι ι ℂ) :
    F.Pi i (F.Lam J μ Y) = ((1 / μ ^ i : ℝ) : ℂ) • F.Pi i Y := by
  unfold Pi PSset
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hc : S.card = i := (mem_filter.mp hS).2
  rw [F.PS_Lam, if_pos (mem_small.mpr (by omega)), hc]

lemma Lam_of_Pi (J i : ℕ) (hiJ : i ≤ J) (μ : ℝ) {x : Matrix ι ι ℂ} (hx : F.Pi i x = x) :
    F.Lam J μ x = ((1 / μ ^ i : ℝ) : ℂ) • x := by
  have h1 : ∀ S, F.PS S x = if S.card = i then F.PS S x else 0 := by
    intro S
    conv_lhs => rw [← hx]
    unfold Pi
    rw [F.PS_PSset]
    simp only [mem_filter, mem_univ, true_and]
  calc F.Lam J μ x
      = ∑ S ∈ small r J, ((1 / μ ^ S.card : ℝ) : ℂ) • (if S.card = i then F.PS S x else 0) := by
        unfold Lam; exact Finset.sum_congr rfl fun S _ => by rw [← h1]
    _ = ∑ S, if S.card = i then ((1 / μ ^ i : ℝ) : ℂ) • F.PS S x else 0 := by
        rw [← Finset.sum_subset (subset_univ (small r J))]
        · refine Finset.sum_congr rfl fun S _ => ?_
          split_ifs with h
          · rw [h]
          · rw [smul_zero]
        · intro S _ hS
          rw [mem_small] at hS
          rw [if_neg (by omega)]
    _ = ((1 / μ ^ i : ℝ) : ℂ) • F.Pi i x := by
        unfold Pi PSset
        rw [Finset.smul_sum, Finset.sum_filter]
    _ = _ := by rw [hx]

lemma Lam_iter (J : ℕ) {μ : ℝ} (hμ : μ ≠ 0) (Y : Matrix ι ι ℂ) :
    ∀ N : ℕ, F.Lam J μ ((F.Lw J 1)^[N] Y) = (F.Lw J μ)^[N] (F.Lam J μ Y)
  | 0 => rfl
  | N + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← Lam_iter J hμ Y N,
      F.Lw_Lam J hμ]

lemma ranP_iter (J : ℕ) {x : Matrix ι ι ℂ} (hx : F.PSset (small r J) x = x) :
    ∀ N : ℕ, F.PSset (small r J) ((F.Lw J 1)^[N] x) = (F.Lw J 1)^[N] x
  | 0 => hx
  | N + 1 => by
    rw [Function.iterate_succ_apply', F.L1_eq, F.PSset_PSset_of_subset (subset_refl _)]

/-- **The block estimate, abstract form** (prop:block; Steps 3–5).
`μ = √λ`: the blocks between supports obey `κ √((J+1) r) ≤ μ²` (eq:block-ab), and the
conclusion `‖𝒯^N x‖ ≤ ρ^N ‖x‖ + 8/(1-ρ) √r λ^{J/2} ‖x‖` holds for `x ∈ 𝒜 ∩ Ran P_2`. -/
theorem block_abstract [Nonempty n] (J : ℕ) (hJ : 2 ≤ J) {μ c ε₂ ρ : ℝ} (hμ0 : 0 < μ)
    (hμ : μ ≤ 1 / 2) (hε₂ : 0 ≤ ε₂)
    (hκ : F.kap (4 * (J + 1)) * Real.sqrt (((J + 1 : ℕ) : ℝ) * r) ≤ μ ^ 2)
    (𝒜 : Submodule ℂ (Matrix ι ι ℂ)) (h𝒜V : ∀ z ∈ 𝒜, F.V.Comm z)
    (h𝒜chan : ∀ z ∈ 𝒜, F.chan univ z ∈ 𝒜) (h𝒜P : ∀ S, ∀ z ∈ 𝒜, F.PS S z ∈ 𝒜)
    (hH2 : ∀ S : Finset (Fin r), S.card ≤ J → ∀ z ∈ 𝒜, F.PS S z = z →
      hn (F.PS S (F.chan S z) - (c : ℂ) • z) ≤ ε₂ * hn z)
    (hρ : |c| + ((r : ℝ) * F.cdeg (2 * J) + ε₂ + 8 * μ) ≤ ρ)
    (hρ1 : ρ < 1) {x : Matrix ι ι ℂ} (hx𝒜 : x ∈ 𝒜) (hx : F.Pi 2 x = x) (N : ℕ) :
    hn ((F.chan univ)^[N] x) ≤ ρ ^ N * hn x + 8 / (1 - ρ) * Real.sqrt r * μ ^ J * hn x := by
  have hρ0 : 0 ≤ ρ := by
    refine le_trans ?_ hρ
    have : 0 ≤ (r : ℝ) * F.cdeg (2 * J) :=
      mul_nonneg (Nat.cast_nonneg _) (F.cdeg_nonneg _)
    have := abs_nonneg c
    linarith
  have hL1 : ∀ z ∈ 𝒜, hn (F.Lw J 1 z) ≤ ρ * hn z := fun z hz =>
    F.Lw_le J hμ0 hμ (by linarith) le_rfl hε₂ hκ 𝒜 h𝒜V h𝒜P hH2 hρ hz
  have hLμ : ∀ z ∈ 𝒜, hn (F.Lw J μ z) ≤ ρ * hn z := fun z hz =>
    F.Lw_le J hμ0 hμ le_rfl (by linarith) hε₂ hκ 𝒜 h𝒜V h𝒜P hH2 hρ hz
  have it1 := hn_iter_le (F.Lw J 1) (𝒜 : Set (Matrix ι ι ℂ))
    (fun z hz => F.Lw_mem J 1 𝒜 h𝒜chan h𝒜P hz) hρ0 hL1
  have itμ := hn_iter_le (F.Lw J μ) (𝒜 : Set (Matrix ι ι ℂ))
    (fun z hz => F.Lw_mem J μ 𝒜 h𝒜chan h𝒜P hz) hρ0 hLμ
  have hsub : univ.filter (fun S : Finset (Fin r) => S.card = 2) ⊆ small r J := by
    intro S hS; rw [mem_small, (mem_filter.mp hS).2]; exact hJ
  have hxP : F.PSset (small r J) x = x := by
    conv_lhs => rw [← hx]
    unfold Pi
    rw [F.PSset_PSset_of_subset hsub]
    exact hx
  -- Step 3: `‖P_i L^m x‖ ≤ μ^{i-2} ρ^m ‖x‖`
  have hPi : ∀ (m i : ℕ), i ≤ J →
      hn (F.Pi i ((F.Lw J 1)^[m] x)) ≤ μ ^ i / μ ^ 2 * (ρ ^ m * hn x) := by
    intro m i hi
    have hμi : 0 < μ ^ i := pow_pos hμ0 i
    have e2 : hn (F.Pi i (F.Lam J μ ((F.Lw J 1)^[m] x)))
        = 1 / μ ^ i * hn (F.Pi i ((F.Lw J 1)^[m] x)) := by
      rw [F.Pi_Lam J i hi μ, hn_real_smul _ (div_nonneg zero_le_one hμi.le)]
    have e3 : hn (F.Pi i (F.Lam J μ ((F.Lw J 1)^[m] x)))
        ≤ hn (F.Lam J μ ((F.Lw J 1)^[m] x)) := F.hn_PSset_le _ _
    have hLx : F.Lam J μ x ∈ 𝒜 := F.Lam_mem J μ 𝒜 h𝒜P hx𝒜
    have e6 := (itμ m hLx).2
    rw [← F.Lam_iter J hμ0.ne' x m, F.Lam_of_Pi J 2 hJ μ hx,
      hn_real_smul _ (div_nonneg zero_le_one (pow_nonneg hμ0.le 2))] at e6
    rw [e2] at e3
    have h := e3.trans e6
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hμi] at h
    calc hn (F.Pi i ((F.Lw J 1)^[m] x)) ≤ ρ ^ m * (1 / μ ^ 2 * hn x) * μ ^ i := h
      _ = μ ^ i / μ ^ 2 * (ρ ^ m * hn x) := by ring
  -- Step 4 applied along the orbit of `L`
  have hleakz : ∀ m, hn ((F.chan univ) ((F.Lw J 1)^[m] x) - F.Lw J 1 ((F.Lw J 1)^[m] x))
      ≤ 8 * Real.sqrt r * μ ^ J * (ρ ^ m * hn x) := by
    intro m
    have hz𝒜 : (F.Lw J 1)^[m] x ∈ 𝒜 := (it1 m hx𝒜).1
    have hzP := F.ranP_iter J hxP m
    set z := (F.Lw J 1)^[m] x with hz
    have hLz : F.Lw J 1 z = F.PSset (small r J) (F.chan univ z) := by
      rw [F.L1_eq, hzP]
    have hdec : F.chan univ z - F.Lw J 1 z = ∑ i ∈ range (J + 1),
        (F.chan univ (F.Pi i (F.Pi i z))
          - F.PSset (small r J) (F.chan univ (F.Pi i (F.Pi i z)))) := by
      simp only [F.Pi_Pi_self]
      rw [Finset.sum_sub_distrib, ← F.PSset_sum, ← map_sum (F.chan univ), ← F.PSset_small_eq,
        hzP, hLz]
    rw [hdec]
    refine (hn_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ range (J + 1), hn (F.chan univ (F.Pi i (F.Pi i z))
          - F.PSset (small r J) (F.chan univ (F.Pi i (F.Pi i z))))
        ≤ Real.sqrt r * (4 * μ ^ (2 * (J + 1 - i))) * (μ ^ i / μ ^ 2 * (ρ ^ m * hn x)) := by
      intro i hi
      have hi' : i ≤ J := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hw : F.V.Comm (F.Pi i z) := h𝒜V _ (by
        unfold Pi PSset; exact Submodule.sum_mem _ fun S _ => h𝒜P S z hz𝒜)
      refine (F.leak J i hi' hμ0 hμ hκ hw).trans ?_
      exact mul_le_mul_of_nonneg_left (hPi m i hi')
        (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg hμ0.le _)))
    refine (Finset.sum_le_sum hterm).trans ?_
    have hnn : 0 ≤ 4 * Real.sqrt r * (ρ ^ m * hn x) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (mul_nonneg (pow_nonneg hρ0 _) (hn_nonneg _))
    calc ∑ i ∈ range (J + 1),
          Real.sqrt r * (4 * μ ^ (2 * (J + 1 - i))) * (μ ^ i / μ ^ 2 * (ρ ^ m * hn x))
        = 4 * Real.sqrt r * (ρ ^ m * hn x)
            * ∑ i ∈ range (J + 1), μ ^ (2 * (J + 1 - i)) * (μ ^ i / μ ^ 2) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 4 * Real.sqrt r * (ρ ^ m * hn x) * (2 * μ ^ J) :=
          mul_le_mul_of_nonneg_left (leak_geom hμ0 hμ J) hnn
      _ = 8 * Real.sqrt r * μ ^ J * (ρ ^ m * hn x) := by ring
  -- Step 5: Duhamel
  have hdiff : ∀ N : ℕ, hn ((F.chan univ)^[N] x - (F.Lw J 1)^[N] x)
      ≤ 8 * Real.sqrt r * μ ^ J * (∑ m ∈ range N, ρ ^ m) * hn x := by
    intro N
    induction N with
    | zero => simp [hn]
    | succ N ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have e : (F.chan univ) ((F.chan univ)^[N] x) - F.Lw J 1 ((F.Lw J 1)^[N] x)
          = (F.chan univ) ((F.chan univ)^[N] x - (F.Lw J 1)^[N] x)
            + ((F.chan univ) ((F.Lw J 1)^[N] x) - F.Lw J 1 ((F.Lw J 1)^[N] x)) := by
        rw [map_sub]; abel
      rw [e, Finset.sum_range_succ]
      have h1 := (F.hn_chan_le univ ((F.chan univ)^[N] x - (F.Lw J 1)^[N] x)).trans ih
      have h2 := hleakz N
      calc hn ((F.chan univ) ((F.chan univ)^[N] x - (F.Lw J 1)^[N] x)
            + ((F.chan univ) ((F.Lw J 1)^[N] x) - F.Lw J 1 ((F.Lw J 1)^[N] x)))
          ≤ hn ((F.chan univ) ((F.chan univ)^[N] x - (F.Lw J 1)^[N] x))
            + hn ((F.chan univ) ((F.Lw J 1)^[N] x) - F.Lw J 1 ((F.Lw J 1)^[N] x)) :=
            hn_add_le _ _
        _ ≤ 8 * Real.sqrt r * μ ^ J * (∑ m ∈ range N, ρ ^ m) * hn x
            + 8 * Real.sqrt r * μ ^ J * (ρ ^ N * hn x) := add_le_add h1 h2
        _ = 8 * Real.sqrt r * μ ^ J * (∑ m ∈ range N, ρ ^ m + ρ ^ N) * hn x := by ring
  have hgeom : ∑ m ∈ range N, ρ ^ m ≤ 1 / (1 - ρ) := geom_le hρ0 hρ1 N
  have hB := (it1 N hx𝒜).2
  have hc0 : 0 ≤ 8 * Real.sqrt r * μ ^ J :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (pow_nonneg hμ0.le _)
  calc hn ((F.chan univ)^[N] x)
      = hn ((F.Lw J 1)^[N] x + ((F.chan univ)^[N] x - (F.Lw J 1)^[N] x)) := by
        congr 1; abel
    _ ≤ hn ((F.Lw J 1)^[N] x) + hn ((F.chan univ)^[N] x - (F.Lw J 1)^[N] x) := hn_add_le _ _
    _ ≤ ρ ^ N * hn x + 8 * Real.sqrt r * μ ^ J * (∑ m ∈ range N, ρ ^ m) * hn x :=
        add_le_add hB (hdiff N)
    _ ≤ ρ ^ N * hn x + 8 * Real.sqrt r * μ ^ J * (1 / (1 - ρ)) * hn x := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hgeom hc0) (hn_nonneg x))
    _ = ρ ^ N * hn x + 8 / (1 - ρ) * Real.sqrt r * μ ^ J * hn x := by ring

end Frame

end Kpz.CurrentBound
