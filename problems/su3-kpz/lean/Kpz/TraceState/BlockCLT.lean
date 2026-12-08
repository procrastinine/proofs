import Kpz.TraceState.OpNorm

/-! # Block central limit theorem in the trace state (lem:block-clt)

Finite-volume form. On the chain of `N` sites let `α_l, β_l` (`l ∈ [lo, lo + n)`) be Hermitian,
traceless, acting on the window `[l - R, l]` (`win R l`), with `‖α_l‖ + ‖β_l‖ ≤ κ L^{-1/2}`
(operator norm `opN`) and `n ≤ κ L`. For `A = Σ α_l`, `Y = Σ β_l` and every block length
`1 ≤ ℓ ≤ L` with `|θ| ℓ κ ≤ √L`,
`|τ(e^{-iθA} e^{iθY}) - e^{-θ²‖Y - A‖₂²/2}| ≤ blockErr R κ θ ℓ L` (`block_clt_bound`), where the
error tends to zero as `L → ∞` and then `ℓ → ∞`. Consequently, if `‖Y - A‖₂² → s²` along a
sequence of scales `L → ∞`, then `τ(e^{-iθA} e^{iθY}) → e^{-θ²s²/2}` (`block_clt`). -/

noncomputable section
open Matrix Finset

namespace Kpz.TraceState

open Kpz.Singlet (Op Config expI evo hs hs_nonneg)

variable {d N : ℕ}

/-! ### One block: second-order expansion -/

theorem n2_sq_eq_tau (hd : 0 < d) {M : Op d N} (hM : Mᴴ = M) :
    tau (M * M) = ((n2 M ^ 2 : ℝ) : ℂ) := by
  unfold n2
  rw [Real.sq_sqrt (div_nonneg (hs_nonneg M) (by positivity))]
  unfold tau hs
  rw [hM]
  have hreal : (trace (M * M)).im = 0 := by
    have h1 : star (trace (M * M)) = trace (M * M) := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM]
    have := congrArg Complex.im h1
    simp at this; linarith
  have ht : trace (M * M) = (((trace (M * M)).re : ℝ) : ℂ) := Complex.ext rfl (by simp [hreal])
  rw [ht]
  push_cast
  rfl

theorem n2_unitary (hd : 0 < d) {U : Op d N} (hU : Uᴴ * U = 1) : n2 U = 1 := by
  unfold n2 hs
  rw [hU, Matrix.trace_one]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [show (((d : ℂ) ^ N).re) = (d : ℝ) ^ N by norm_cast, div_self (by positivity), Real.sqrt_one]

theorem toEuclideanCLM_real_smul_I (r : ℝ) (A : Op d N) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d N) (r • (Complex.I • A)) =
      ((r : ℂ) * Complex.I) • Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d N) A := by
  rw [← smul_assoc, Complex.real_smul, map_smul]

theorem opN_real_smul_I (r : ℝ) (A : Op d N) : opN (r • (Complex.I • A)) = |r| * opN A := by
  unfold opN
  rw [toEuclideanCLM_real_smul_I, norm_smul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, mul_one]

/-- One block of the block theorem: for Hermitian traceless `A`, `Y` with
`ε = |θ| (‖A‖ + ‖Y‖) ≤ 1`, `|τ(e^{-iθA} e^{iθY}) - (1 - θ²‖Y - A‖₂²/2)| ≤ 8ε³`. -/
theorem norm_tau_block_sub_le (hd : 0 < d) {A Y : Op d N} (hA : Aᴴ = A) (hY : Yᴴ = Y)
    (hτA : tau A = 0) (hτY : tau Y = 0) (θ : ℝ) (hε : |θ| * (opN A + opN Y) ≤ 1) :
    ‖tau (expI A (-θ) * expI Y θ) - ((1 - θ ^ 2 / 2 * n2 (Y - A) ^ 2 : ℝ) : ℂ)‖ ≤
      8 * (|θ| * (opN A + opN Y)) ^ 3 := by
  have : Nonempty (Config d N) := ⟨fun _ => ⟨0, hd⟩⟩
  haveI : CompleteSpace (EuclideanSpace ℂ (Config d N) →L[ℂ] EuclideanSpace ℂ (Config d N)) :=
    FiniteDimensional.completeSpace ℂ _
  have : Nontrivial (EuclideanSpace ℂ (Config d N)) := by
    refine ⟨⟨0, EuclideanSpace.single (Classical.arbitrary _) 1, fun h => ?_⟩⟩
    have := congrArg (fun v : EuclideanSpace ℂ (Config d N) => v (Classical.arbitrary _)) h
    simp at this
  set Φ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Config d N)
  set X : Op d N := (-θ) • (Complex.I • A) with hX
  set Z : Op d N := θ • (Complex.I • Y) with hZ
  set Q : Op d N := 1 + X + Z + (1 / 2 : ℂ) • X ^ 2 + (1 / 2 : ℂ) • Z ^ 2 + X * Z with hQ
  have hnX : ‖Φ X‖ = |θ| * opN A := by
    have := opN_real_smul_I (-θ) A; rw [abs_neg] at this; exact this
  have hnZ : ‖Φ Z‖ = |θ| * opN Y := opN_real_smul_I θ Y
  have hexp : Φ (expI A (-θ) * expI Y θ) = NormedSpace.exp (Φ X) * NormedSpace.exp (Φ Z) := by
    rw [map_mul]
    unfold expI
    rw [toEuclideanCLM_exp, toEuclideanCLM_exp]
  have hΦQ : Φ Q = 1 + Φ X + Φ Z + (1 / 2 : ℂ) • (Φ X) ^ 2 + (1 / 2 : ℂ) • (Φ Z) ^ 2 +
      Φ X * Φ Z := by
    simp only [hQ, map_add, map_one, map_smul, map_pow, map_mul]
  have key := norm_exp_mul_exp_sub_le (Φ X) (Φ Z) (by rw [hnX, hnZ, ← mul_add]; exact hε)
  rw [← hexp, ← hΦQ, ← map_sub, hnX, hnZ, ← mul_add] at key
  have h1 : ‖tau (expI A (-θ) * expI Y θ) - tau Q‖ ≤ 8 * (|θ| * (opN A + opN Y)) ^ 3 := by
    rw [← tau_sub]; exact (norm_tau_le_opN _).trans key
  have hτQ : tau Q = ((1 - θ ^ 2 / 2 * n2 (Y - A) ^ 2 : ℝ) : ℂ) := by
    have hsq := n2_sq_eq_tau hd (M := Y - A) (by rw [Matrix.conjTranspose_sub, hA, hY])
    have hAY : tau (A * Y) = tau (Y * A) := tau_mul_comm A Y
    have e1 : tau ((Y - A) * (Y - A)) = tau (Y * Y) - tau (Y * A) - tau (A * Y) + tau (A * A) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, tau_sub, tau_sub, tau_sub]; ring
    have hQ' : tau Q = 1 + (-(θ : ℂ) * Complex.I) * tau A + ((θ : ℂ) * Complex.I) * tau Y +
        (1 / 2 : ℂ) * ((-(θ : ℂ) * Complex.I) ^ 2 * tau (A * A)) +
        (1 / 2 : ℂ) * (((θ : ℂ) * Complex.I) ^ 2 * tau (Y * Y)) +
        (-(θ : ℂ) * Complex.I) * ((θ : ℂ) * Complex.I) * tau (A * Y) := by
      have eX : X = (-(θ : ℂ) * Complex.I) • A := by
        rw [hX, ← smul_assoc, Complex.real_smul, Complex.ofReal_neg]
      have eZ : Z = ((θ : ℂ) * Complex.I) • Y := by
        rw [hZ, ← smul_assoc, Complex.real_smul]
      rw [hQ, eX, eZ]
      simp only [tau_add, tau_smul, sq, smul_mul_smul_comm, tau_one hd]
    rw [hQ', hτA, hτY]
    have : tau (A * A) + tau (Y * Y) - 2 * tau (A * Y) = ((n2 (Y - A) ^ 2 : ℝ) : ℂ) := by
      rw [← hsq, e1, hAY]; ring
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    rw [← sub_eq_zero]
    have : tau (A * A) = ((n2 (Y - A) ^ 2 : ℝ) : ℂ) - tau (Y * Y) + 2 * tau (A * Y) := by
      rw [← this]; ring
    rw [this]
    ring_nf
    rw [hI]
    push_cast
    ring
  rw [← hτQ]; exact h1

/-! ### Finite-range sums in `‖·‖₂` -/

/-- The window `[l - R, l]` of sites. -/
def win (R l : ℕ) : Finset (Fin N) := univ.filter fun k => l ≤ k.val + R ∧ k.val ≤ l

theorem disjoint_win {R l l' : ℕ} (h : l + R < l') :
    Disjoint (win R l : Finset (Fin N)) (win R l') := by
  rw [Finset.disjoint_left]; intro k hk hk'; simp [win] at hk hk'; omega

theorem tau_conjTranspose (A : Op d N) : tau Aᴴ = star (tau A) := by
  unfold tau; rw [Matrix.trace_conjTranspose, star_div₀, star_pow, star_natCast]

theorem hs_sum_eq {ι : Type*} (G : Finset ι) (γ : ι → Op d N) :
    hs (∑ l ∈ G, γ l) = ∑ l ∈ G, ∑ l' ∈ G, (trace ((γ l)ᴴ * γ l')).re := by
  unfold hs
  rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]

theorem trace_mul_eq_zero_of_disjoint (hd : 0 < d) {S T : Finset (Fin N)} {A B : Op d N}
    (hA : IsLoc S A) (hB : IsLoc T B) (hST : Disjoint S T) (hτ : tau B = 0) :
    trace (Aᴴ * B) = 0 := by
  have h := tau_mul_of_disjoint hA.conjTranspose hB hST
  rw [hτ, mul_zero] at h
  unfold tau at h
  have : (d : ℂ) ^ N ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd.ne')
  exact (div_eq_zero_iff.1 h).resolve_right this

open scoped Matrix.Norms.Frobenius in
theorem re_trace_le_hs (A B : Op d N) : (trace (Aᴴ * B)).re ≤ (hs A + hs B) / 2 := by
  have h := Kpz.Singlet.abs_re_trace_le A B
  rw [← Kpz.Singlet.frobenius_sq, ← Kpz.Singlet.frobenius_sq]
  nlinarith [le_abs_self (trace (Aᴴ * B)).re, sq_nonneg (‖A‖ - ‖B‖)]

/-- eq:finite-range-l2: `‖Σ_{l ∈ G} γ_l‖₂² ≤ (2R+1) Σ_{l ∈ G} ‖γ_l‖₂²` for traceless `γ_l`
acting on `[l - R, l]` (stated for the unnormalized `hs`). -/
theorem hs_sum_le (hd : 0 < d) (R : ℕ) (G : Finset ℕ) (γ : ℕ → Op d N)
    (hloc : ∀ l ∈ G, IsLoc (win R l) (γ l)) (hτ : ∀ l ∈ G, tau (γ l) = 0) :
    hs (∑ l ∈ G, γ l) ≤ (2 * R + 1) * ∑ l ∈ G, hs (γ l) := by
  rw [hs_sum_eq]
  set a : ℕ → ℝ := fun l => hs (γ l)
  have hterm : ∀ l ∈ G, ∀ l' ∈ G, (trace ((γ l)ᴴ * γ l')).re ≤
      if l ≤ l' + R ∧ l' ≤ l + R then (a l + a l') / 2 else 0 := by
    intro l hl l' hl'
    split_ifs with h
    · exact re_trace_le_hs _ _
    · push_neg at h
      rcases Nat.lt_or_ge (l' + R) l with h1 | h1
      · rw [trace_mul_eq_zero_of_disjoint hd (hloc l hl) (hloc l' hl')
          (disjoint_win h1).symm (hτ l' hl'), Complex.zero_re]
      · rw [trace_mul_eq_zero_of_disjoint hd (hloc l hl) (hloc l' hl')
          (disjoint_win (by have := h h1; omega)) (hτ l' hl'), Complex.zero_re]
  refine (Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun l' hl' => hterm l hl l' hl').trans ?_
  have hsym : ∑ l ∈ G, ∑ l' ∈ G, (if l ≤ l' + R ∧ l' ≤ l + R then (a l + a l') / 2 else 0) =
      ∑ l ∈ G, a l * ((G.filter fun l' => l ≤ l' + R ∧ l' ≤ l + R).card : ℝ) := by
    have e : ∀ l ∈ G, ∑ l' ∈ G, (if l ≤ l' + R ∧ l' ≤ l + R then (a l + a l') / 2 else 0) =
        ∑ l' ∈ G, (if l ≤ l' + R ∧ l' ≤ l + R then a l / 2 else 0) +
        ∑ l' ∈ G, (if l ≤ l' + R ∧ l' ≤ l + R then a l' / 2 else 0) := by
      intro l _
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l' _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
    have e2 : ∑ l ∈ G, ∑ l' ∈ G, (if l ≤ l' + R ∧ l' ≤ l + R then a l' / 2 else 0) =
        ∑ l ∈ G, ∑ l' ∈ G, (if l ≤ l' + R ∧ l' ≤ l + R then a l / 2 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
      by_cases h : l' ≤ l + R ∧ l ≤ l' + R
      · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
      · rw [if_neg h, if_neg fun h' => h ⟨h'.2, h'.1⟩]
    rw [e2, ← two_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsym, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  have hcard : ((G.filter fun l' => l ≤ l' + R ∧ l' ≤ l + R).card : ℝ) ≤ 2 * R + 1 := by
    have hsub : (G.filter fun l' => l ≤ l' + R ∧ l' ≤ l + R) ⊆ Finset.Icc (l - R) (l + R) := by
      intro x hx; simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega
    have := Finset.card_le_card hsub
    rw [Nat.card_Icc] at this
    have h2 : l + R + 1 - (l - R) ≤ 2 * R + 1 := by omega
    exact_mod_cast this.trans h2
  have ha : 0 ≤ a l := hs_nonneg _
  nlinarith

/-- Exact orthogonality of traceless operators acting on pairwise disjoint sets. -/
theorem hs_sum_eq_of_disjoint (hd : 0 < d) (K : ℕ) (D : ℕ → Op d N) (S : ℕ → Finset (Fin N))
    (hloc : ∀ i < K, IsLoc (S i) (D i)) (hτ : ∀ i < K, tau (D i) = 0)
    (hS : ∀ i < K, ∀ j < K, i ≠ j → Disjoint (S i) (S j)) :
    hs (∑ i ∈ range K, D i) = ∑ i ∈ range K, hs (D i) := by
  rw [hs_sum_eq]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i]
  · rfl
  · intro j hj hji
    rw [Finset.mem_range] at hi hj
    rw [trace_mul_eq_zero_of_disjoint hd (hloc i hi) (hloc j hj) (hS i hi j hj (Ne.symm hji))
      (hτ j hj), Complex.zero_re]
  · intro h; exact absurd hi h

/-! ### Products over blocks -/

theorem expI_add_matrix {A B : Op d N} (h : Commute A B) (t : ℝ) :
    expI (A + B) t = expI A t * expI B t := by
  unfold expI
  rw [smul_add, smul_add]
  exact Matrix.exp_add_of_commute _ _ (((h.smul_left Complex.I).smul_right Complex.I).smul_left
    t |>.smul_right t)

theorem tau_expI_blocks (hd : 0 < d) (θ : ℝ) (P Q : ℕ → Op d N) (S : ℕ → Finset (Fin N))
    (K : ℕ) (hP : ∀ i < K, IsLoc (S i) (P i)) (hQ : ∀ i < K, IsLoc (S i) (Q i))
    (hS : ∀ i < K, ∀ j < K, i ≠ j → Disjoint (S i) (S j)) :
    tau (expI (∑ i ∈ range K, P i) (-θ) * expI (∑ i ∈ range K, Q i) θ) =
        ∏ i ∈ range K, tau (expI (P i) (-θ) * expI (Q i) θ) ∧
      IsLoc ((range K).biUnion S) (∑ i ∈ range K, P i) ∧
      IsLoc ((range K).biUnion S) (∑ i ∈ range K, Q i) := by
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Finset.prod_empty, Finset.biUnion_empty]
    refine ⟨?_, isLoc_zero _, isLoc_zero _⟩
    simp [expI, tau_one hd]
  | succ K ih =>
    obtain ⟨ih1, ihP, ihQ⟩ := ih (fun i hi => hP i (by omega)) (fun i hi => hQ i (by omega))
      (fun i hi j hj hij => hS i (by omega) j (by omega) hij)
    set U := (range K).biUnion S
    have hdisj : Disjoint U (S K) := by
      rw [Finset.disjoint_biUnion_left]
      intro i hi
      exact hS i (by simp at hi; omega) K (by omega) (by simp at hi; omega)
    have hPK := hP K (by omega)
    have hQK := hQ K (by omega)
    have hU : (range (K + 1)).biUnion S = U ∪ S K := by
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.prod_range_succ, hU]
    refine ⟨?_, (ihP.mono Finset.subset_union_left).add (hPK.mono Finset.subset_union_right),
      (ihQ.mono Finset.subset_union_left).add (hQK.mono Finset.subset_union_right)⟩
    rw [expI_add_matrix (ihP.commute hPK hdisj), expI_add_matrix (ihQ.commute hQK hdisj)]
    have hc : Commute (expI (P K) (-θ)) (expI (∑ i ∈ range K, Q i) θ) :=
      ((hPK.expI _).commute (ihQ.expI _) hdisj.symm)
    have e : expI (∑ i ∈ range K, P i) (-θ) * expI (P K) (-θ) *
        (expI (∑ i ∈ range K, Q i) θ * expI (Q K) θ) =
        (expI (∑ i ∈ range K, P i) (-θ) * expI (∑ i ∈ range K, Q i) θ) *
        (expI (P K) (-θ) * expI (Q K) θ) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (expI (P K) (-θ)), hc.eq]
      simp only [Matrix.mul_assoc]
    rw [e, tau_mul_of_disjoint ((ihP.expI _).mul (ihQ.expI _)) ((hPK.expI _).mul (hQK.expI _))
      hdisj, ih1]

theorem norm_prod_sub_prod_le (K : ℕ) (a b : ℕ → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ range K, a i - ∏ i ∈ range K, b i‖ ≤ ∑ i ∈ range K, ‖a i - b i‖ := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
    have e : (∏ i ∈ range K, a i) * a K - (∏ i ∈ range K, b i) * b K =
        (∏ i ∈ range K, a i - ∏ i ∈ range K, b i) * a K + (∏ i ∈ range K, b i) * (a K - b K) := by
      ring
    rw [e]
    have hpb : ‖∏ i ∈ range K, b i‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i _ => hb i
    calc _ ≤ ‖(∏ i ∈ range K, a i - ∏ i ∈ range K, b i) * a K‖ +
          ‖(∏ i ∈ range K, b i) * (a K - b K)‖ := norm_add_le _ _
      _ ≤ ‖∏ i ∈ range K, a i - ∏ i ∈ range K, b i‖ * 1 + 1 * ‖a K - b K‖ := by
          rw [norm_mul, norm_mul]
          gcongr
          · exact ha K
      _ ≤ _ := by linarith

/-- `0 ≤ e^{-x} - (1 - x) ≤ x²` for `x ≥ 0`. -/
theorem abs_exp_neg_sub_le {x : ℝ} (hx : 0 ≤ x) : |Real.exp (-x) - (1 - x)| ≤ x ^ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by have := Real.add_one_le_exp (-x); linarith
  have h2 : Real.exp (-x) ≤ 1 - x + x ^ 2 := by
    have hpos : 0 < 1 + x := by linarith
    have he : 1 + x ≤ Real.exp x := by have := Real.add_one_le_exp x; linarith
    have : Real.exp (-x) ≤ 1 / (1 + x) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le hpos he
    have h3 : 1 / (1 + x) ≤ 1 - x + x ^ 2 := by
      rw [div_le_iff₀ hpos]; nlinarith [pow_nonneg hx 3]
    linarith
  rw [abs_le]; constructor <;> nlinarith

/-! ### Norm helpers -/

open scoped Matrix.Norms.Frobenius in
theorem n2_add_le (A B : Op d N) : n2 (A + B) ≤ n2 A + n2 B := by
  rw [n2_eq, n2_eq, n2_eq, ← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (Real.sqrt_nonneg _)

open scoped Matrix.Norms.Frobenius in
theorem n2_neg (A : Op d N) : n2 (-A) = n2 A := by rw [n2_eq, n2_eq, norm_neg]

theorem n2_sub_le (A B : Op d N) : n2 (A - B) ≤ n2 A + n2 B := by
  rw [sub_eq_add_neg]; exact (n2_add_le _ _).trans (by rw [n2_neg])

theorem n2_sq (A : Op d N) : n2 A ^ 2 = hs A / (d : ℝ) ^ N := by
  unfold n2; rw [Real.sq_sqrt (div_nonneg (hs_nonneg A) (by positivity))]

theorem n2_sum_sq_le (hd : 0 < d) (R : ℕ) (G : Finset ℕ) (γ : ℕ → Op d N)
    (hloc : ∀ l ∈ G, IsLoc (win R l) (γ l)) (hτ : ∀ l ∈ G, tau (γ l) = 0) :
    n2 (∑ l ∈ G, γ l) ^ 2 ≤ (2 * R + 1) * ∑ l ∈ G, opN (γ l) ^ 2 := by
  rw [n2_sq]
  have hpos : (0 : ℝ) < (d : ℝ) ^ N := by positivity
  rw [div_le_iff₀ hpos]
  refine (hs_sum_le hd R G γ hloc hτ).trans ?_
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => ?_) (by positivity)
  have h1 := n2_le_opN (γ l)
  have h2 : n2 (γ l) ^ 2 ≤ opN (γ l) ^ 2 := pow_le_pow_left₀ (n2_nonneg _) h1 2
  rw [n2_sq, div_le_iff₀ hpos] at h2
  exact h2

/-- lem:chf (i) for a pair: replacing `A, Y` by `A', Y'`. -/
theorem norm_tau_pair_sub_le (hd : 0 < d) {A A' Y Y' : Op d N} (hA : Aᴴ = A) (hA' : A'ᴴ = A')
    (hY : Yᴴ = Y) (hY' : Y'ᴴ = Y') (θ : ℝ) :
    ‖tau (expI A (-θ) * expI Y θ) - tau (expI A' (-θ) * expI Y' θ)‖ ≤
      |θ| * (n2 (A - A') + n2 (Y - Y')) := by
  have e : tau (expI A (-θ) * expI Y θ) - tau (expI A' (-θ) * expI Y' θ) =
      tau ((expI A (-θ) - expI A' (-θ)) * expI Y θ) + tau (expI A' (-θ) * (expI Y θ - expI Y' θ)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, tau_sub, tau_sub]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖tau ((expI A (-θ) - expI A' (-θ)) * expI Y θ)‖ ≤ |θ| * n2 (A - A') := by
    refine (norm_tau_le hd _).trans ?_
    rw [n2_eq, n2_eq, frob_mul_unitary (expI_unitary_right hY _), ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    simpa [abs_neg] using norm_expI_sub_le hA hA' (-θ)
  have h2 : ‖tau (expI A' (-θ) * (expI Y θ - expI Y' θ))‖ ≤ |θ| * n2 (Y - Y') := by
    refine (norm_tau_le hd _).trans ?_
    rw [n2_eq, n2_eq, frob_unitary_mul (expI_unitary_left hA' _), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (norm_expI_sub_le hY hY' θ) (Real.sqrt_nonneg _)
  linarith

theorem abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (by linarith)
  have h1 : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.2 (by linarith)
  rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
  have h2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by have := Real.add_one_le_exp (-(b - a)); linarith
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h5 : 0 < Real.exp (-a) := Real.exp_pos _
  rw [h2]
  nlinarith

/-! ### The block theorem -/

/-- The error term of `block_clt_bound`. -/
def blockErr (R : ℕ) (κ θ : ℝ) (ℓ L : ℕ) : ℝ :=
  |θ| * (2 * √((2 * R + 1) * R * (κ + 1) * κ ^ 2 / ℓ)) +
    8 * (κ + 1) * |θ| ^ 3 * κ ^ 3 * (ℓ : ℝ) ^ 2 / √L +
    θ ^ 2 * (2 * R + 1) * ℓ * κ ^ 2 / (2 * L) * (θ ^ 2 * ((2 * R + 1) * κ ^ 3) / 2) +
    θ ^ 2 * √((2 * R + 1) * κ ^ 3) * (2 * √((2 * R + 1) * R * (κ + 1) * κ ^ 2 / ℓ))

/-- **lem:block-clt**, quantitative finite-volume form. -/
theorem block_clt_bound (hd : 0 < d) (R : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (θ : ℝ) {ℓ L lo n : ℕ}
    (hℓ : 1 ≤ ℓ) (hℓL : ℓ ≤ L) (hθ : |θ| * ℓ * κ ≤ √L) (hn : (n : ℝ) ≤ κ * L)
    (α β : ℕ → Op d N)
    (hloc : ∀ l ∈ Ico lo (lo + n), IsLoc (win R l) (α l) ∧ IsLoc (win R l) (β l))
    (hh : ∀ l ∈ Ico lo (lo + n), (α l)ᴴ = α l ∧ (β l)ᴴ = β l)
    (htr : ∀ l ∈ Ico lo (lo + n), tau (α l) = 0 ∧ tau (β l) = 0)
    (hnorm : ∀ l ∈ Ico lo (lo + n), opN (α l) + opN (β l) ≤ κ / √L) :
    ‖tau (expI (∑ l ∈ Ico lo (lo + n), α l) (-θ) * expI (∑ l ∈ Ico lo (lo + n), β l) θ) -
        (Real.exp (-(θ ^ 2 * n2 (∑ l ∈ Ico lo (lo + n), β l - ∑ l ∈ Ico lo (lo + n), α l) ^ 2 /
          2)) : ℂ)‖ ≤ blockErr R κ θ ℓ L := by
  -- the partition into blocks and gaps
  set I := Ico lo (lo + n) with hI
  set p := ℓ + R with hp
  have hp0 : 0 < p := by omega
  set core := I.filter fun l => (l - lo) % p < ℓ with hcore
  set gap := I.filter fun l => ¬ (l - lo) % p < ℓ with hgap
  set K := n / p + 1 with hK
  set blk : ℕ → Finset ℕ := fun i => core.filter fun l => (l - lo) / p = i with hblk
  have hmaps : ∀ l ∈ core, (l - lo) / p ∈ range K := by
    intro l hl
    simp only [hcore, hI, Finset.mem_filter, Finset.mem_Ico] at hl
    rw [Finset.mem_range]
    have := Nat.div_le_div_right (c := p) (show l - lo ≤ n by omega)
    omega
  have hsplit : ∀ f : ℕ → Op d N, ∑ l ∈ I, f l =
      ∑ i ∈ range K, ∑ l ∈ blk i, f l + ∑ l ∈ gap, f l := by
    intro f
    rw [Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_filter_add_sum_filter_not]
  have hblkI : ∀ i, blk i ⊆ I := fun i l hl => by
    simp only [hblk, hcore, Finset.mem_filter] at hl; exact hl.1.1
  have hgapI : gap ⊆ I := Finset.filter_subset _ _
  have hcard_blk : ∀ i, (blk i).card ≤ ℓ := by
    intro i
    have hsub : blk i ⊆ Ico (lo + p * i) (lo + p * i + ℓ) := by
      intro l hl
      simp only [hblk, hcore, hI, Finset.mem_filter, Finset.mem_Ico] at hl ⊢
      have := Nat.div_add_mod (l - lo) p
      rw [hl.2] at this
      omega
    have := Finset.card_le_card hsub
    rwa [Nat.card_Ico, show lo + p * i + ℓ - (lo + p * i) = ℓ by omega] at this
  have hsep : ∀ i j, i < j → ∀ l ∈ blk i, ∀ l' ∈ blk j, l + R < l' := by
    intro i j hij l hl l' hl'
    simp only [hblk, hcore, hI, Finset.mem_filter, Finset.mem_Ico] at hl hl'
    have e1 := Nat.div_add_mod (l - lo) p
    have e2 := Nat.div_add_mod (l' - lo) p
    rw [hl.2] at e1
    rw [hl'.2] at e2
    have : p * i + p ≤ p * j := by
      have := Nat.mul_le_mul_left p (show i + 1 ≤ j by omega); linarith
    omega
  have hcard_gap : gap.card ≤ K * R := by
    have hsub : gap ⊆ ((range K) ×ˢ (range R)).image fun q => lo + p * q.1 + ℓ + q.2 := by
      intro l hl
      simp only [hgap, hI, Finset.mem_filter, Finset.mem_Ico, not_lt] at hl
      rw [Finset.mem_image]
      refine ⟨((l - lo) / p, (l - lo) % p - ℓ), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        have h1 := Nat.div_le_div_right (c := p) (show l - lo ≤ n by omega)
        have h2 := Nat.mod_lt (l - lo) hp0
        constructor <;> omega
      · have := Nat.div_add_mod (l - lo) p
        simp only
        omega
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rwa [Finset.card_product, Finset.card_range, Finset.card_range] at this
  -- the blocks
  set S : ℕ → Finset (Fin N) := fun i => (blk i).biUnion (win R) with hS
  set Ab : ℕ → Op d N := fun i => ∑ l ∈ blk i, α l with hAb
  set Yb : ℕ → Op d N := fun i => ∑ l ∈ blk i, β l with hYb
  have hSdisj : ∀ i < K, ∀ j < K, i ≠ j → Disjoint (S i) (S j) := by
    intro i _ j _ hij
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · rw [Finset.disjoint_biUnion_left]; intro l hl
      rw [Finset.disjoint_biUnion_right]; intro l' hl'
      exact disjoint_win (hsep i j h l hl l' hl')
    · rw [Finset.disjoint_biUnion_left]; intro l hl
      rw [Finset.disjoint_biUnion_right]; intro l' hl'
      exact (disjoint_win (hsep j i h l' hl' l hl)).symm
  have hlocA : ∀ i, IsLoc (S i) (Ab i) := fun i => IsLoc.sum _ fun l hl =>
    (hloc l (hblkI i hl)).1.mono (Finset.subset_biUnion_of_mem _ hl)
  have hlocY : ∀ i, IsLoc (S i) (Yb i) := fun i => IsLoc.sum _ fun l hl =>
    (hloc l (hblkI i hl)).2.mono (Finset.subset_biUnion_of_mem _ hl)
  have hhA : ∀ i, (Ab i)ᴴ = Ab i := fun i => by
    simp only [hAb, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun l hl => (hh l (hblkI i hl)).1
  have hhY : ∀ i, (Yb i)ᴴ = Yb i := fun i => by
    simp only [hYb, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun l hl => (hh l (hblkI i hl)).2
  have htA : ∀ i, tau (Ab i) = 0 := fun i => by
    simp only [hAb, tau_sum]; exact Finset.sum_eq_zero fun l hl => (htr l (hblkI i hl)).1
  have htY : ∀ i, tau (Yb i) = 0 := fun i => by
    simp only [hYb, tau_sum]; exact Finset.sum_eq_zero fun l hl => (htr l (hblkI i hl)).2
  -- numerical facts
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hsL : 0 < √(L : ℝ) := Real.sqrt_pos.2 hL0
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hKle : (K : ℝ) ≤ (κ + 1) * L / ℓ := by
    have h1 : n / p ≤ n / ℓ := Nat.div_le_div_left (by omega) (by omega)
    have h2 : ((n / ℓ : ℕ) : ℝ) ≤ (n : ℝ) / ℓ := Nat.cast_div_le
    have h3 : (n : ℝ) / ℓ ≤ κ * L / ℓ := div_le_div_of_nonneg_right hn hℓ0.le
    have h4 : (1 : ℝ) ≤ L / ℓ := by
      rw [le_div_iff₀ hℓ0, one_mul]; exact_mod_cast hℓL
    have : (K : ℝ) ≤ κ * L / ℓ + 1 := by
      rw [hK]; push_cast
      have : ((n / p : ℕ) : ℝ) ≤ ((n / ℓ : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    calc (K : ℝ) ≤ κ * L / ℓ + 1 := this
      _ ≤ κ * L / ℓ + L / ℓ := by linarith
      _ = (κ + 1) * L / ℓ := by ring
  have hop2 : ∀ l ∈ I, opN (α l) ^ 2 ≤ κ ^ 2 / L ∧ opN (β l) ^ 2 ≤ κ ^ 2 / L ∧
      opN (β l - α l) ^ 2 ≤ κ ^ 2 / L := by
    intro l hl
    have h := hnorm l hl
    have ha := opN_nonneg (α l)
    have hb := opN_nonneg (β l)
    have hc : opN (β l - α l) ≤ κ / √L := (opN_sub_le _ _).trans (by linarith)
    have hk : (κ / √L) ^ 2 = κ ^ 2 / L := by rw [div_pow, Real.sq_sqrt hL0.le]
    refine ⟨?_, ?_, ?_⟩ <;> rw [← hk] <;> refine pow_le_pow_left₀ (opN_nonneg _) ?_ 2 <;> linarith
  have hsumh : ∀ (G : Finset ℕ) (f : ℕ → Op d N), (∀ l ∈ G, (f l)ᴴ = f l) →
      (∑ l ∈ G, f l)ᴴ = ∑ l ∈ G, f l := fun G f hf => by
    rw [Matrix.conjTranspose_sum]; exact Finset.sum_congr rfl hf
  set A := ∑ l ∈ I, α l with hAdef
  set Y := ∑ l ∈ I, β l with hYdef
  set A' := ∑ i ∈ range K, Ab i with hA'def
  set Y' := ∑ i ∈ range K, Yb i with hY'def
  have hA : Aᴴ = A := hsumh I α fun l hl => (hh l hl).1
  have hY : Yᴴ = Y := hsumh I β fun l hl => (hh l hl).2
  have hA' : A'ᴴ = A' := hsumh _ Ab fun i _ => hhA i
  have hY' : Y'ᴴ = Y' := hsumh _ Yb fun i _ => hhY i
  have hAA : A - A' = ∑ l ∈ gap, α l := by rw [hAdef, hsplit α]; abel
  have hYY : Y - Y' = ∑ l ∈ gap, β l := by rw [hYdef, hsplit β]; abel
  -- the gaps are small
  set δb := 2 * √((2 * R + 1) * R * (κ + 1) * κ ^ 2 / ℓ) with hδb
  have hgapbound : (2 * R + 1) * ((K * R : ℕ) : ℝ) * (κ ^ 2 / L) ≤
      (2 * R + 1) * R * (κ + 1) * κ ^ 2 / ℓ := by
    push_cast
    have h1 : (K : ℝ) * R * (κ ^ 2 / L) ≤ (κ + 1) * L / ℓ * R * (κ ^ 2 / L) := by
      gcongr
    have h2 : (κ + 1) * L / ℓ * R * (κ ^ 2 / L) = R * (κ + 1) * κ ^ 2 / ℓ := by
      field_simp
    have h3 : (0 : ℝ) ≤ 2 * R + 1 := by positivity
    calc (2 * (R : ℝ) + 1) * (K * R) * (κ ^ 2 / L) = (2 * R + 1) * ((K : ℝ) * R * (κ ^ 2 / L)) := by
          ring
      _ ≤ (2 * R + 1) * (R * (κ + 1) * κ ^ 2 / ℓ) := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 h3
      _ = _ := by ring
  have hgapn2 : ∀ f : ℕ → Op d N, (∀ l ∈ gap, IsLoc (win R l) (f l)) → (∀ l ∈ gap, tau (f l) = 0) →
      (∀ l ∈ gap, opN (f l) ^ 2 ≤ κ ^ 2 / L) → n2 (∑ l ∈ gap, f l) ≤ δb / 2 := by
    intro f hl ht hn
    have h1 := n2_sum_sq_le hd R gap f hl ht
    have h2 : ∑ l ∈ gap, opN (f l) ^ 2 ≤ gap.card * (κ ^ 2 / L) := by
      have := Finset.sum_le_sum hn; simpa using this
    have h3 : (gap.card : ℝ) ≤ ((K * R : ℕ) : ℝ) := by exact_mod_cast hcard_gap
    have h4 : n2 (∑ l ∈ gap, f l) ^ 2 ≤ (2 * R + 1) * R * (κ + 1) * κ ^ 2 / ℓ := by
      refine h1.trans (le_trans ?_ hgapbound)
      have : (0 : ℝ) ≤ 2 * R + 1 := by positivity
      have : (0 : ℝ) ≤ κ ^ 2 / L := by positivity
      calc (2 * (R : ℝ) + 1) * ∑ l ∈ gap, opN (f l) ^ 2 ≤ (2 * R + 1) * (gap.card * (κ ^ 2 / L)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (2 * R + 1) * (((K * R : ℕ) : ℝ) * (κ ^ 2 / L)) := by gcongr
        _ = _ := by ring
    rw [hδb, mul_div_cancel_left₀ _ (two_ne_zero)]
    calc n2 (∑ l ∈ gap, f l) = √(n2 (∑ l ∈ gap, f l) ^ 2) := (Real.sqrt_sq (n2_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt h4
  have hδ : n2 (A - A') + n2 (Y - Y') ≤ δb := by
    rw [hAA, hYY]
    have h1 := hgapn2 α (fun l hl => (hloc l (hgapI hl)).1) (fun l hl => (htr l (hgapI hl)).1)
      (fun l hl => (hop2 l (hgapI hl)).1)
    have h2 := hgapn2 β (fun l hl => (hloc l (hgapI hl)).2) (fun l hl => (htr l (hgapI hl)).2)
      (fun l hl => (hop2 l (hgapI hl)).2.1)
    linarith
  -- Term 1
  have T1 := norm_tau_pair_sub_le hd hA hA' hY hY' θ
  -- the product over blocks
  obtain ⟨hprod, -, -⟩ := tau_expI_blocks hd θ Ab Yb S K (fun i _ => hlocA i) (fun i _ => hlocY i)
    hSdisj
  set s2 : ℕ → ℝ := fun i => n2 (Yb i - Ab i) ^ 2 with hs2def
  have hs2nn : ∀ i, 0 ≤ s2 i := fun i => by positivity
  have hs2 : ∀ i, s2 i ≤ (2 * R + 1) * ℓ * κ ^ 2 / L := by
    intro i
    have e : Yb i - Ab i = ∑ l ∈ blk i, (β l - α l) := by
      rw [hYb, hAb, Finset.sum_sub_distrib]
    have h1 := n2_sum_sq_le hd R (blk i) (fun l => β l - α l)
      (fun l hl => (hloc l (hblkI i hl)).2.sub (hloc l (hblkI i hl)).1)
      (fun l hl => by rw [tau_sub, (htr l (hblkI i hl)).1, (htr l (hblkI i hl)).2, sub_zero])
    have h2 : ∑ l ∈ blk i, opN (β l - α l) ^ 2 ≤ (blk i).card * (κ ^ 2 / L) := by
      have := Finset.sum_le_sum fun l hl => (hop2 l (hblkI i hl)).2.2; simpa using this
    have h3 : ((blk i).card : ℝ) ≤ ℓ := by exact_mod_cast hcard_blk i
    show n2 (Yb i - Ab i) ^ 2 ≤ _
    rw [e]
    refine h1.trans ?_
    have : (0 : ℝ) ≤ κ ^ 2 / L := by positivity
    calc (2 * (R : ℝ) + 1) * ∑ l ∈ blk i, opN (β l - α l) ^ 2 ≤
          (2 * R + 1) * ((blk i).card * (κ ^ 2 / L)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ (2 * R + 1) * (ℓ * (κ ^ 2 / L)) := by gcongr
      _ = _ := by ring
  set ε := |θ| * ℓ * κ / √L with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hεdef, div_le_one hsL]; exact hθ
  have hεi : ∀ i, |θ| * (opN (Ab i) + opN (Yb i)) ≤ ε := by
    intro i
    have h1 : opN (Ab i) + opN (Yb i) ≤ ∑ l ∈ blk i, (opN (α l) + opN (β l)) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (opN_sum_le _ _) (opN_sum_le _ _)
    have h2 : ∑ l ∈ blk i, (opN (α l) + opN (β l)) ≤ (blk i).card * (κ / √L) := by
      have := Finset.sum_le_sum fun l hl => hnorm l (hblkI i hl); simpa using this
    have h3 : ((blk i).card : ℝ) ≤ ℓ := by exact_mod_cast hcard_blk i
    have h4 : (0 : ℝ) ≤ κ / √L := by positivity
    calc |θ| * (opN (Ab i) + opN (Yb i)) ≤ |θ| * ((blk i).card * (κ / √L)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
      _ ≤ |θ| * (ℓ * (κ / √L)) := by gcongr
      _ = ε := by rw [hεdef]; ring
  set a : ℕ → ℂ := fun i => tau (expI (Ab i) (-θ) * expI (Yb i) θ) with hadef
  set b : ℕ → ℂ := fun i => ((Real.exp (-(θ ^ 2 * s2 i / 2)) : ℝ) : ℂ) with hbdef
  set c := θ ^ 2 * (2 * R + 1) * ℓ * κ ^ 2 / (2 * L) with hcdef
  have hab : ∀ i, ‖a i - b i‖ ≤ 8 * ε ^ 3 + c * (θ ^ 2 * s2 i / 2) := by
    intro i
    have h1 := norm_tau_block_sub_le hd (hhA i) (hhY i) (htA i) (htY i) θ ((hεi i).trans hε1)
    have h1' : ‖a i - ((1 - θ ^ 2 / 2 * s2 i : ℝ) : ℂ)‖ ≤ 8 * ε ^ 3 :=
      h1.trans (by
        have h0 : 0 ≤ |θ| * (opN (Ab i) + opN (Yb i)) :=
          mul_nonneg (abs_nonneg _) (add_nonneg (opN_nonneg _) (opN_nonneg _))
        have := pow_le_pow_left₀ h0 (hεi i) 3
        linarith)
    set x := θ ^ 2 * s2 i / 2 with hx
    have hx0 : 0 ≤ x := by have := hs2nn i; positivity
    have hxc : x ≤ c := by
      rw [hx, hcdef]
      have := hs2 i
      have : θ ^ 2 * s2 i ≤ θ ^ 2 * ((2 * R + 1) * ℓ * κ ^ 2 / L) :=
        mul_le_mul_of_nonneg_left this (sq_nonneg _)
      calc θ ^ 2 * s2 i / 2 ≤ θ ^ 2 * ((2 * R + 1) * ℓ * κ ^ 2 / L) / 2 := by linarith
        _ = _ := by field_simp
    have h2 : ‖((1 - θ ^ 2 / 2 * s2 i : ℝ) : ℂ) - b i‖ ≤ c * x := by
      rw [hbdef]
      simp only
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      have e : (1 - θ ^ 2 / 2 * s2 i) = 1 - x := by rw [hx]; ring
      rw [e, show -(θ ^ 2 * s2 i / 2) = -x by rw [hx]]
      refine (abs_exp_neg_sub_le hx0).trans ?_
      rw [sq]; exact mul_le_mul_of_nonneg_right hxc hx0
    calc ‖a i - b i‖ ≤ ‖a i - ((1 - θ ^ 2 / 2 * s2 i : ℝ) : ℂ)‖ +
          ‖((1 - θ ^ 2 / 2 * s2 i : ℝ) : ℂ) - b i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add h1' h2
  have ha1 : ∀ i, ‖a i‖ ≤ 1 := by
    intro i
    refine (norm_tau_le hd _).trans (le_of_eq (n2_unitary hd ?_))
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (expI (Ab i) (-θ))ᴴ,
      expI_unitary_left (hhA i), Matrix.one_mul, expI_unitary_left (hhY i)]
  have hb1 : ∀ i, ‖b i‖ ≤ 1 := by
    intro i
    rw [hbdef]; simp only
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by have := hs2nn i; nlinarith [sq_nonneg θ])
  -- the sum of the block variances
  have hsum_s2 : ∑ i ∈ range K, s2 i = n2 (Y' - A') ^ 2 := by
    have e : Y' - A' = ∑ i ∈ range K, (Yb i - Ab i) := by rw [hY'def, hA'def, Finset.sum_sub_distrib]
    rw [e, n2_sq, hs_sum_eq_of_disjoint hd K (fun i => Yb i - Ab i) S
      (fun i _ => (hlocY i).sub (hlocA i)) (fun i _ => by rw [tau_sub, htY, htA, sub_zero]) hSdisj,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by rw [hs2def]; simp only; rw [n2_sq]
  have hprodb : ∏ i ∈ range K, b i = ((Real.exp (-(θ ^ 2 * n2 (Y' - A') ^ 2 / 2)) : ℝ) : ℂ) := by
    rw [hbdef]; simp only
    rw [← Complex.ofReal_prod, ← Real.exp_sum, ← hsum_s2, Finset.mul_sum, Finset.sum_div,
      ← Finset.sum_neg_distrib]
  -- the bound M2 on the variances
  set M2 := (2 * R + 1) * κ ^ 3 with hM2
  have hcoreY : Y' - A' = ∑ l ∈ core, (β l - α l) := by
    rw [hY'def, hA'def, ← Finset.sum_sub_distrib]
    simp only [hYb, hAb, hblk, ← Finset.sum_sub_distrib]
    exact Finset.sum_fiberwise_of_maps_to hmaps (fun l => β l - α l)
  have hvarbound : ∀ G ⊆ I, n2 (∑ l ∈ G, (β l - α l)) ^ 2 ≤ M2 := by
    intro G hG
    have h1 := n2_sum_sq_le hd R G (fun l => β l - α l)
      (fun l hl => (hloc l (hG hl)).2.sub (hloc l (hG hl)).1)
      (fun l hl => by rw [tau_sub, (htr l (hG hl)).1, (htr l (hG hl)).2, sub_zero])
    have h2 : ∑ l ∈ G, opN (β l - α l) ^ 2 ≤ G.card * (κ ^ 2 / L) := by
      have := Finset.sum_le_sum fun l hl => (hop2 l (hG hl)).2.2; simpa using this
    have h3 : (G.card : ℝ) ≤ n := by
      have := Finset.card_le_card hG; rw [hI, Nat.card_Ico] at this; exact_mod_cast (by omega)
    have h4 : (G.card : ℝ) * (κ ^ 2 / L) ≤ κ ^ 3 := by
      have : (G.card : ℝ) * (κ ^ 2 / L) ≤ (κ * L) * (κ ^ 2 / L) := by
        gcongr; linarith
      calc _ ≤ (κ * L) * (κ ^ 2 / L) := this
        _ = κ ^ 3 := by field_simp
    refine h1.trans ?_
    rw [hM2]
    have : (0 : ℝ) ≤ 2 * R + 1 := by positivity
    exact mul_le_mul_of_nonneg_left (h2.trans h4) this
  have hu2 : n2 (Y' - A') ^ 2 ≤ M2 := by rw [hcoreY]; exact hvarbound core (Finset.filter_subset _ _)
  have hv2 : n2 (Y - A) ^ 2 ≤ M2 := by
    rw [hYdef, hAdef, ← Finset.sum_sub_distrib]; exact hvarbound I le_rfl
  have hu : n2 (Y' - A') ≤ √M2 := by
    rw [← Real.sqrt_sq (n2_nonneg (Y' - A'))]; exact Real.sqrt_le_sqrt hu2
  have hv : n2 (Y - A) ≤ √M2 := by
    rw [← Real.sqrt_sq (n2_nonneg (Y - A))]; exact Real.sqrt_le_sqrt hv2
  have huv : |n2 (Y' - A') - n2 (Y - A)| ≤ δb := by
    have e1 : Y' - A' = (Y - A) + ((A - A') - (Y - Y')) := by abel
    have e2 : Y - A = (Y' - A') - ((A - A') - (Y - Y')) := by abel
    have h1 : n2 (Y' - A') ≤ n2 (Y - A) + n2 ((A - A') - (Y - Y')) := by
      rw [e1]; exact n2_add_le _ _
    have h2 : n2 (Y - A) ≤ n2 (Y' - A') + n2 ((A - A') - (Y - Y')) := by
      conv_lhs => rw [e2]
      exact n2_sub_le _ _
    have h3 := n2_sub_le (A - A') (Y - Y')
    rw [abs_le]; constructor <;> linarith
  -- Term 3
  have T3 : ‖((Real.exp (-(θ ^ 2 * n2 (Y' - A') ^ 2 / 2)) : ℝ) : ℂ) -
      ((Real.exp (-(θ ^ 2 * n2 (Y - A) ^ 2 / 2)) : ℝ) : ℂ)‖ ≤ θ ^ 2 * √M2 * δb := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_exp_neg_sub_exp_neg_le (by positivity) (by positivity)).trans ?_
    have e : θ ^ 2 * n2 (Y' - A') ^ 2 / 2 - θ ^ 2 * n2 (Y - A) ^ 2 / 2 =
        θ ^ 2 / 2 * ((n2 (Y' - A') + n2 (Y - A)) * (n2 (Y' - A') - n2 (Y - A))) := by ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ θ ^ 2 / 2),
      abs_of_nonneg (by have := n2_nonneg (Y' - A'); have := n2_nonneg (Y - A); positivity)]
    have hsum : n2 (Y' - A') + n2 (Y - A) ≤ 2 * √M2 := by linarith
    have hδ0 : 0 ≤ δb := by positivity
    calc θ ^ 2 / 2 * ((n2 (Y' - A') + n2 (Y - A)) * |n2 (Y' - A') - n2 (Y - A)|) ≤
          θ ^ 2 / 2 * ((2 * √M2) * δb) := by
          gcongr
      _ = _ := by ring
  -- Term 2
  have T2 : ‖∏ i ∈ range K, a i - ∏ i ∈ range K, b i‖ ≤
      8 * (κ + 1) * |θ| ^ 3 * κ ^ 3 * (ℓ : ℝ) ^ 2 / √L + c * (θ ^ 2 * M2 / 2) := by
    refine (norm_prod_sub_prod_le K a b ha1 hb1).trans ?_
    refine (Finset.sum_le_sum fun i _ => hab i).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.sum_div, ← Finset.mul_sum, hsum_s2]
    have hc0 : 0 ≤ c := by rw [hcdef]; positivity
    have h1 : (K : ℝ) * (8 * ε ^ 3) ≤ 8 * (κ + 1) * |θ| ^ 3 * κ ^ 3 * (ℓ : ℝ) ^ 2 / √L := by
      have hL3 : √(L : ℝ) ^ 3 = L * √L := by
        rw [pow_succ, sq, Real.mul_self_sqrt hL0.le]
      have : (K : ℝ) * (8 * ε ^ 3) ≤ (κ + 1) * L / ℓ * (8 * ε ^ 3) := by gcongr
      refine this.trans (le_of_eq ?_)
      rw [hεdef, div_pow, hL3]
      field_simp
    have h2 : c * (θ ^ 2 * n2 (Y' - A') ^ 2 / 2) ≤ c * (θ ^ 2 * M2 / 2) := by gcongr
    linarith
  -- assembly
  have hfin : ‖tau (expI A (-θ) * expI Y θ) -
      ((Real.exp (-(θ ^ 2 * n2 (Y - A) ^ 2 / 2)) : ℝ) : ℂ)‖ ≤
      |θ| * δb + (8 * (κ + 1) * |θ| ^ 3 * κ ^ 3 * (ℓ : ℝ) ^ 2 / √L + c * (θ ^ 2 * M2 / 2)) +
        θ ^ 2 * √M2 * δb := by
    have e : tau (expI A (-θ) * expI Y θ) - ((Real.exp (-(θ ^ 2 * n2 (Y - A) ^ 2 / 2)) : ℝ) : ℂ) =
        (tau (expI A (-θ) * expI Y θ) - tau (expI A' (-θ) * expI Y' θ)) +
        (∏ i ∈ range K, a i - ∏ i ∈ range K, b i) +
        (((Real.exp (-(θ ^ 2 * n2 (Y' - A') ^ 2 / 2)) : ℝ) : ℂ) -
          ((Real.exp (-(θ ^ 2 * n2 (Y - A) ^ 2 / 2)) : ℝ) : ℂ)) := by
      rw [hprod, hprodb]; ring
    rw [e]
    refine (norm_add₃_le).trans ?_
    have h1 : |θ| * (n2 (A - A') + n2 (Y - Y')) ≤ |θ| * δb :=
      mul_le_mul_of_nonneg_left hδ (abs_nonneg _)
    linarith
  refine hfin.trans (le_of_eq ?_)
  simp only [blockErr, hδb, hcdef, hM2]
  ring

open Filter Topology in
/-- The error of the block theorem can be made small: first the block length, then the scale. -/
theorem exists_blockErr_lt (R : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (θ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∃ L0 : ℕ, ∀ L ≥ L0, ℓ ≤ L ∧ |θ| * ℓ * κ ≤ √(L : ℝ) ∧
      blockErr R κ θ ℓ L < ε := by
  set C := (2 * (R : ℝ) + 1) * R * (κ + 1) * κ ^ 2
  set M2 := (2 * (R : ℝ) + 1) * κ ^ 3
  have hδ : Tendsto (fun ℓ : ℕ => (|θ| + θ ^ 2 * √M2) * (2 * √(C / ℓ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun ℓ : ℕ => C / (ℓ : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat C
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at h2
    have h3 := (h2.const_mul 2).const_mul (|θ| + θ ^ 2 * √M2)
    simpa using h3
  obtain ⟨ℓ0, hℓ0⟩ := eventually_atTop.1 ((hδ.eventually (gt_mem_nhds (half_pos hε))))
  set ℓ := max ℓ0 1
  refine ⟨ℓ, le_max_right _ _, ?_⟩
  have hℓ := hℓ0 ℓ (le_max_left _ _)
  have hsqrt : Tendsto (fun L : ℕ => √(L : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have he2 : Tendsto (fun L : ℕ => 8 * (κ + 1) * |θ| ^ 3 * κ ^ 3 * (ℓ : ℝ) ^ 2 / √(L : ℝ) +
      θ ^ 2 * (2 * R + 1) * ℓ * κ ^ 2 / (2 * L) * (θ ^ 2 * M2 / 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ => 8 * (κ + 1) * |θ| ^ 3 * κ ^ 3 * (ℓ : ℝ) ^ 2 / √(L : ℝ))
        atTop (𝓝 0) := tendsto_const_nhds.div_atTop hsqrt
    have h2 : Tendsto (fun L : ℕ => θ ^ 2 * (2 * R + 1) * ℓ * κ ^ 2 / (2 * (L : ℝ)))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    simpa using h1.add (h2.mul_const (θ ^ 2 * M2 / 2))
  obtain ⟨L1, hL1⟩ := eventually_atTop.1 (he2.eventually (gt_mem_nhds (half_pos hε)))
  obtain ⟨L2, hL2⟩ := eventually_atTop.1 (hsqrt.eventually (eventually_ge_atTop (|θ| * ℓ * κ)))
  refine ⟨max (max L1 L2) ℓ, fun L hL => ⟨by omega, hL2 L (by omega), ?_⟩⟩
  have h1 := hL1 L (by omega)
  have e : blockErr R κ θ ℓ L = (|θ| + θ ^ 2 * √M2) * (2 * √(C / ℓ)) +
      (8 * (κ + 1) * |θ| ^ 3 * κ ^ 3 * (ℓ : ℝ) ^ 2 / √(L : ℝ) +
        θ ^ 2 * (2 * R + 1) * ℓ * κ ^ 2 / (2 * L) * (θ ^ 2 * M2 / 2)) := by
    simp only [blockErr, C, M2]; ring
  rw [e]
  linarith

open Filter Topology in
/-- **lem:block-clt** (finite volume): for families as in `block_clt_bound` along a sequence of
scales `L_j → ∞` (on chains of any lengths `N_j`), if `‖Y - A‖₂² → s²` then
`τ(e^{-iθA} e^{iθY}) → e^{-θ²s²/2}`. -/
theorem block_clt (hd : 0 < d) (R : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (θ s : ℝ) (Lsc : ℕ → ℕ)
    (hL : Tendsto Lsc atTop atTop) (Nc lo n : ℕ → ℕ) (α β : (j : ℕ) → ℕ → Op d (Nc j))
    (hn : ∀ j, (n j : ℝ) ≤ κ * Lsc j)
    (hloc : ∀ j, ∀ l ∈ Ico (lo j) (lo j + n j), IsLoc (win R l) (α j l) ∧ IsLoc (win R l) (β j l))
    (hh : ∀ j, ∀ l ∈ Ico (lo j) (lo j + n j), (α j l)ᴴ = α j l ∧ (β j l)ᴴ = β j l)
    (htr : ∀ j, ∀ l ∈ Ico (lo j) (lo j + n j), tau (α j l) = 0 ∧ tau (β j l) = 0)
    (hnorm : ∀ j, ∀ l ∈ Ico (lo j) (lo j + n j), opN (α j l) + opN (β j l) ≤ κ / √(Lsc j : ℝ))
    (hs : Tendsto (fun j => n2 (∑ l ∈ Ico (lo j) (lo j + n j), β j l -
      ∑ l ∈ Ico (lo j) (lo j + n j), α j l) ^ 2) atTop (𝓝 (s ^ 2))) :
    Tendsto (fun j => tau (expI (∑ l ∈ Ico (lo j) (lo j + n j), α j l) (-θ) *
      expI (∑ l ∈ Ico (lo j) (lo j + n j), β j l) θ)) atTop
      (𝓝 ((Real.exp (-(θ ^ 2 * s ^ 2 / 2)) : ℝ) : ℂ)) := by
  have h1 : Tendsto (fun j => tau (expI (∑ l ∈ Ico (lo j) (lo j + n j), α j l) (-θ) *
      expI (∑ l ∈ Ico (lo j) (lo j + n j), β j l) θ) -
      ((Real.exp (-(θ ^ 2 * n2 (∑ l ∈ Ico (lo j) (lo j + n j), β j l -
        ∑ l ∈ Ico (lo j) (lo j + n j), α j l) ^ 2 / 2)) : ℝ) : ℂ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨ℓ, hℓ1, L0, hL0⟩ := exists_blockErr_lt R hκ θ hε
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (tendsto_atTop.1 hL L0)
    refine ⟨J, fun j hj => ?_⟩
    rw [dist_zero_right]
    obtain ⟨h1, h2, h3⟩ := hL0 (Lsc j) (hJ j hj)
    exact (block_clt_bound hd R hκ θ hℓ1 h1 h2 (hn j) (α j) (β j) (hloc j) (hh j) (htr j)
      (hnorm j)).trans_lt h3
  have h2 : Tendsto (fun j => ((Real.exp (-(θ ^ 2 * n2 (∑ l ∈ Ico (lo j) (lo j + n j), β j l -
      ∑ l ∈ Ico (lo j) (lo j + n j), α j l) ^ 2 / 2)) : ℝ) : ℂ)) atTop
      (𝓝 ((Real.exp (-(θ ^ 2 * s ^ 2 / 2)) : ℝ) : ℂ)) := by
    have hc : Continuous fun x : ℝ => ((Real.exp (-(θ ^ 2 * x / 2)) : ℝ) : ℂ) := by fun_prop
    exact (hc.tendsto _).comp hs
  simpa using h1.add h2

end Kpz.TraceState
