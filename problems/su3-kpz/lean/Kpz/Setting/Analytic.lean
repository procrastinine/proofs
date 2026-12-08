import Mathlib

/-!
# One-parameter unitary groups from analytic vectors

A self-contained replacement for the use of Nelson's analytic vector theorem in lem:K(iii)
and its proof. Let `E` be a complex Hilbert space, `D ⊆ E` a dense subspace, and
`K : D → D` a linear map that is symmetric and such that every `x ∈ D` is an analytic vector
with a uniform radius: `Σ_n |t|^n ‖K^n x‖ / n! < ∞` for `|t| < t₀` (`AnalyticGen D K t₀`).
Then there is a strongly continuous one-parameter unitary group `U t` on `E` with
`U t x = Σ_n (it)^n K^n x / n!` for `x ∈ D` and `|t| < t₀/2` (`AnalyticGen.U`, `U_add`,
`norm_U`, `U_hasSum`, `continuous_U`, `hasDerivAt_U`, `adjoint_U`).

* `local_induction`, `exists_group_of_local`: a local one-parameter group in a monoid extends
  uniquely to `ℝ`.
* `expS_inner`: the double-series identity `⟨e^{isK₂}F, T e^{itK₁}O⟩ = ⟨F, T e^{i(t-s)K₁}O⟩`
  for a bounded `T` with `⟨K₂F, TO⟩ = ⟨F, TK₁O⟩` on the domains.
* `AnalyticGen.intertwine`: such a `T` intertwines the groups, `T U₁(t) = U₂(t) T`
  (used for translations, for the transfer rows, lem:row-K, and for finite volumes).
* `AnalyticGen.tendsto_U`: if `K_n^m x = K^m x` eventually in `n` for every `x ∈ D` and `m`, with
  a common summable majorant, then `U_n(t) y → U(t) y` for every `y ∈ E` and `t ∈ ℝ`.

No self-adjoint closure is constructed: the group is built from the series on `D`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Filter Topology Finset
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Setting

/-! ### Local one-parameter groups -/

/-- A property of real numbers that holds near `0` and is additive holds everywhere. -/
lemma local_induction {ε : ℝ} (hε : 0 < ε) {P : ℝ → Prop} (h0 : ∀ a, |a| < ε → P a)
    (hadd : ∀ a b, P a → P b → P (a + b)) (t : ℝ) : P t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / ε)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hε.le) hn
  have hsmall : |t / n| < ε := by
    rw [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hε] at hn; linarith [mul_comm (n : ℝ) ε]
  have key : ∀ m : ℕ, P (((m + 1 : ℕ) : ℝ) * (t / n)) := by
    intro m
    induction m with
    | zero => simpa using h0 _ hsmall
    | succ m ih =>
      have := hadd _ _ ih (h0 _ hsmall)
      convert this using 1; push_cast; ring
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
    ⟨n - 1, by have : 0 < n := by exact_mod_cast hn0
               omega⟩
  have := key m
  convert this using 1
  field_simp

section LocalGroup

variable {M : Type*} [Monoid M] {ε : ℝ} (V : ℝ → M)

private lemma pow_div_eq (hV : ∀ a b, |a| < ε → |b| < ε → |a + b| < ε → V a * V b = V (a + b))
    {a : ℝ} (ha : |a| < ε) (k : ℕ) (hk : 1 ≤ k) : V (a / k) ^ k = V a := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hb : ∀ j : ℕ, j ≤ k → |(j : ℝ) * (a / k)| < ε := by
    intro j hj
    have : |(j : ℝ) * (a / k)| ≤ |a| := by
      rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg j), abs_of_pos hk0]
      have hjk : (j : ℝ) ≤ k := by exact_mod_cast hj
      calc (j : ℝ) * (|a| / k) = |a| * (j / k) := by ring
        _ ≤ |a| * 1 := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg a)
          rw [div_le_one hk0]; exact hjk
        _ = |a| := mul_one _
    exact lt_of_le_of_lt this ha
  have key : ∀ j : ℕ, j + 1 ≤ k → V (a / k) ^ (j + 1) = V (((j + 1 : ℕ) : ℝ) * (a / k)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      rw [pow_succ, ih (by omega), hV _ _ (hb _ (by omega)) (by simpa using hb 1 hk)]
      · congr 1; push_cast; ring
      · have := hb (j + 1 + 1) hj
        convert this using 2; push_cast; ring
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [key m le_rfl]
  congr 1
  field_simp

/-- A local one-parameter group `V` on `(-ε, ε)` in a monoid extends to a one-parameter group
on `ℝ`. -/
theorem exists_group_of_local (hε : 0 < ε)
    (hV : ∀ a b, |a| < ε → |b| < ε → |a + b| < ε → V a * V b = V (a + b)) :
    ∃ U : ℝ → M, (∀ a b, U (a + b) = U a * U b) ∧ ∀ a, |a| < ε → U a = V a := by
  have hN : ∀ t : ℝ, ∃ n : ℕ, 1 ≤ n ∧ |t / n| < ε := by
    intro t
    obtain ⟨n, hn⟩ := exists_nat_gt (|t| / ε)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (abs_nonneg t) hε.le) hn
    refine ⟨n, by exact_mod_cast hn0, ?_⟩
    rw [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hε] at hn; linarith [mul_comm (n : ℝ) ε]
  choose N hN1 hNs using hN
  have hB : ∀ (t : ℝ) (m : ℕ), 1 ≤ m → |t / m| < ε → V (t / m) ^ m = V (t / N t) ^ N t := by
    intro t m hm hms
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hN0 : (N t : ℝ) ≠ 0 := by have := hN1 t; positivity
    have h1 := pow_div_eq V hV hms (N t) (hN1 t)
    have h2 := pow_div_eq V hV (hNs t) m hm
    rw [← h1, ← h2, ← pow_mul, ← pow_mul, mul_comm (N t) m, div_right_comm]
  refine ⟨fun t => V (t / N t) ^ N t, ?_, ?_⟩
  · intro a b
    obtain ⟨m, hm⟩ := exists_nat_gt ((|a| + |b|) / ε)
    have hab : 0 ≤ |a| + |b| := add_nonneg (abs_nonneg a) (abs_nonneg b)
    have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (div_nonneg hab hε.le) hm
    have hm1 : 1 ≤ m := by exact_mod_cast hm0
    rw [div_lt_iff₀ hε] at hm
    have hs : ∀ c : ℝ, |c| ≤ |a| + |b| → |c / m| < ε := by
      intro c hc
      rw [abs_div, abs_of_pos hm0, div_lt_iff₀ hm0]; linarith [mul_comm (m : ℝ) ε]
    have ha := hs a (by linarith [abs_nonneg b])
    have hb := hs b (by linarith [abs_nonneg a])
    have hab' := hs (a + b) (abs_add_le a b)
    show V ((a + b) / N (a + b)) ^ N (a + b) = V (a / N a) ^ N a * V (b / N b) ^ N b
    rw [← hB (a + b) m hm1 hab', ← hB a m hm1 ha, ← hB b m hm1 hb]
    have e1 : V (a / m) * V (b / m) = V ((a + b) / m) := by
      rw [hV _ _ ha hb (by rw [← add_div]; exact hab'), add_div]
    have e2 : V (b / m) * V (a / m) = V ((a + b) / m) := by
      rw [hV _ _ hb ha (by rw [← add_div, add_comm]; exact hab'), ← add_div, add_comm]
    have hc : Commute (V (a / m)) (V (b / m)) := by
      show V (a / m) * V (b / m) = V (b / m) * V (a / m)
      rw [e1, e2]
    rw [← e1, hc.mul_pow]
  · intro a ha
    have := hB a 1 le_rfl (by simpa using ha)
    simp only [Nat.cast_one, div_one, pow_one] at this
    exact this.symm

end LocalGroup

/-! ### The exponential coefficients -/

/-- `(it)^n / n!`. -/
def ec (t : ℝ) (n : ℕ) : ℂ := (Complex.I * t) ^ n / (n.factorial : ℂ)

lemma norm_ec (t : ℝ) (n : ℕ) : ‖ec t n‖ = |t| ^ n / (n.factorial : ℝ) := by
  unfold ec
  rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast]

lemma ec_zero (n : ℕ) : ec 0 n = if n = 0 then 1 else 0 := by
  unfold ec
  rcases n with _ | n <;> simp

lemma sum_antidiagonal_div_factorial {R : Type*} [Field R] [CharZero R] (x y : R) (N : ℕ) :
    ∑ p ∈ antidiagonal N, x ^ p.1 / (p.1.factorial : R) * (y ^ p.2 / (p.2.factorial : R))
      = (x + y) ^ N / (N.factorial : R) := by
  rw [(Commute.all x y).add_pow' N, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hN : p.1 + p.2 = N := HasAntidiagonal.mem_antidiagonal.mp hp
  subst hN
  rw [nsmul_eq_mul, Nat.cast_add_choose]
  have h1 : (p.1.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : (p.2.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((p.1 + p.2).factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- `Σ_{n+m=N} conj((is)^n/n!) (it)^m/m! = (i(t-s))^N/N!`. -/
lemma sum_antidiagonal_ec (s t : ℝ) (N : ℕ) :
    ∑ p ∈ antidiagonal N, conj (ec s p.1) * ec t p.2 = ec (t - s) N := by
  have h : ∀ n : ℕ, conj (ec s n) = (-(Complex.I * s)) ^ n / (n.factorial : ℂ) := by
    intro n
    unfold ec
    rw [map_div₀, map_pow, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast, neg_mul]
  simp_rw [h]
  unfold ec
  rw [sum_antidiagonal_div_factorial]
  congr 2
  push_cast; ring

/-- A function on `ℕ × ℕ` dominated by `a_n b_m c_{n+m}` with `Σ_N (Σ_{n+m=N} a_n b_m) c_N < ∞`
is summable, and its sum can be taken along antidiagonals. -/
lemma summable_prod_of_antidiagonal {g : ℕ × ℕ → ℝ} (hg : ∀ p, 0 ≤ g p)
    (h : Summable fun N : ℕ => ∑ p ∈ antidiagonal N, g p) : Summable g := by
  refine (HasAntidiagonal.sigmaAntidiagonalEquivProd).summable_iff.mp ?_
  have h2 : Summable fun x : (Σ n : ℕ, antidiagonal n) => g (HasAntidiagonal.sigmaAntidiagonalEquivProd x) := by
    rw [summable_sigma_of_nonneg (fun x => hg _)]
    refine ⟨fun N => (hasSum_fintype _).summable, ?_⟩
    refine h.congr fun N => ?_
    rw [← Finset.tsum_subtype (antidiagonal N) g]
    rfl
  exact h2

lemma tsum_prod_eq_tsum_antidiagonal {f : ℕ × ℕ → ℂ} (hf : Summable f) :
    ∑' p, f p = ∑' N : ℕ, ∑ p ∈ antidiagonal N, f p := by
  have h2 : Summable fun x : (Σ n : ℕ, antidiagonal n) => f (HasAntidiagonal.sigmaAntidiagonalEquivProd x) :=
    (HasAntidiagonal.sigmaAntidiagonalEquivProd).summable_iff.mpr hf
  rw [← (HasAntidiagonal.sigmaAntidiagonalEquivProd).tsum_eq f,
    Summable.tsum_sigma' (fun N => (hasSum_fintype _).summable) h2]
  refine tsum_congr fun N => ?_
  rw [← Finset.tsum_subtype (antidiagonal N) f]
  rfl

/-! ### Analytic generators and the exponential series -/

section Gen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- `K` is a symmetric linear map on the dense subspace `D`, and every vector of `D` is an
analytic vector for `K` with radius at least `t₀`. -/
structure AnalyticGen (D : Submodule ℂ E) (K : D →ₗ[ℂ] D) (t₀ : ℝ) : Prop where
  pos : 0 < t₀
  dense : Dense (D : Set E)
  symm : ∀ x y : D, ⟪((K x : D) : E), (y : E)⟫_ℂ = ⟪(x : E), ((K y : D) : E)⟫_ℂ
  summ : ∀ (x : D) (t : ℝ), |t| < t₀ →
    Summable fun n : ℕ => |t| ^ n / (n.factorial : ℝ) * ‖(((K ^ n) x : D) : E)‖

/-- The series `Σ_n (it)^n K^n x / n!`. -/
def expS {D : Submodule ℂ E} (K : D →ₗ[ℂ] D) (t : ℝ) (x : D) : E :=
  ∑' n : ℕ, ec t n • (((K ^ n) x : D) : E)

lemma expS_zero {D : Submodule ℂ E} (K : D →ₗ[ℂ] D) (x : D) : expS K 0 x = x := by
  unfold expS
  rw [tsum_eq_single 0]
  · simp [ec_zero]
  · intro n hn; rw [ec_zero, if_neg hn, zero_smul]

lemma pow_succ_apply {D : Submodule ℂ E} (K : D →ₗ[ℂ] D) (n : ℕ) (x : D) :
    (K ^ (n + 1)) x = K ((K ^ n) x) := by
  rw [pow_succ']; rfl

lemma pow_succ_apply' {D : Submodule ℂ E} (K : D →ₗ[ℂ] D) (n : ℕ) (x : D) :
    (K ^ (n + 1)) x = (K ^ n) (K x) := by
  rw [pow_succ]; rfl

variable [CompleteSpace E] {D : Submodule ℂ E} {K : D →ₗ[ℂ] D} {t₀ : ℝ}

lemma AnalyticGen.summable_norm (h : AnalyticGen D K t₀) (x : D) {t : ℝ} (ht : |t| < t₀) :
    Summable fun n : ℕ => ‖ec t n • (((K ^ n) x : D) : E)‖ := by
  refine (h.summ x t ht).congr fun n => ?_
  rw [norm_smul, norm_ec]

lemma AnalyticGen.hasSum_expS (h : AnalyticGen D K t₀) (x : D) {t : ℝ} (ht : |t| < t₀) :
    HasSum (fun n : ℕ => ec t n • (((K ^ n) x : D) : E)) (expS K t x) :=
  (h.summable_norm x ht).of_norm.hasSum

end Gen

section Core

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
  {D₁ : Submodule ℂ E₁} {K₁ : D₁ →ₗ[ℂ] D₁} {D₂ : Submodule ℂ E₂} {K₂ : D₂ →ₗ[ℂ] D₂} {t₀ : ℝ}

lemma inner_pow_intertwine (T : E₁ →L[ℂ] E₂)
    (hT : ∀ (F : D₂) (O : D₁),
      ⟪((K₂ F : D₂) : E₂), T (O : E₁)⟫_ℂ = ⟪(F : E₂), T ((K₁ O : D₁) : E₁)⟫_ℂ) :
    ∀ (n m : ℕ) (F : D₂) (O : D₁), ⟪(((K₂ ^ n) F : D₂) : E₂), T (((K₁ ^ m) O : D₁) : E₁)⟫_ℂ
      = ⟪(F : E₂), T (((K₁ ^ (n + m)) O : D₁) : E₁)⟫_ℂ := by
  intro n
  induction n with
  | zero => intro m F O; simp
  | succ n ih =>
    intro m F O
    rw [show n + 1 + m = n + m + 1 by omega, pow_succ_apply', ih m (K₂ F) O, hT, ← pow_succ_apply]

/-- The double-series identity: `⟨e^{isK₂}F, T e^{itK₁}O⟩ = ⟨F, T e^{i(t-s)K₁}O⟩` for
`|s| + |t| < t₀`. -/
theorem expS_inner (h₁ : AnalyticGen D₁ K₁ t₀) (h₂ : AnalyticGen D₂ K₂ t₀) (T : E₁ →L[ℂ] E₂)
    (hT : ∀ (F : D₂) (O : D₁),
      ⟪((K₂ F : D₂) : E₂), T (O : E₁)⟫_ℂ = ⟪(F : E₂), T ((K₁ O : D₁) : E₁)⟫_ℂ)
    (F : D₂) (O : D₁) {s t : ℝ} (hst : |s| + |t| < t₀) :
    ⟪expS K₂ s F, T (expS K₁ t O)⟫_ℂ = ⟪(F : E₂), T (expS K₁ (t - s) O)⟫_ℂ := by
  have hs : |s| < t₀ := by linarith [abs_nonneg t]
  have ht : |t| < t₀ := by linarith [abs_nonneg s]
  have hts : |t - s| < t₀ := lt_of_le_of_lt (by
    have := abs_sub t s; linarith [abs_sub t s]) hst
  have hpow := inner_pow_intertwine T hT
  set c : ℕ → ℂ := fun N => ⟪(F : E₂), T (((K₁ ^ N) O : D₁) : E₁)⟫_ℂ with hc
  have hcb : ∀ N, ‖c N‖ ≤ ‖(F : E₂)‖ * ‖T‖ * ‖(((K₁ ^ N) O : D₁) : E₁)‖ := by
    intro N
    calc ‖c N‖ ≤ ‖(F : E₂)‖ * ‖T (((K₁ ^ N) O : D₁) : E₁)‖ := norm_inner_le_norm _ _
      _ ≤ ‖(F : E₂)‖ * (‖T‖ * ‖(((K₁ ^ N) O : D₁) : E₁)‖) :=
        mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  -- pairing a fixed vector with the series
  have hR : ∀ (w : E₂) (r : ℝ), |r| < t₀ →
      HasSum (fun m : ℕ => ec r m * ⟪w, T (((K₁ ^ m) O : D₁) : E₁)⟫_ℂ)
        ⟪w, T (expS K₁ r O)⟫_ℂ := by
    intro w r hr
    have := (innerSL ℂ w).hasSum (T.hasSum (h₁.hasSum_expS O hr))
    simpa [inner_smul_right] using this
  have hL : ∀ z : E₂, HasSum (fun n : ℕ => conj (ec s n) * ⟪(((K₂ ^ n) F : D₂) : E₂), z⟫_ℂ)
      ⟪expS K₂ s F, z⟫_ℂ := by
    intro z
    have := ((innerSL ℂ z).hasSum (h₂.hasSum_expS F hs)).star
    simpa [inner_smul_right, inner_conj_symm] using this
  -- the double family
  set f : ℕ × ℕ → ℂ := fun p => conj (ec s p.1) * (ec t p.2 * c (p.1 + p.2)) with hf
  have hanti : ∀ N : ℕ, ∑ p ∈ antidiagonal N, f p = ec (t - s) N * c N := by
    intro N
    rw [← sum_antidiagonal_ec s t N, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hf]; simp only
    rw [HasAntidiagonal.mem_antidiagonal.mp hp]; ring
  have hfs : Summable f := by
    set g : ℕ × ℕ → ℝ := fun p => |s| ^ p.1 / (p.1.factorial : ℝ) * (|t| ^ p.2 / (p.2.factorial : ℝ))
      * (‖(F : E₂)‖ * ‖T‖ * ‖(((K₁ ^ (p.1 + p.2)) O : D₁) : E₁)‖) with hg
    have hg0 : ∀ p, 0 ≤ g p := fun p => by rw [hg]; positivity
    have hgs : Summable g := by
      refine summable_prod_of_antidiagonal hg0 ?_
      have hsum := (h₁.summ O (|s| + |t|) (by
        rw [abs_of_nonneg (add_nonneg (abs_nonneg s) (abs_nonneg t))]; exact hst)).mul_left
        (‖(F : E₂)‖ * ‖T‖)
      refine hsum.congr fun N => ?_
      rw [abs_of_nonneg (add_nonneg (abs_nonneg s) (abs_nonneg t)),
        ← sum_antidiagonal_div_factorial, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hg]; simp only
      rw [HasAntidiagonal.mem_antidiagonal.mp hp]; ring
    refine Summable.of_norm_bounded hgs fun p => ?_
    rw [hf, hg]; simp only
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_ec, norm_ec, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcb _) (by positivity))
      (by positivity)
  calc ⟪expS K₂ s F, T (expS K₁ t O)⟫_ℂ
      = ∑' n : ℕ, conj (ec s n) * ⟪(((K₂ ^ n) F : D₂) : E₂), T (expS K₁ t O)⟫_ℂ :=
        ((hL _).tsum_eq).symm
    _ = ∑' n : ℕ, ∑' m : ℕ, f (n, m) := by
        refine tsum_congr fun n => ?_
        rw [← (hR _ t ht).tsum_eq, ← tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [hpow]
    _ = ∑' p, f p := (hfs.tsum_prod' fun n => hfs.prod_factor n).symm
    _ = ∑' N : ℕ, ∑ p ∈ antidiagonal N, f p := tsum_prod_eq_tsum_antidiagonal hfs
    _ = ∑' N : ℕ, ec (t - s) N * c N := tsum_congr hanti
    _ = ⟪(F : E₂), T (expS K₁ (t - s) O)⟫_ℂ := (hR _ (t - s) hts).tsum_eq

end Core

/-! ### The local group -/

section Group

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {K : D →ₗ[ℂ] D} {t₀ : ℝ}

/-- The series as a linear map on `D`. -/
def AnalyticGen.expL (h : AnalyticGen D K t₀) (t : ℝ) (ht : |t| < t₀) : D →ₗ[ℂ] E where
  toFun := expS K t
  map_add' x y := by
    have := ((h.hasSum_expS x ht).add (h.hasSum_expS y ht)).tsum_eq
    rw [← this]; unfold expS
    simp only [map_add, Submodule.coe_add, smul_add]
  map_smul' c x := by
    have := ((h.hasSum_expS x ht).const_smul c).tsum_eq
    simp only [RingHom.id_apply]
    rw [← this]; unfold expS
    simp only [map_smul, Submodule.coe_smul, smul_comm c]

lemma AnalyticGen.inner_expS (h : AnalyticGen D K t₀) (x y : D) {s t : ℝ} (hst : |s| + |t| < t₀) :
    ⟪expS K s x, expS K t y⟫_ℂ = ⟪(x : E), expS K (t - s) y⟫_ℂ := by
  have := expS_inner h h (ContinuousLinearMap.id ℂ E) (fun F O => h.symm F O) x y hst
  simpa using this

lemma AnalyticGen.norm_expS (h : AnalyticGen D K t₀) (x : D) {t : ℝ} (ht : |t| < t₀ / 2) :
    ‖expS K t x‖ = ‖(x : E)‖ := by
  have h1 := h.inner_expS x x (s := t) (t := t) (by linarith)
  rw [sub_self, expS_zero, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖expS K t x‖ ^ 2 = ‖(x : E)‖ ^ 2 := by exact_mod_cast h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

lemma AnalyticGen.denseRange (h : AnalyticGen D K t₀) : DenseRange (D.subtypeL : D →L[ℂ] E) := by
  have : Set.range (D.subtypeL : D →L[ℂ] E) = (D : Set E) := by
    ext y; simp
  rw [DenseRange, this]; exact h.dense

lemma unifInd_subtype (D : Submodule ℂ E) : IsUniformInducing (D.subtypeL : D →L[ℂ] E) :=
  isUniformEmbedding_subtype_val.isUniformInducing

/-- The local group: the isometric extension of the series for `|t| < t₀/2` (and `1` otherwise). -/
def AnalyticGen.V (h : AnalyticGen D K t₀) (t : ℝ) : E →L[ℂ] E :=
  if ht : |t| < t₀ / 2 then
    ((h.expL t (by linarith [h.pos])).mkContinuous 1 (fun x =>
      (h.norm_expS x ht).le.trans (le_of_eq (one_mul _).symm))).extend D.subtypeL
  else 1

lemma AnalyticGen.V_apply (h : AnalyticGen D K t₀) {t : ℝ} (ht : |t| < t₀ / 2) (x : D) :
    h.V t (x : E) = expS K t x := by
  unfold AnalyticGen.V
  rw [dif_pos ht]
  exact ContinuousLinearMap.extend_eq _ h.denseRange (unifInd_subtype D) x

lemma AnalyticGen.norm_V (h : AnalyticGen D K t₀) (t : ℝ) (y : E) : ‖h.V t y‖ = ‖y‖ := by
  by_cases ht : |t| < t₀ / 2
  · have := Continuous.ext_on h.dense (f := fun y => ‖h.V t y‖) (g := fun y => ‖y‖)
      (h.V t).continuous.norm continuous_norm (fun y hy => by
        show ‖h.V t y‖ = ‖y‖
        have := h.V_apply ht ⟨y, hy⟩
        simp only at this
        rw [this, h.norm_expS ⟨y, hy⟩ ht])
    exact congrFun this y
  · unfold AnalyticGen.V; rw [dif_neg ht]; rfl

lemma AnalyticGen.inner_V (h : AnalyticGen D K t₀) {s t : ℝ} (hs : |s| < t₀ / 2)
    (ht : |t| < t₀ / 2) (hts : |t - s| < t₀ / 2) (x y : E) :
    ⟪h.V s x, h.V t y⟫_ℂ = ⟪x, h.V (t - s) y⟫_ℂ := by
  have h1 : ∀ x : D, ∀ y : E, ⟪h.V s (x : E), h.V t y⟫_ℂ = ⟪(x : E), h.V (t - s) y⟫_ℂ := by
    intro x
    have := Continuous.ext_on h.dense (f := fun y => ⟪h.V s (x : E), h.V t y⟫_ℂ)
      (g := fun y => ⟪(x : E), h.V (t - s) y⟫_ℂ)
      (continuous_const.inner (h.V t).continuous) (continuous_const.inner (h.V (t - s)).continuous)
      (fun y hy => by
        show ⟪h.V s (x : E), h.V t y⟫_ℂ = ⟪(x : E), h.V (t - s) y⟫_ℂ
        have e1 := h.V_apply ht ⟨y, hy⟩
        have e2 := h.V_apply hts ⟨y, hy⟩
        simp only at e1 e2
        rw [e1, e2, h.V_apply hs x]
        exact h.inner_expS x ⟨y, hy⟩ (by linarith))
    exact fun y => congrFun this y
  have := Continuous.ext_on h.dense (f := fun x => ⟪h.V s x, h.V t y⟫_ℂ)
    (g := fun x => ⟪x, h.V (t - s) y⟫_ℂ)
    ((h.V s).continuous.inner continuous_const) (continuous_id.inner continuous_const)
    (fun x hx => h1 ⟨x, hx⟩ y)
  exact congrFun this x

lemma AnalyticGen.V_zero (h : AnalyticGen D K t₀) : h.V 0 = 1 := by
  have h0 : |(0 : ℝ)| < t₀ / 2 := by rw [abs_zero]; linarith [h.pos]
  ext y
  have := Continuous.ext_on h.dense (f := fun y => h.V 0 y) (g := fun y => y)
    (h.V 0).continuous continuous_id (fun y hy => by
      show h.V 0 y = y
      have := h.V_apply h0 ⟨y, hy⟩
      simp only at this
      rw [this, expS_zero])
  exact congrFun this y

lemma AnalyticGen.V_mul (h : AnalyticGen D K t₀) (a b : ℝ) (ha : |a| < t₀ / 2)
    (hb : |b| < t₀ / 2) (hab : |a + b| < t₀ / 2) : h.V a * h.V b = h.V (a + b) := by
  have h0 : |(0 : ℝ)| < t₀ / 2 := by rw [abs_zero]; linarith [h.pos]
  ext y
  refine ext_inner_left ℂ fun x => ?_
  have e1 := h.inner_V (s := -a) (t := 0) (by rwa [abs_neg]) h0 (by simpa using ha) x
    (h.V b y)
  rw [h.V_zero] at e1
  simp only [ContinuousLinearMap.one_apply, zero_sub, neg_neg] at e1
  have e2 := h.inner_V (s := -a) (t := b) (by rwa [abs_neg]) hb
    (by rw [sub_neg_eq_add, add_comm]; exact hab) x y
  rw [sub_neg_eq_add, add_comm b a] at e2
  rw [ContinuousLinearMap.mul_apply, ← e1, e2]

/-- **The unitary group** generated by `K`. -/
def AnalyticGen.U (h : AnalyticGen D K t₀) : ℝ → E →L[ℂ] E :=
  Classical.choose (exists_group_of_local h.V (half_pos h.pos) h.V_mul)

lemma AnalyticGen.U_add (h : AnalyticGen D K t₀) (a b : ℝ) : h.U (a + b) = h.U a * h.U b :=
  (Classical.choose_spec (exists_group_of_local h.V (half_pos h.pos) h.V_mul)).1 a b

lemma AnalyticGen.U_eq_V (h : AnalyticGen D K t₀) {a : ℝ} (ha : |a| < t₀ / 2) : h.U a = h.V a :=
  (Classical.choose_spec (exists_group_of_local h.V (half_pos h.pos) h.V_mul)).2 a ha

lemma AnalyticGen.U_add_apply (h : AnalyticGen D K t₀) (a b : ℝ) (y : E) :
    h.U (a + b) y = h.U a (h.U b y) := by rw [h.U_add]; rfl

lemma AnalyticGen.U_zero (h : AnalyticGen D K t₀) : h.U 0 = 1 := by
  rw [h.U_eq_V (by rw [abs_zero]; linarith [h.pos]), h.V_zero]

/-- `U t` is isometric. -/
theorem AnalyticGen.norm_U (h : AnalyticGen D K t₀) (t : ℝ) (y : E) : ‖h.U t y‖ = ‖y‖ := by
  revert y
  refine local_induction (half_pos h.pos) (P := fun t => ∀ y, ‖h.U t y‖ = ‖y‖) ?_ ?_ t
  · intro a ha y; rw [h.U_eq_V ha, h.norm_V]
  · intro a b ha hb y; rw [h.U_add_apply, ha, hb]

lemma AnalyticGen.U_neg_apply (h : AnalyticGen D K t₀) (t : ℝ) (y : E) : h.U (-t) (h.U t y) = y := by
  rw [← h.U_add_apply, neg_add_cancel, h.U_zero]; rfl

lemma AnalyticGen.U_apply_neg (h : AnalyticGen D K t₀) (t : ℝ) (y : E) : h.U t (h.U (-t) y) = y := by
  rw [← h.U_add_apply, add_neg_cancel, h.U_zero]; rfl

/-- `U t` as a linear isometry. -/
def AnalyticGen.Uli (h : AnalyticGen D K t₀) (t : ℝ) : E →ₗᵢ[ℂ] E :=
  ⟨(h.U t).toLinearMap, h.norm_U t⟩

theorem AnalyticGen.inner_U (h : AnalyticGen D K t₀) (t : ℝ) (x y : E) :
    ⟪h.U t x, h.U t y⟫_ℂ = ⟪x, y⟫_ℂ := (h.Uli t).inner_map_map x y

/-- `U(t)^* = U(-t)`. -/
theorem AnalyticGen.inner_U_left (h : AnalyticGen D K t₀) (t : ℝ) (x y : E) :
    ⟪h.U t x, y⟫_ℂ = ⟪x, h.U (-t) y⟫_ℂ := by
  conv_lhs => rw [← h.U_apply_neg t y]
  exact h.inner_U t x _

theorem AnalyticGen.adjoint_U (h : AnalyticGen D K t₀) (t : ℝ) :
    ContinuousLinearMap.adjoint (h.U t) = h.U (-t) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [h.inner_U_left, neg_neg]

/-- `U t` is unitary. -/
theorem AnalyticGen.U_unitary (h : AnalyticGen D K t₀) (t : ℝ) :
    h.U t ∈ unitary (E →L[ℂ] E) := by
  rw [Unitary.mem_iff, ContinuousLinearMap.star_eq_adjoint, h.adjoint_U]
  constructor
  · ext y; exact h.U_neg_apply t y
  · ext y; exact h.U_apply_neg t y

/-- On `D` and for `|t| < t₀/2`, `U t x = Σ_n (it)^n K^n x / n!`. -/
theorem AnalyticGen.U_hasSum (h : AnalyticGen D K t₀) (x : D) {t : ℝ} (ht : |t| < t₀ / 2) :
    HasSum (fun n : ℕ => ec t n • (((K ^ n) x : D) : E)) (h.U t (x : E)) := by
  rw [h.U_eq_V ht, h.V_apply ht]
  exact h.hasSum_expS x (by linarith [h.pos])

end Group

/-! ### Strong continuity and the derivative on `D` -/

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {K : D →ₗ[ℂ] D} {t₀ : ℝ}

lemma AnalyticGen.U_apply_D (h : AnalyticGen D K t₀) {t : ℝ} (ht : |t| < t₀ / 2) (x : D) :
    h.U t (x : E) = expS K t x := by rw [h.U_eq_V ht, h.V_apply ht]

/-- Taylor remainder: for `|t| ≤ t₀/4`, `‖U t x - Σ_{i<k} (it)^i K^i x/i!‖ ≤ (4|t|/t₀)^k S(x)`. -/
lemma AnalyticGen.tail_bound (h : AnalyticGen D K t₀) (x : D) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ (k : ℕ) (t : ℝ), |t| ≤ t₀ / 4 →
      ‖h.U t (x : E) - ∑ i ∈ range k, ec t i • (((K ^ i) x : D) : E)‖
        ≤ (|t| / (t₀ / 4)) ^ k * S := by
  have ht₁ : 0 < t₀ / 4 := by have := h.pos; positivity
  have hb := h.summ x (t₀ / 4) (by rw [abs_of_pos ht₁]; linarith [h.pos])
  rw [abs_of_pos ht₁] at hb
  set b : ℕ → ℝ := fun n => (t₀ / 4) ^ n / (n.factorial : ℝ) * ‖(((K ^ n) x : D) : E)‖ with hbdef
  have hb0 : ∀ n, 0 ≤ b n := fun n => by rw [hbdef]; positivity
  refine ⟨∑' n, b n, tsum_nonneg hb0, fun k t ht => ?_⟩
  have hs := (hasSum_nat_add_iff' k).mpr
    (h.U_hasSum x (lt_of_le_of_lt ht (by linarith [h.pos])))
  have hbk : HasSum (fun n => (|t| / (t₀ / 4)) ^ k * b (n + k))
      ((|t| / (t₀ / 4)) ^ k * ∑' n, b (n + k)) :=
    (((summable_nat_add_iff k).mpr hb).hasSum).mul_left _
  have hle : ∑' n, b (n + k) ≤ ∑' n, b n := by
    rw [← Summable.sum_add_tsum_nat_add k hb]
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ range k) => hb0 i)]
  refine (hs.norm_le_of_bounded hbk fun n => ?_).trans
    (mul_le_mul_of_nonneg_left hle (by positivity))
  rw [norm_smul, norm_ec, hbdef]
  have hp : |t| ^ (n + k) ≤ (|t| / (t₀ / 4)) ^ k * (t₀ / 4) ^ (n + k) := by
    rw [div_pow, pow_add (t₀ / 4), pow_add |t|]
    have e : |t| ^ k / (t₀ / 4) ^ k * ((t₀ / 4) ^ n * (t₀ / 4) ^ k) = (t₀ / 4) ^ n * |t| ^ k := by
      have hne : (t₀ / 4) ^ k ≠ 0 := pow_ne_zero _ ht₁.ne'
      rw [div_mul_eq_mul_div, div_eq_iff hne]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) ht n) (by positivity)
  calc |t| ^ (n + k) / ((n + k).factorial : ℝ) * ‖(((K ^ (n + k)) x : D) : E)‖
      ≤ (|t| / (t₀ / 4)) ^ k * (t₀ / 4) ^ (n + k) / ((n + k).factorial : ℝ)
          * ‖(((K ^ (n + k)) x : D) : E)‖ := by gcongr
    _ = _ := by ring

lemma AnalyticGen.tendsto_U_zero_D (h : AnalyticGen D K t₀) (x : D) :
    Tendsto (fun t => h.U t (x : E)) (𝓝 0) (𝓝 (x : E)) := by
  obtain ⟨S, hS0, hS⟩ := h.tail_bound x
  have ht₁ : 0 < t₀ / 4 := by have := h.pos; positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ), ‖h.U t (x : E) - x‖ ≤ |t| / (t₀ / 4) * S := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) ht₁] with t ht
    have ht' : |t| ≤ t₀ / 4 := by simpa [Real.dist_eq] using ht
    have := hS 1 t ht'
    simpa [ec] using this
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) hb ?_
  have : Tendsto (fun t : ℝ => |t| / (t₀ / 4) * S) (𝓝 0) (𝓝 (|(0 : ℝ)| / (t₀ / 4) * S)) :=
    ((continuous_abs.div_const _).mul continuous_const).tendsto 0
  simpa using this

lemma AnalyticGen.tendsto_U_zero (h : AnalyticGen D K t₀) (y : E) :
    Tendsto (fun t => h.U t y) (𝓝 0) (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.mp (h.dense y) (ε / 3) (by positivity)
  have := (Metric.tendsto_nhds.mp (h.tendsto_U_zero_D ⟨x, hx⟩)) (ε / 3) (by positivity)
  filter_upwards [this] with t ht
  have e : dist (h.U t y) (h.U t x) = dist y x := by
    rw [dist_eq_norm, ← map_sub, h.norm_U, dist_eq_norm]
  calc dist (h.U t y) y ≤ dist (h.U t y) (h.U t x) + dist (h.U t x) x + dist x y :=
        dist_triangle4 _ _ _ _
    _ < ε := by rw [e, dist_comm x y]; linarith

/-- Strong continuity. -/
theorem AnalyticGen.continuous_U (h : AnalyticGen D K t₀) (y : E) :
    Continuous fun t => h.U t y := by
  rw [continuous_iff_continuousAt]
  intro t
  have e : (fun t' => h.U t' y) = fun t' => h.U t (h.U (t' - t) y) := by
    funext t'; rw [← h.U_add_apply]; congr 2; ring
  rw [e]
  have h1 : Tendsto (fun t' : ℝ => t' - t) (𝓝 t) (𝓝 0) := by
    have := (continuous_sub_right t).tendsto t
    simpa using this
  have h2 := (h.tendsto_U_zero y).comp h1
  have h3 := ((h.U t).continuous.tendsto y).comp h2
  have e2 : h.U t y = h.U t (h.U (t - t) y) := by rw [sub_self, h.U_zero]; rfl
  show Tendsto _ _ (𝓝 (h.U t (h.U (t - t) y)))
  rw [← e2]; exact h3

lemma AnalyticGen.hasDerivAt_U_zero (h : AnalyticGen D K t₀) (x : D) :
    HasDerivAt (fun t => h.U t (x : E)) (Complex.I • ((K x : D) : E)) 0 := by
  obtain ⟨S, hS0, hS⟩ := h.tail_bound x
  have ht₁ : 0 < t₀ / 4 := by have := h.pos; positivity
  rw [hasDerivAt_iff_tendsto]
  have hb : ∀ᶠ t in 𝓝 (0 : ℝ),
      ‖t - 0‖⁻¹ * ‖h.U t (x : E) - h.U 0 (x : E) - (t - 0) • (Complex.I • ((K x : D) : E))‖
        ≤ |t| * (S / (t₀ / 4) ^ 2) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) ht₁] with t ht
    have ht' : |t| ≤ t₀ / 4 := by simpa [Real.dist_eq] using ht
    have h2 := hS 2 t ht'
    have e : h.U t (x : E) - h.U 0 (x : E) - (t - 0) • (Complex.I • ((K x : D) : E))
        = h.U t (x : E) - ∑ i ∈ range 2, ec t i • (((K ^ i) x : D) : E) := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, h.U_zero, sub_zero]
      simp only [ec, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul, pow_one,
        Nat.factorial_one, ContinuousLinearMap.one_apply, Module.End.one_apply]
      rw [sub_sub, ← Complex.coe_smul, smul_smul, mul_comm]
    rw [e, sub_zero, Real.norm_eq_abs]
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have hpos : 0 < |t| := abs_pos.mpr ht0
      calc |t|⁻¹ * ‖h.U t (x : E) - ∑ i ∈ range 2, ec t i • (((K ^ i) x : D) : E)‖
          ≤ |t|⁻¹ * ((|t| / (t₀ / 4)) ^ 2 * S) :=
            mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hpos.le)
        _ = |t| * (S / (t₀ / 4) ^ 2) := by
            have h1 := hpos.ne'
            have h2 : (t₀ / 4) ^ 2 ≠ 0 := pow_ne_zero _ ht₁.ne'
            rw [div_pow, mul_div_assoc', eq_div_iff h2]
            calc |t|⁻¹ * (|t| ^ 2 / (t₀ / 4) ^ 2 * S) * (t₀ / 4) ^ 2
                = (|t|⁻¹ * |t|) * |t| * S * ((t₀ / 4) ^ 2 / (t₀ / 4) ^ 2) := by ring
              _ = |t| * S := by rw [inv_mul_cancel₀ h1, div_self h2]; ring
  refine squeeze_zero' (Eventually.of_forall fun t => by positivity) hb ?_
  have : Tendsto (fun t : ℝ => |t| * (S / (t₀ / 4) ^ 2)) (𝓝 0)
      (𝓝 (|(0 : ℝ)| * (S / (t₀ / 4) ^ 2))) :=
    (continuous_abs.mul continuous_const).tendsto 0
  simpa using this

/-- On `D` the group is differentiable with `d/dt U(t)x = U(t) iKx`. -/
theorem AnalyticGen.hasDerivAt_U (h : AnalyticGen D K t₀) (x : D) (t : ℝ) :
    HasDerivAt (fun t => h.U t (x : E)) (h.U t (Complex.I • ((K x : D) : E))) t := by
  have e : (fun t' => h.U t' (x : E)) = fun t' => h.U t (h.U (t' - t) (x : E)) := by
    funext t'; rw [← h.U_add_apply]; congr 2; ring
  rw [e]
  have h0 : HasDerivAt (fun t' => h.U (t' - t) (x : E)) (Complex.I • ((K x : D) : E)) t := by
    have := h.hasDerivAt_U_zero x
    rw [← sub_self t] at this
    exact this.comp_sub_const t t
  exact ((h.U t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h0

end Regularity

/-! ### Intertwiners and convergence of groups -/

section Intertwine

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
  {D₁ : Submodule ℂ E₁} {K₁ : D₁ →ₗ[ℂ] D₁} {D₂ : Submodule ℂ E₂} {K₂ : D₂ →ₗ[ℂ] D₂} {t₀ : ℝ}

/-- A bounded operator `T` with `⟨K₂F, TO⟩ = ⟨F, TK₁O⟩` on the domains intertwines the groups. -/
theorem AnalyticGen.intertwine (h₁ : AnalyticGen D₁ K₁ t₀) (h₂ : AnalyticGen D₂ K₂ t₀)
    (T : E₁ →L[ℂ] E₂)
    (hT : ∀ (F : D₂) (O : D₁),
      ⟪((K₂ F : D₂) : E₂), T (O : E₁)⟫_ℂ = ⟪(F : E₂), T ((K₁ O : D₁) : E₁)⟫_ℂ)
    (t : ℝ) (y : E₁) : T (h₁.U t y) = h₂.U t (T y) := by
  revert y
  refine local_induction (half_pos h₁.pos)
    (P := fun t => ∀ y, T (h₁.U t y) = h₂.U t (T y)) ?_ ?_ t
  · intro a ha
    have hA : ∀ (F : D₂) (O : D₁), ⟪h₂.U a (F : E₂), T (h₁.U a (O : E₁))⟫_ℂ
        = ⟪(F : E₂), T (O : E₁)⟫_ℂ := by
      intro F O
      rw [h₂.U_apply_D ha, h₁.U_apply_D ha,
        expS_inner h₁ h₂ T hT F O (s := a) (t := a) (by linarith), sub_self, expS_zero]
    have hB1 : ∀ (F : D₂) (O : E₁), ⟪h₂.U a (F : E₂), T (h₁.U a O)⟫_ℂ = ⟪(F : E₂), T O⟫_ℂ := by
      intro F
      have := Continuous.ext_on h₁.dense (f := fun O => ⟪h₂.U a (F : E₂), T (h₁.U a O)⟫_ℂ)
        (g := fun O => ⟪(F : E₂), T O⟫_ℂ)
        (continuous_const.inner (T.continuous.comp (h₁.U a).continuous))
        (continuous_const.inner T.continuous) (fun O hO => hA F ⟨O, hO⟩)
      exact fun O => congrFun this O
    have hB : ∀ (F : E₂) (O : E₁), ⟪h₂.U a F, T (h₁.U a O)⟫_ℂ = ⟪F, T O⟫_ℂ := by
      intro F O
      have := Continuous.ext_on h₂.dense (f := fun F => ⟪h₂.U a F, T (h₁.U a O)⟫_ℂ)
        (g := fun F => ⟪F, T O⟫_ℂ)
        ((h₂.U a).continuous.inner continuous_const) (continuous_id.inner continuous_const)
        (fun F hF => hB1 ⟨F, hF⟩ O)
      exact congrFun this F
    intro y
    refine ext_inner_left ℂ fun F => ?_
    have e1 := hB (h₂.U (-a) F) y
    rw [h₂.U_apply_neg] at e1
    rw [e1, h₂.inner_U_left, neg_neg]
  · intro a b ha hb y
    rw [h₁.U_add_apply, ha, hb, ← h₂.U_add_apply]

end Intertwine

section Convergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {D : Submodule ℂ E} {K : D →ₗ[ℂ] D} {t₀ : ℝ}

/-- Convergence of groups: if for every `x ∈ D` and `m` the vectors `K_n^m x` equal `K^m x`
eventually in `n`, with a common analytic majorant, then `U_n(t) → U(t)` strongly for
every `t`. -/
theorem AnalyticGen.tendsto_U (h : AnalyticGen D K t₀) {Kn : ℕ → D →ₗ[ℂ] D}
    (hn : ∀ n, AnalyticGen D (Kn n) t₀)
    (hev : ∀ (x : D) (m : ℕ), ∀ᶠ n in atTop, (Kn n ^ m) x = (K ^ m) x)
    (hdom : ∀ x : D, ∃ c : ℕ → ℝ, (∀ t : ℝ, |t| < t₀ → Summable fun m : ℕ =>
        |t| ^ m / (m.factorial : ℝ) * c m) ∧
      ∀ᶠ n in atTop, ∀ m, ‖(((Kn n ^ m) x : D) : E)‖ ≤ c m)
    (t : ℝ) (y : E) : Tendsto (fun n => (hn n).U t y) atTop (𝓝 (h.U t y)) := by
  revert y
  refine local_induction (half_pos h.pos)
    (P := fun t => ∀ y, Tendsto (fun n => (hn n).U t y) atTop (𝓝 (h.U t y))) ?_ ?_ t
  · intro a ha
    have ha' : |a| < t₀ := by linarith [h.pos]
    have hD : ∀ x : D, Tendsto (fun n => (hn n).U a (x : E)) atTop (𝓝 (h.U a (x : E))) := by
      intro x
      obtain ⟨c, hc, hcb⟩ := hdom x
      have e1 : ∀ n, (hn n).U a (x : E) = ∑' m : ℕ, ec a m • (((Kn n ^ m) x : D) : E) :=
        fun n => (hn n).U_apply_D ha x
      have e2 : h.U a (x : E) = ∑' m : ℕ, ec a m • (((K ^ m) x : D) : E) := h.U_apply_D ha x
      simp_rw [e1]; rw [e2]
      refine tendsto_tsum_of_dominated_convergence (hc a ha') (fun m => ?_) ?_
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev x m] with n hn'
        rw [hn']
      · filter_upwards [hcb] with n hn' m
        rw [norm_smul, norm_ec]
        exact mul_le_mul_of_nonneg_left (hn' m) (by positivity)
    intro y
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.mp (h.dense y) (ε / 3) (by positivity)
    have := (Metric.tendsto_nhds.mp (hD ⟨x, hx⟩)) (ε / 3) (by positivity)
    filter_upwards [this] with n hn'
    have e1 : dist ((hn n).U a y) ((hn n).U a x) = dist y x := by
      rw [dist_eq_norm, ← map_sub, (hn n).norm_U, dist_eq_norm]
    have e2 : dist (h.U a x) (h.U a y) = dist y x := by
      rw [dist_eq_norm, ← map_sub, h.norm_U, dist_eq_norm, norm_sub_rev]
    calc dist ((hn n).U a y) (h.U a y)
        ≤ dist ((hn n).U a y) ((hn n).U a x) + dist ((hn n).U a x) (h.U a x)
          + dist (h.U a x) (h.U a y) := dist_triangle4 _ _ _ _
      _ < ε := by rw [e1, e2]; linarith
  · intro a b ha hb y
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hbound : ∀ n, ‖(hn n).U (a + b) y - h.U (a + b) y‖
        ≤ ‖(hn n).U b y - h.U b y‖ + ‖(hn n).U a (h.U b y) - h.U a (h.U b y)‖ := by
      intro n
      rw [(hn n).U_add_apply, h.U_add_apply]
      calc ‖(hn n).U a ((hn n).U b y) - h.U a (h.U b y)‖
          = ‖(hn n).U a ((hn n).U b y - h.U b y) + ((hn n).U a (h.U b y) - h.U a (h.U b y))‖ := by
            rw [map_sub]; congr 1; abel
        _ ≤ ‖(hn n).U a ((hn n).U b y - h.U b y)‖ + ‖(hn n).U a (h.U b y) - h.U a (h.U b y)‖ :=
            norm_add_le _ _
        _ = _ := by rw [(hn n).norm_U]
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hb y)
    have h2 := tendsto_iff_norm_sub_tendsto_zero.mp (ha (h.U b y))
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact squeeze_zero (fun n => norm_nonneg _) hbound h3

end Convergence

end Kpz.Setting
