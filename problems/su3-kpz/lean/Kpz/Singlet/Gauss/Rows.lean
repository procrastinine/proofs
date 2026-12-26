import Kpz.Singlet.Gauss.Stripes
import Kpz.TraceState.Pad

/-!
# Weighted sums of translates on the open chain

Let `M_0, …, M_{J-1}` be matrices on the sites `[-ρ, ρ]` with trace zero. On the open chain `[1 - n, n]`
we consider the sums

  `Σ_j Σ_l t^{-1/2} g_j(l) 𝖲^l M_j`

with bounded real weights `g_j`. `emb_rowSum` identifies them with sums of translates on the infinite
chain, and `family_chf` is the block central limit theorem for two such sums `X`, `Z`:
`τ(e^{-iθX} e^{iθZ})` is close to `exp(-θ² ‖Z - X‖² / 2)`, uniformly in the weights, once `t` is large and
`n` is at most a constant times `t`.
-/

noncomputable section

open Filter Topology Kpz.Setting Kpz.Rows Kpz.Fibre Kpz.TraceState
open scoped InnerProductSpace ComplexConjugate Matrix

namespace Kpz.Singlet

variable {d : ℕ} [NeZero d]

/-- The translate of a matrix on `[-ρ, ρ]` whose last site has the index `k` on the chain
`[1 - n, n]`. -/
def placeM (n ρ : ℕ) (M : Op d (2 * ρ + 1)) (k : ℕ) : Op d (2 * n) :=
  padL d (1 - (n : ℤ)) (2 * n) (k - 2 * ρ) (2 * ρ + 1) M

/-- `Σ_l g(l) 𝖲^l M` over the translates inside the chain `[1 - n, n]`. -/
def rowSum (n ρ : ℕ) (g : ℤ → ℝ) (M : Op d (2 * ρ + 1)) : Op d (2 * n) :=
  ∑ k ∈ Finset.Ico (2 * ρ) (2 * n), (g ((k : ℤ) + 1 - n - ρ) : ℂ) • placeM n ρ M k

lemma emb_rowSum {n ρ : ℕ} (g : ℤ → ℝ) (M : Op d (2 * ρ + 1)) :
    Setting.emb (1 - (n : ℤ)) (2 * n) (rowSum n ρ g M) =
      ∑ l ∈ Finset.Ioc ((ρ : ℤ) - n) (n - ρ), (g l : ℂ) • Sh l (Setting.emb (-(ρ : ℤ)) (2 * ρ + 1) M) := by
  unfold rowSum
  rw [Setting.emb_sum]
  refine Finset.sum_bij (fun (k : ℕ) _ => (k : ℤ) + 1 - n - ρ) ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_Ioc]; omega
  · intro k _ k' _ h; omega
  · intro l hl
    rw [Finset.mem_Ioc] at hl
    exact ⟨(l + n + ρ - 1).toNat, Finset.mem_Ico.2 (by omega), by push_cast; omega⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    unfold placeM
    rw [Setting.emb_smul, emb_padL (by omega), Sh_emb]
    congr 2
    push_cast [Nat.cast_sub hk.1]; ring

/-- A finite family of weighted sums of translates, with a common factor `s`. -/
def famSum (n ρ J : ℕ) (g : ℕ → ℤ → ℝ) (M : ℕ → Op d (2 * ρ + 1)) (s : ℝ) : Op d (2 * n) :=
  ∑ j ∈ Finset.range J, (s : ℂ) • rowSum n ρ (g j) (M j)

/-- The part of a family at one position. -/
def famLoc (n ρ J : ℕ) (g : ℕ → ℤ → ℝ) (M : ℕ → Op d (2 * ρ + 1)) (s : ℝ) (k : ℕ) : Op d (2 * n) :=
  ∑ j ∈ Finset.range J, ((s * g j ((k : ℤ) + 1 - n - ρ) : ℝ) : ℂ) • placeM n ρ (M j) k

lemma famSum_eq (n ρ J : ℕ) (g : ℕ → ℤ → ℝ) (M : ℕ → Op d (2 * ρ + 1)) (s : ℝ) :
    famSum n ρ J g M s = ∑ k ∈ Finset.Ico (2 * ρ) (2 * n), famLoc n ρ J g M s k := by
  unfold famSum famLoc rowSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_smul]; push_cast; rfl

lemma isLoc_famLoc {n ρ J k : ℕ} (hk : 2 * ρ ≤ k) (hk' : k < 2 * n) (g : ℕ → ℤ → ℝ)
    (M : ℕ → Op d (2 * ρ + 1)) (s : ℝ) : IsLoc (TraceState.win (2 * ρ) k) (famLoc n ρ J g M s k) := by
  refine IsLoc.sum _ fun j _ => ((isLoc_padL (by omega) _ _).mono fun x hx => ?_).smul _
  simp only [blockSites, TraceState.win, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  omega

lemma tau_famLoc {n ρ J k : ℕ} (hk : 2 * ρ ≤ k) (hk' : k < 2 * n) (g : ℕ → ℤ → ℝ)
    {M : ℕ → Op d (2 * ρ + 1)} (hM : ∀ j, TraceState.tau (M j) = 0) (s : ℝ) :
    TraceState.tau (famLoc n ρ J g M s k) = 0 := by
  unfold famLoc placeM
  rw [TraceState.tau_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [TraceState.tau_smul, tau_padL (by omega), hM, mul_zero]

lemma opN_famLoc_le {n ρ J k : ℕ} (hk : 2 * ρ ≤ k) (hk' : k < 2 * n) {g : ℕ → ℤ → ℝ}
    (hg : ∀ j l, |g j l| ≤ 1) (M : ℕ → Op d (2 * ρ + 1)) {s : ℝ} (hs : 0 ≤ s) :
    opN (famLoc n ρ J g M s k) ≤ s * ∑ j ∈ Finset.range J, opN (M j) := by
  unfold famLoc
  refine (opN_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [opN_smul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs]
  refine mul_le_mul (mul_le_of_le_one_right hs (hg _ _)) (opN_padL_le (by omega) _ _) (opN_nonneg _) hs

/-- **The block central limit theorem for weighted sums of translates.** -/
theorem family_chf (ρ J : ℕ) {M : ℕ → Op d (2 * ρ + 1)} (hM : ∀ j, TraceState.tau (M j) = 0) (θ : ℝ)
    {A : ℝ} (hA : 0 ≤ A) {ε : ℝ} (hε : 0 < ε) : ∃ T : ℝ, ∀ t : ℝ, T ≤ t → ∀ n : ℕ, ρ ≤ n → (n : ℝ) ≤ A * t →
      ∀ g h : ℕ → ℤ → ℝ, (∀ j l, |g j l| ≤ 1) → (∀ j l, |h j l| ≤ 1) →
        ‖TraceState.tau (expI (hermPart (famSum n ρ J g M (√t)⁻¹)) (-θ) *
              expI (hermPart (famSum n ρ J h M (√t)⁻¹)) θ) -
            (Real.exp (-(θ ^ 2 * n2 (hermPart (famSum n ρ J h M (√t)⁻¹) -
              hermPart (famSum n ρ J g M (√t)⁻¹)) ^ 2 / 2)) : ℂ)‖ ≤ ε := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁, κ₁ = ∑ j ∈ Finset.range J, opN (M j) := ⟨_, rfl⟩
  have hκ₁0 : 0 ≤ κ₁ := by rw [hκ₁]; exact Finset.sum_nonneg fun j _ => opN_nonneg _
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2 * κ₁ + 4 * A := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨ℓ, hℓ, L0, hL0⟩ := exists_blockErr_lt (2 * ρ) hκ0 θ hε
  refine ⟨max (L0 + 1) 1, fun t ht n hρn hnt g h hg hh => ?_⟩
  have ht1 : 1 ≤ t := (le_max_right _ _).trans ht
  have ht0 : 0 < t := by linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = ⌊t⌋₊ := ⟨_, rfl⟩
  have hΛt : (Λ : ℝ) ≤ t := by rw [hΛ]; exact Nat.floor_le ht0.le
  have htΛ : t < Λ + 1 := by rw [hΛ]; exact Nat.lt_floor_add_one t
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; exact Nat.le_floor (by exact_mod_cast ht1)
  have hΛ1' : (1 : ℝ) ≤ Λ := by exact_mod_cast hΛ1
  have hΛL0 : L0 ≤ Λ := by
    rw [hΛ]; refine Nat.le_floor ?_
    linarith [(le_max_left ((L0 : ℝ) + 1) 1).trans ht]
  obtain ⟨hℓΛ, hθ, herr⟩ := hL0 Λ hΛL0
  have hs0 : 0 ≤ (√t)⁻¹ := by positivity
  have hsum : ∀ g : ℕ → ℤ → ℝ, hermPart (famSum n ρ J g M (√t)⁻¹) =
      ∑ k ∈ Finset.Ico (2 * ρ) (2 * ρ + (2 * n - 2 * ρ)), hermPart (famLoc n ρ J g M (√t)⁻¹ k) := fun g => by
    rw [famSum_eq, hermPart_sum, show 2 * ρ + (2 * n - 2 * ρ) = 2 * n by omega]
  have hmem : ∀ k ∈ Finset.Ico (2 * ρ) (2 * ρ + (2 * n - 2 * ρ)), 2 * ρ ≤ k ∧ k < 2 * n := fun k hk => by
    rw [Finset.mem_Ico] at hk; omega
  have hop : ∀ g : ℕ → ℤ → ℝ, (∀ j l, |g j l| ≤ 1) → ∀ k ∈ Finset.Ico (2 * ρ) (2 * ρ + (2 * n - 2 * ρ)),
      opN (hermPart (famLoc n ρ J g M (√t)⁻¹ k)) ≤ (√t)⁻¹ * κ₁ := fun g hg k hk =>
    (opN_hermPart_le _).trans (by rw [hκ₁]; exact opN_famLoc_le (hmem k hk).1 (hmem k hk).2 hg M hs0)
  rw [hsum g, hsum h]
  refine (block_clt_bound hd0 (2 * ρ) hκ0 θ hℓ hℓΛ hθ ?_ _ _ ?_ ?_ ?_ ?_).trans herr.le
  · have h1 : ((2 * n - 2 * ρ : ℕ) : ℝ) ≤ 2 * n := by
      exact_mod_cast Nat.sub_le (2 * n) (2 * ρ)
    have h2 : t ≤ 2 * Λ := by linarith
    have h3 : A * t ≤ A * (2 * Λ) := mul_le_mul_of_nonneg_left h2 hA
    have h4 : 0 ≤ 2 * κ₁ * Λ := by positivity
    rw [hκ]; linarith
  · intro k hk
    exact ⟨(isLoc_famLoc (hmem k hk).1 (hmem k hk).2 g M _).hermPart,
      (isLoc_famLoc (hmem k hk).1 (hmem k hk).2 h M _).hermPart⟩
  · intro k _; exact ⟨hermPart_conjTranspose _, hermPart_conjTranspose _⟩
  · intro k hk
    exact ⟨tau_hermPart (tau_famLoc (hmem k hk).1 (hmem k hk).2 g hM _),
      tau_hermPart (tau_famLoc (hmem k hk).1 (hmem k hk).2 h hM _)⟩
  · intro k hk
    have h1 := add_le_add (hop g hg k hk) (hop h hh k hk)
    refine h1.trans ?_
    have h2 : (√t)⁻¹ ≤ (√(Λ : ℝ))⁻¹ := inv_anti₀ (by positivity) (Real.sqrt_le_sqrt hΛt)
    have h3 : (√t)⁻¹ * κ₁ ≤ (√(Λ : ℝ))⁻¹ * κ₁ := mul_le_mul_of_nonneg_right h2 hκ₁0
    have h4 : 0 ≤ (√(Λ : ℝ))⁻¹ * (4 * A) := by positivity
    rw [div_eq_inv_mul, hκ]; linarith

/-! ### Sums of translates of one vector -/

omit [NeZero d] in
/-- The translates of a vector of `𝒦_f` are orthogonal. -/
lemma norm_sq_sum_Sh [NeZero d] (s : Finset ℤ) (x : Kf d) :
    ‖∑ l ∈ s, Sh l (x : Hs d)‖ ^ 2 = s.card * ‖x‖ ^ 2 := by
  have h := (orthogonalFamily_VK (d := d)).norm_sum (fun _ => x) s
  simp only [VK_apply] at h
  rw [h, Finset.sum_const, nsmul_eq_mul]

/-- The weight of a stripe between the sites `0` and `m`. -/
def stripeW (m l : ℤ) : ℝ := (if 0 < l ∧ l ≤ m then 1 else 0) - (if m < l ∧ l ≤ 0 then 1 else 0)

lemma abs_stripeW_le (m l : ℤ) : |stripeW m l| ≤ 1 := by
  unfold stripeW; split_ifs <;> norm_num

/-- A stripe as a weighted sum over the sites of an interval that contains it. -/
lemma sum_stripeW {a c m : ℤ} (h1 : a ≤ m) (h2 : m ≤ c) (h3 : a ≤ 0) (h4 : 0 ≤ c) (x : Hs d) :
    ∑ l ∈ Finset.Ioc a c, (stripeW m l : ℂ) • Sh l x = stripe m x := by
  have e : ∀ l, (stripeW m l : ℂ) • Sh l x = (if 0 < l ∧ l ≤ m then Sh l x else 0) -
      (if m < l ∧ l ≤ 0 then Sh l x else 0) := fun l => by
    unfold stripeW; split_ifs <;> simp
  simp only [e]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter, stripe]
  congr 1
  · refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
  · refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_Ioc]; omega

/-- The left half of an interval as a weighted sum. -/
lemma sum_leftW {a c : ℤ} (h4 : 0 ≤ c) (x : Hs d) :
    ∑ l ∈ Finset.Ioc a c, ((if l ≤ 0 then 1 else 0 : ℝ) : ℂ) • Sh l x = ∑ l ∈ Finset.Ioc a 0, Sh l x := by
  have e : ∀ l : ℤ, ((if l ≤ 0 then 1 else 0 : ℝ) : ℂ) • Sh l x = if l ≤ 0 then Sh l x else 0 := fun l => by
    split_ifs <;> simp
  simp only [e]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (Finset.ext fun l => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_Ioc]; omega

end Kpz.Singlet
