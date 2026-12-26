import Kpz.EasyAxis.Channel
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The spectrum of the one-site channel

The channel `N = 1 - L/(2W)` of the XXZ rows acts on the functions of the `s+1` auxiliary states,
where `L` is the Laplacian of the auxiliary chain with the conductances
`u_k = sinh(η(k+1)) sinh(η(s-k))` between `k` and `k+1`.

* `gap_quadratic`: `|Lg|² ≥ 2 sinh²η ⟨g, Lg⟩`. This follows from the concavity
  `2u_k - u_{k-1} - u_{k+1} = 2 sinh²η cosh(η(2k+1-s))` of the conductances, so every nonzero
  eigenvalue of `L` is at least `2 sinh²η` for every `s` (`gap_form`).
* `spectral_data`: with the weights `p_i` of the function `f₁(k) = k - s/2` in the eigenbasis of
  `N`, the moments `⟨f₁, N^n f₁⟩` are `Σ_i p_i ν_i^n`, where `Σ_i p_i = s(s+2)/12` and
  `1 - 2w_s²/W ≤ ν_i ≤ 1 - sinh²η/W`.
* `overlap_moment`: the overlap of the row after `n` steps is the difference of two moments.
-/

noncomputable section

open Finset
open scoped InnerProductSpace

namespace Kpz.EasyAxis

variable {η : ℝ} (s : ℕ)

/-! ### Quadratic forms -/

/-- The Laplacian of the auxiliary chain. -/
def lap (η : ℝ) (s : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  -(up η s k * (f (k + 1) - f k) + down η s k * (f (k - 1) - f k))

lemma step_eq (W : ℝ) (f : ℕ → ℝ) (k : ℕ) : step η s W f k = f k - lap η s f k / (2 * W) := by
  unfold step lap; ring

lemma sum_mul_lap (g f : ℕ → ℝ) : ∑ k ∈ range (s + 1), g k * lap η s f k
    = ∑ k ∈ range s, up η s k * ((g (k + 1) - g k) * (f (k + 1) - f k)) := by
  have h := sum_by_parts (η := η) s g f
  unfold lap
  simp only [mul_neg, sum_neg_distrib]
  rw [h, neg_neg]

lemma concavity (k : ℕ) : 2 * up η s k - up η s (k + 1) - down η s k
    = 2 * (Real.sinh η ^ 2 * Real.cosh (2 * (η * (k - s / 2 + 1 / 2)))) := by
  rw [up_eq, up_eq, down_eq]
  push_cast
  rw [show η * ((k : ℝ) + 1 - s / 2 + 1 / 2) = η * (k - s / 2 + 1 / 2) + η by ring,
    show η * ((k : ℝ) - s / 2 - 1 / 2) = η * (k - s / 2 + 1 / 2) - η by ring, Real.sinh_add,
    Real.sinh_sub, Real.cosh_two_mul]
  linear_combination 2 * Real.sinh (η * (k - s / 2 + 1 / 2)) ^ 2 * Real.cosh_sq η

lemma up_pos (hη : 0 < η) {k : ℕ} (hk : k < s) : 0 < up η s k := by
  have : (k : ℝ) < s := by exact_mod_cast hk
  exact mul_pos (Real.sinh_pos_iff.2 (by positivity))
    (Real.sinh_pos_iff.2 (mul_pos hη (by linarith)))

/-- **The spectral gap, as an inequality for quadratic forms.** -/
theorem gap_quadratic (hη : 0 ≤ η) (g : ℕ → ℝ) :
    2 * Real.sinh η ^ 2 * ∑ k ∈ range (s + 1), g k * lap η s g k
      ≤ ∑ k ∈ range (s + 1), lap η s g k ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = up η s := ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → ℝ, ψ = fun k => g (k + 1) - g k := ⟨_, rfl⟩
  have ha0 : ∀ k ≤ s, 0 ≤ a k := fun k hk => by rw [ha]; exact up_nonneg s hη hk
  have has : a s = 0 := by rw [ha]; exact up_top η s
  have e0 : lap η s g 0 = -(a 0 * ψ 0) := by unfold lap; rw [down_zero, ha, hψ]; ring
  have e1 : ∀ k, lap η s g (k + 1) = a k * ψ k - a (k + 1) * ψ (k + 1) := fun k => by
    unfold lap; rw [down_succ, ha, hψ, Nat.add_sub_cancel]; ring
  have h1 : ∀ k ∈ range s, a k ^ 2 * ψ k ^ 2 + a (k + 1) ^ 2 * ψ (k + 1) ^ 2
      - a k * a (k + 1) * ψ k ^ 2 - a k * a (k + 1) * ψ (k + 1) ^ 2 ≤ lap η s g (k + 1) ^ 2 := by
    intro k hk
    have hk := mem_range.1 hk
    rw [e1]
    have := mul_nonneg (mul_nonneg (ha0 k hk.le) (ha0 (k + 1) hk)) (sq_nonneg (ψ k - ψ (k + 1)))
    nlinarith
  have shift : ∀ F : ℕ → ℝ, F s = 0 → ∑ k ∈ range s, F (k + 1) + F 0 = ∑ k ∈ range s, F k :=
    fun F hF => by rw [← sum_range_succ', sum_range_succ, hF, add_zero]
  have h2 := shift (fun k => a k ^ 2 * ψ k ^ 2) (by simp [has])
  have h3 := shift (fun k => down η s k * a k * ψ k ^ 2) (by simp [has])
  simp only [down_succ, down_zero, ← ha, zero_mul, add_zero] at h3
  have h4 : ∑ k ∈ range s, a k * ψ k ^ 2 * (2 * a k - a (k + 1) - down η s k)
      ≤ ∑ k ∈ range (s + 1), lap η s g k ^ 2 := by
    rw [sum_range_succ', e0]
    have h5 := sum_le_sum h1
    simp only [sum_sub_distrib, sum_add_distrib] at h5
    have h6 : ∑ k ∈ range s, a k * ψ k ^ 2 * (2 * a k - a (k + 1) - down η s k)
        = 2 * ∑ k ∈ range s, a k ^ 2 * ψ k ^ 2 - ∑ k ∈ range s, a k * a (k + 1) * ψ k ^ 2
          - ∑ k ∈ range s, down η s k * a k * ψ k ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by ring
    rw [h6, ← h3]
    have h7 : (-(a 0 * ψ 0)) ^ 2 = a 0 ^ 2 * ψ 0 ^ 2 := by ring
    rw [h7]
    linarith
  refine le_trans ?_ h4
  rw [sum_mul_lap, mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk := mem_range.1 hk
  rw [ha, concavity, ← ha]
  have h8 := Real.one_le_cosh (2 * (η * (k - s / 2 + 1 / 2)))
  have h9 : 0 ≤ a k * ψ k ^ 2 := mul_nonneg (ha0 k hk.le) (sq_nonneg _)
  have h10 : 0 ≤ Real.sinh η ^ 2 := sq_nonneg _
  rw [hψ] at h9 ⊢
  nlinarith [mul_nonneg (mul_nonneg h9 h10) (sub_nonneg.2 h8)]

/-- The Laplacian is at most `4w_s²`. -/
theorem top_quadratic (hη : 0 ≤ η) (g : ℕ → ℝ) :
    ∑ k ∈ range (s + 1), g k * lap η s g k
      ≤ 4 * width η s ^ 2 * ∑ k ∈ range (s + 1), g k ^ 2 := by
  have h1 : ∀ k ∈ range s, up η s k * ((g (k + 1) - g k) * (g (k + 1) - g k))
      ≤ 2 * (up η s k * g k ^ 2) + 2 * (down η s (k + 1) * g (k + 1) ^ 2) := by
    intro k hk
    rw [down_succ]
    nlinarith [mul_nonneg (up_nonneg s hη (mem_range.1 hk).le) (sq_nonneg (g (k + 1) + g k))]
  have h2 : ∑ k ∈ range s, down η s (k + 1) * g (k + 1) ^ 2
      = ∑ k ∈ range (s + 1), down η s k * g k ^ 2 := by
    rw [sum_range_succ' (fun k => down η s k * g k ^ 2), down_zero]; ring
  have h3 : ∑ k ∈ range s, up η s k * g k ^ 2 = ∑ k ∈ range (s + 1), up η s k * g k ^ 2 := by
    rw [sum_range_succ (fun k => up η s k * g k ^ 2), up_top]; ring
  rw [sum_mul_lap]
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, h2, h3, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [up_eq, down_eq]
  nlinarith [mul_nonneg (sq_nonneg (Real.sinh (η * (k - s / 2 + 1 / 2)))) (sq_nonneg (g k)),
    mul_nonneg (sq_nonneg (Real.sinh (η * (k - s / 2 - 1 / 2)))) (sq_nonneg (g k))]

/-- **The spectral gap** (xxz:lem:data (ii)): `⟨g, Lg⟩ ≥ 2 sinh²η |g|²` if `Σ_k g_k = 0`. -/
theorem gap_form (hη : 0 < η) {g : ℕ → ℝ} (hg : ∑ k ∈ range (s + 1), g k = 0) :
    2 * Real.sinh η ^ 2 * ∑ k ∈ range (s + 1), g k ^ 2 ≤ ∑ k ∈ range (s + 1), g k * lap η s g k := by
  -- a solution of `Lv = g`
  obtain ⟨S, hS⟩ : ∃ S : ℕ → ℝ, S = fun k => ∑ j ∈ range (k + 1), g j := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℕ → ℝ, v = fun k => -∑ j ∈ range k, S j / up η s j := ⟨_, rfl⟩
  have hd : ∀ k < s, up η s k * (v (k + 1) - v k) = -S k := fun k hk => by
    have := (up_pos s hη hk).ne'
    simp only [hv, sum_range_succ]
    field_simp
    ring
  have hSs : S s = 0 := by rw [hS]; exact hg
  have hd' : ∀ k ≤ s, up η s k * (v (k + 1) - v k) = -S k := fun k hk => by
    rcases hk.lt_or_eq with h | rfl
    · exact hd k h
    · rw [up_top, hSs]; ring
  have hsol : ∀ k ≤ s, lap η s v k = g k := by
    intro k hk
    unfold lap
    rw [hd' k hk]
    rcases k with _ | k
    · rw [down_zero, hS]; simp
    · rw [down_succ, Nat.add_sub_cancel, show up η s k * (v k - v (k + 1)) = S k by
        have := hd k (by omega); linarith, hS]
      simp only [sum_range_succ (n := k + 1)]; ring
  have h1 := gap_quadratic s hη.le v
  have e1 : ∑ k ∈ range (s + 1), lap η s v k ^ 2 = ∑ k ∈ range (s + 1), g k ^ 2 :=
    sum_congr rfl fun k hk => by rw [hsol k (by have := mem_range.1 hk; omega)]
  have e2 : ∑ k ∈ range (s + 1), g k ^ 2
      = ∑ k ∈ range s, up η s k * ((g (k + 1) - g k) * (v (k + 1) - v k)) := by
    rw [← sum_mul_lap]
    exact sum_congr rfl fun k hk => by rw [hsol k (by have := mem_range.1 hk; omega), pow_two]
  rw [e1] at h1
  have h2 : (∑ k ∈ range (s + 1), g k ^ 2) ^ 2
      ≤ (∑ k ∈ range (s + 1), g k * lap η s g k) * ∑ k ∈ range (s + 1), v k * lap η s v k := by
    rw [e2, sum_mul_lap, sum_mul_lap]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun k hk => ?_) (fun k hk => ?_)
      fun k _ => le_of_eq (by ring)
    all_goals exact mul_nonneg (up_nonneg s hη.le (mem_range.1 hk).le) (mul_self_nonneg _)
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ k ∈ range (s + 1), g k ^ 2 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ k ∈ range (s + 1), g k * lap η s g k := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; exact sum_nonneg fun k _ => sq_nonneg _
  have hY0 : 0 ≤ Y := by
    rw [hY, sum_mul_lap]
    exact sum_nonneg fun k hk => mul_nonneg (up_nonneg s hη.le (mem_range.1 hk).le) (mul_self_nonneg _)
  rw [← hX] at h1 h2 ⊢
  rw [← hY] at h2 ⊢
  rcases hX0.eq_or_lt with h | h
  · rw [← h, mul_zero]; exact hY0
  · have h3 : 0 ≤ 2 * Real.sinh η ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h
    calc 2 * Real.sinh η ^ 2 * X * X = 2 * Real.sinh η ^ 2 * X ^ 2 := by ring
      _ ≤ 2 * Real.sinh η ^ 2 * (Y * ∑ k ∈ range (s + 1), v k * lap η s v k) :=
          mul_le_mul_of_nonneg_left h2 h3
      _ = Y * (2 * Real.sinh η ^ 2 * ∑ k ∈ range (s + 1), v k * lap η s v k) := by ring
      _ ≤ Y * X := mul_le_mul_of_nonneg_left h1 hY0

/-- `⟨f, L⁻¹f⟩ ≤ |f|²/(2 sinh²η)`, stated for a solution `g` of `Lg = f` (xxz:lem:data (ii)). -/
theorem inverse_form (hη : 0 ≤ η) {f g : ℕ → ℝ} (hg : ∀ k ≤ s, lap η s g k = f k) :
    2 * Real.sinh η ^ 2 * ∑ k ∈ range (s + 1), g k * f k ≤ ∑ k ∈ range (s + 1), f k ^ 2 := by
  have hg' : ∀ k ∈ range (s + 1), lap η s g k = f k := fun k hk => hg k (Nat.lt_succ_iff.1 (mem_range.1 hk))
  have h1 : ∑ k ∈ range (s + 1), g k * f k = ∑ k ∈ range (s + 1), g k * lap η s g k :=
    sum_congr rfl fun k hk => by rw [hg' k hk]
  have h2 : ∑ k ∈ range (s + 1), f k ^ 2 = ∑ k ∈ range (s + 1), lap η s g k ^ 2 :=
    sum_congr rfl fun k hk => by rw [hg' k hk]
  rw [h1, h2]
  exact gap_quadratic s hη g

/-! ### Moments of the auxiliary charge -/

lemma sum_pos : ∑ k ∈ range (s + 1), pos s k = 0 := by
  have h : ∀ n : ℕ, ∑ k ∈ range n, (k : ℝ) = n * (n - 1) / 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  unfold pos
  rw [sum_sub_distrib, h]; simp; ring

lemma sum_pos_sq : ∑ k ∈ range (s + 1), pos s k ^ 2 = (s + 1) * (s * (s + 2) / 12) := by
  have h : ∀ (n : ℕ) (c : ℝ), ∑ k ∈ range n, ((k : ℝ) - c) ^ 2
      = n * (n - 1) * (2 * n - 1) / 6 - c * (n * (n - 1)) + n * c ^ 2 := by
    intro n c; induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  unfold pos
  rw [h]; push_cast; ring

/-! ### The eigenbasis -/

/-- The space of functions on the auxiliary states. -/
abbrev Aux (s : ℕ) := EuclideanSpace ℝ (Fin (s + 1))

/-- The restriction of a sequence to the auxiliary states. -/
def res (s : ℕ) (f : ℕ → ℝ) : Aux s := WithLp.toLp 2 fun k => f k

/-- The extension of a function on the auxiliary states by `0`. -/
def ext (v : Aux s) (k : ℕ) : ℝ := if h : k < s + 1 then v ⟨k, h⟩ else 0

lemma res_ext (v : Aux s) : res s (ext s v) = v := by
  ext k
  change (if h : (k : ℕ) < s + 1 then v ⟨k, h⟩ else 0) = v k
  rw [dite_eq_left k.isLt]

lemma inner_res (f g : ℕ → ℝ) : ⟪res s f, res s g⟫_ℝ = ∑ k ∈ range (s + 1), f k * g k := by
  rw [← Fin.sum_univ_eq_sum_range fun k => f k * g k]
  simp [res, PiLp.inner_apply, mul_comm]

lemma res_congr {f g : ℕ → ℝ} (h : ∀ k ≤ s, f k = g k) : res s f = res s g := by
  ext k; exact h k (by omega)

/-- The channel as a linear map. -/
def chanMap (η : ℝ) (s : ℕ) (W : ℝ) : Aux s →ₗ[ℝ] Aux s where
  toFun v := res s (step η s W (ext s v))
  map_add' v w := by
    ext k
    simp only [res, step, ext, PiLp.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    ext k
    simp only [res, step, ext, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

lemma chanMap_res (W : ℝ) (f : ℕ → ℝ) : chanMap η s W (res s f) = res s (step η s W f) := by
  refine res_congr s fun k hk => ?_
  have h0 : ∀ j ≤ s, ext s (res s f) j = f j := fun j hj => by simp [ext, res, Nat.lt_succ_of_le hj]
  unfold step
  rw [h0 k hk, h0 (k - 1) (by omega)]
  rcases hk.lt_or_eq with h | rfl
  · rw [h0 (k + 1) h]
  · rw [up_top]; ring

lemma chanMap_symm (W : ℝ) : (chanMap η s W).IsSymmetric := by
  intro v w
  rw [← res_ext s v, ← res_ext s w, chanMap_res, chanMap_res, inner_res, inner_res]
  simp only [step_eq, sub_mul, mul_sub, sum_sub_distrib]
  congr 1
  have h1 := sum_mul_lap (η := η) s (ext s w) (ext s v)
  have h2 := sum_mul_lap (η := η) s (ext s v) (ext s w)
  have h3 : ∑ k ∈ range (s + 1), ext s w k * lap η s (ext s v) k
      = ∑ k ∈ range (s + 1), ext s v k * lap η s (ext s w) k := by
    rw [h1, h2]; exact sum_congr rfl fun k _ => by ring
  have e1 : ∀ k, lap η s (ext s v) k / (2 * W) * ext s w k
      = (2 * W)⁻¹ * (ext s w k * lap η s (ext s v) k) := fun k => by ring
  have e2 : ∀ k, ext s v k * (lap η s (ext s w) k / (2 * W))
      = (2 * W)⁻¹ * (ext s v k * lap η s (ext s w) k) := fun k => by ring
  simp only [e1, e2, ← mul_sum, h3]

/-- The moments `⟨f₁, N^n f₁⟩ = (s+1)⁻¹ Σ_m m (N^n f₁)(m)` of the function `f₁(m) = m`. -/
def moment (η : ℝ) (s : ℕ) (W : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ range (s + 1), pos s k * (step η s W)^[n] (pos s) k) / (s + 1)

lemma overlap_moment {W : ℝ} (n : ℕ) : overlap η s W ((step η s W)^[n] (pos s))
    = moment η s W n - moment η s W (n + 1) := by
  unfold moment
  obtain ⟨f, hf⟩ : ∃ f, f = (step η s W)^[n] (pos s) := ⟨_, rfl⟩
  rw [Function.iterate_succ_apply', ← hf, ← sub_div, ← sum_sub_distrib]
  have h1 : ∀ k, pos s k * f k - pos s k * step η s W f k
      = (2 * W)⁻¹ * (pos s k * lap η s f k) := fun k => by rw [step_eq]; ring
  simp only [h1]
  rw [← mul_sum, sum_mul_lap]
  unfold overlap
  have h2 : ∀ k, pos s (k + 1) - pos s k = 1 := fun k => by unfold pos; push_cast; ring
  simp only [h2, one_mul]
  rw [div_eq_inv_mul, mul_inv, div_eq_inv_mul]; ring

/-- **The spectral representation of the overlaps** (xxz:lem:channel, xxz:lem:data (ii)). -/
theorem spectral_data (hη : 0 < η) {W : ℝ} (hW : 0 < W) :
    ∃ (κ : Type) (_ : Fintype κ) (ν p : κ → ℝ), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = s * (s + 2) / 12 ∧
      (∀ i, 0 < 1 - ν i) ∧ (∀ i, Real.sinh η ^ 2 / W ≤ 1 - ν i) ∧ (∀ i, 1 - 2 * width η s ^ 2 / W ≤ ν i) ∧
      ∀ n : ℕ, moment η s W n = ∑ i, p i * ν i ^ n := by
  classical
  have hT := chanMap_symm (η := η) s W
  have hn : Module.finrank ℝ (Aux s) = s + 1 := by simp
  obtain ⟨b, hb⟩ : ∃ b, b = hT.eigenvectorBasis hn := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = hT.eigenvalues hn := ⟨_, rfl⟩
  have hbν : ∀ i, chanMap η s W (b i) = ν i • b i := fun i => by
    rw [hb, hν]; exact hT.apply_eigenvectorBasis hn i
  -- the equation for the Laplacian
  have hlap : ∀ i, ∀ k ≤ s, lap η s (ext s (b i)) k = 2 * W * (1 - ν i) * ext s (b i) k := by
    intro i k hk
    have h1 := hbν i
    rw [← res_ext s (b i), chanMap_res] at h1
    have h2 := congrArg (fun v : Aux s => v ⟨k, by omega⟩) h1
    simp only [res, PiLp.smul_apply, smul_eq_mul, step_eq] at h2
    field_simp at h2
    linarith
  have hnorm : ∀ i, ∑ k ∈ range (s + 1), ext s (b i) k ^ 2 = 1 := fun i => by
    have h1 := inner_res s (ext s (b i)) (ext s (b i))
    rw [res_ext, real_inner_self_eq_norm_sq, b.norm_eq_one, one_pow] at h1
    rw [h1]; exact sum_congr rfl fun k _ => by ring
  have hform : ∀ i, ∑ k ∈ range (s + 1), ext s (b i) k * lap η s (ext s (b i)) k
      = 2 * W * (1 - ν i) := fun i => by
    have h1 : ∑ k ∈ range (s + 1), ext s (b i) k * lap η s (ext s (b i)) k
        = 2 * W * (1 - ν i) * ∑ k ∈ range (s + 1), ext s (b i) k ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun k hk => by
        rw [hlap i k (by have := mem_range.1 hk; omega)]; ring
    rw [h1, hnorm, mul_one]
  have hsq : ∀ i, ∑ k ∈ range (s + 1), lap η s (ext s (b i)) k ^ 2
      = (2 * W * (1 - ν i)) ^ 2 := fun i => by
    have h1 : ∑ k ∈ range (s + 1), lap η s (ext s (b i)) k ^ 2
        = (2 * W * (1 - ν i)) ^ 2 * ∑ k ∈ range (s + 1), ext s (b i) k ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun k hk => by
        rw [hlap i k (by have := mem_range.1 hk; omega)]; ring
    rw [h1, hnorm, mul_one]
  have hgrad : ∀ i, 2 * W * (1 - ν i)
      = ∑ k ∈ range s, up η s k * (ext s (b i) (k + 1) - ext s (b i) k) ^ 2 := fun i => by
    rw [← hform, sum_mul_lap]; exact sum_congr rfl fun k _ => by ring
  have hle : ∀ i, 0 ≤ 1 - ν i := fun i => by
    have h1 : 0 ≤ 2 * W * (1 - ν i) := by
      rw [hgrad]
      exact sum_nonneg fun k hk =>
        mul_nonneg (up_nonneg s hη.le (mem_range.1 hk).le) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  have hgap : ∀ i, ν i ≠ 1 → Real.sinh η ^ 2 / W ≤ 1 - ν i := by
    intro i hi
    have h1 := gap_quadratic s hη.le (ext s (b i))
    rw [hform, hsq] at h1
    have h2 : 0 < 1 - ν i := lt_of_le_of_ne (hle i) fun h => hi (by linarith)
    rw [div_le_iff₀ hW]
    have h3 : 0 < 2 * W * (1 - ν i) := by positivity
    have h4 : 2 * Real.sinh η ^ 2 ≤ 2 * W * (1 - ν i) :=
      le_of_mul_le_mul_right (by nlinarith) h3
    linarith
  have htop : ∀ i, 1 - 2 * width η s ^ 2 / W ≤ ν i := by
    intro i
    have h1 := top_quadratic s hη.le (ext s (b i))
    rw [hform, hnorm, mul_one] at h1
    have h2 : 1 - ν i ≤ 2 * width η s ^ 2 / W := by rw [le_div_iff₀ hW]; linarith
    linarith
  -- the function `m` is orthogonal to the constants
  have horth : ∀ i, ν i = 1 → ⟪b i, res s (pos s)⟫_ℝ = 0 := by
    intro i hi
    have h1 := hgrad i
    rw [hi, sub_self, mul_zero] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun k hk =>
      mul_nonneg (up_nonneg s hη.le (mem_range.1 hk).le) (sq_nonneg _)).1 h1.symm
    have h3 : ∀ k ≤ s, ext s (b i) k = ext s (b i) 0 := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have h4 := (mul_eq_zero.1 (h2 k (mem_range.2 hk))).resolve_left (up_pos s hη hk).ne'
        rw [← ih (by omega)]
        have := pow_eq_zero_iff (two_ne_zero) |>.1 h4
        linarith
    rw [← res_ext s (b i), inner_res, sum_congr rfl fun k hk => by
      rw [h3 k (by have := mem_range.1 hk; omega)], ← mul_sum, sum_pos, mul_zero]
  have hiter : ∀ n : ℕ, res s ((step η s W)^[n] (pos s))
      = ((chanMap η s W) ^ n) (res s (pos s)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ← chanMap_res, ih, pow_succ']; rfl
  have hpow : ∀ (n : ℕ) i, ⟪b i, ((chanMap η s W) ^ n) (res s (pos s))⟫_ℝ
      = ν i ^ n * ⟪b i, res s (pos s)⟫_ℝ := by
    intro n i
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ← hT, hbν, real_inner_smul_left, ih]; ring
  have hs : (0 : ℝ) < s + 1 := by positivity
  have hP : ∀ i, ν i = 1 → ⟪b i, res s (pos s)⟫_ℝ ^ 2 / (s + 1) = 0 := fun i hi => by
    rw [horth i hi]; simp
  have hsplit : ∀ F : Fin (s + 1) → ℝ, (∀ i, ν i = 1 → F i = 0) →
      ∑ i : {i // ν i ≠ 1}, F i = ∑ i, F i := fun F hF => by
    rw [← Finset.sum_subtype (Finset.univ.filter fun i => ν i ≠ 1) (by simp) F]
    exact Finset.sum_filter_of_ne fun i _ h hi => h (hF i hi)
  refine ⟨{i // ν i ≠ 1}, inferInstance, fun i => ν i,
    fun i => ⟪b i, res s (pos s)⟫_ℝ ^ 2 / (s + 1), fun i => by positivity, ?_,
    fun i => (div_pos (pow_pos (Real.sinh_pos_iff.2 hη) 2) hW).trans_le (hgap i i.2),
    fun i => hgap i i.2, fun i => htop i, fun n => ?_⟩
  · rw [hsplit (fun i => ⟪b i, res s (pos s)⟫_ℝ ^ 2 / (s + 1)) hP, ← sum_div]
    have h1 := b.sum_sq_norm_inner_right (res s (pos s))
    have h2 := inner_res s (pos s) (pos s)
    rw [real_inner_self_eq_norm_sq] at h2
    simp only [Real.norm_eq_abs, sq_abs] at h1
    rw [h1, h2, sum_congr rfl fun k _ => (pow_two (pos s k)).symm, sum_pos_sq]
    field_simp
  · rw [hsplit (fun i => ⟪b i, res s (pos s)⟫_ℝ ^ 2 / (s + 1) * ν i ^ n)
      (fun i hi => by rw [hP i hi, zero_mul])]
    unfold moment
    rw [← inner_res, hiter, ← b.sum_inner_mul_inner, sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [hpow, real_inner_comm (b i) (res s (pos s))]
    ring

end Kpz.EasyAxis
