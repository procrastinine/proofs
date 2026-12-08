import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Chebyshev

/-!
# The absorbing tridiagonal chain of prop:absorption

Levels `0, …, t`; `p j l ≥ 0` with rows summing to one and `0` absorbing. Sector weights `π b l ≥ 0` evolve by `π (b+1) l = Σ_j π b j p j l`. The proof avoids
probability: with a supersolution `m` of the first-step equations
(`m 0 = 0`, `m j ≥ 1 + Σ_l p j l m l` for `j ≥ 1`) the potential `Φ_b = Σ_l m_l π_b(l)` drops by
at least the mass `μ_b = Σ_{l ≥ 1} π_b(l)` outside `0` (`pot_step`), and `μ` is non-increasing
(`mass_step`); hence `b μ_{a+b} ≤ M μ_a` with `M = max m`, and `μ` halves every `⌊2M⌋ + 1` steps
(`chain_decay`, and `decay_evolve` for the weights `evolve` started at `π₀`):
`μ_b ≤ 2 exp(-(log 2) b/(2M+1)) μ_0`. This is the Markov-inequality argument of the
manuscript. For a reversible tridiagonal chain (`p j l = 0` for `|j - l| ≥ 2`,
`w_j p_{j,j+1} = w_{j+1} p_{j+1,j}`) the expected hitting times
`m_j = Σ_{i ≤ j} Δ_i`, `Δ_i = Σ_{l ≥ i} w_l / (w_i p_{i,i-1})`, solve the first-step equations
(`hit_sol`).
-/

noncomputable section

open Finset

namespace Kpz.Rows.Finite

/-- An absorbing stochastic matrix on the levels `0, …, t`. -/
structure Chain (t : ℕ) where
  p : ℕ → ℕ → ℝ
  nonneg : ∀ j l, 0 ≤ p j l
  row : ∀ j ≤ t, ∑ l ∈ range (t + 1), p j l = 1
  absorb : ∀ l, 1 ≤ l → p 0 l = 0

namespace Chain

variable {t : ℕ} (C : Chain t)

/-- The mass outside the absorbing level. -/
def mass (π : ℕ → ℝ) (t : ℕ) : ℝ := ∑ l ∈ Icc 1 t, π l

lemma range_eq_insert_Icc (t : ℕ) : range (t + 1) = insert 0 (Icc 1 t) := by
  ext l; simp only [mem_range, mem_insert, mem_Icc]; omega

lemma sum_range_split (f : ℕ → ℝ) (t : ℕ) :
    ∑ l ∈ range (t + 1), f l = f 0 + ∑ l ∈ Icc 1 t, f l := by
  rw [range_eq_insert_Icc, sum_insert (by simp)]

lemma p00 : C.p 0 0 = 1 := by
  have h := C.row 0 (Nat.zero_le _)
  rw [sum_range_split, sum_eq_zero fun l hl => C.absorb l (mem_Icc.mp hl).1, add_zero] at h
  exact h

lemma mass_step (π π' : ℕ → ℝ) (hπ : ∀ l, 0 ≤ π l)
    (hπ' : ∀ l ≤ t, π' l = ∑ j ∈ range (t + 1), π j * C.p j l) :
    mass π' t ≤ mass π t := by
  unfold mass
  rw [sum_congr rfl fun l hl => hπ' l (mem_Icc.mp hl).2, sum_comm]
  rw [sum_range_split]
  have h0 : ∑ l ∈ Icc 1 t, π 0 * C.p 0 l = 0 :=
    sum_eq_zero fun l hl => by rw [C.absorb l (mem_Icc.mp hl).1, mul_zero]
  rw [h0, zero_add]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sum]
  have hrow := C.row j (mem_Icc.mp hj).2
  rw [sum_range_split] at hrow
  have : ∑ l ∈ Icc 1 t, C.p j l ≤ 1 := by linarith [C.nonneg j 0]
  calc π j * ∑ l ∈ Icc 1 t, C.p j l ≤ π j * 1 := mul_le_mul_of_nonneg_left this (hπ j)
    _ = π j := mul_one _

/-- The potential drops by the mass outside `0`. -/
lemma pot_step (m : ℕ → ℝ) (hm0 : m 0 = 0)
    (hsup : ∀ j, 1 ≤ j → j ≤ t → 1 + ∑ l ∈ range (t + 1), C.p j l * m l ≤ m j)
    (π π' : ℕ → ℝ) (hπ : ∀ l, 0 ≤ π l)
    (hπ' : ∀ l ≤ t, π' l = ∑ j ∈ range (t + 1), π j * C.p j l) :
    ∑ l ∈ range (t + 1), m l * π' l ≤ ∑ l ∈ range (t + 1), m l * π l - mass π t := by
  have e : ∑ l ∈ range (t + 1), m l * π' l
      = ∑ j ∈ range (t + 1), π j * ∑ l ∈ range (t + 1), C.p j l * m l := by
    rw [sum_congr rfl fun l hl => by rw [hπ' l (by simpa [Nat.lt_succ_iff] using hl)]]
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
  rw [e, sum_range_split, sum_range_split (fun l => m l * π l), hm0, zero_mul, zero_add]
  have h0 : ∑ l ∈ range (t + 1), C.p 0 l * m l = 0 := by
    rw [sum_range_split, hm0, mul_zero, zero_add]
    exact sum_eq_zero fun l hl => by rw [C.absorb l (mem_Icc.mp hl).1, zero_mul]
  rw [h0, mul_zero, zero_add]
  unfold mass
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j hj => ?_
  have h := hsup j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  have := hπ j
  nlinarith

/-- **Decay of the mass outside `0`.** -/
theorem chain_decay (m : ℕ → ℝ) (hm0 : m 0 = 0)
    (hsup : ∀ j, 1 ≤ j → j ≤ t → 1 + ∑ l ∈ range (t + 1), C.p j l * m l ≤ m j)
    {M : ℝ} (hm : ∀ l ≤ t, 0 ≤ m l ∧ m l ≤ M)
    (π : ℕ → ℕ → ℝ) (hπ : ∀ b l, 0 ≤ π b l)
    (hstep : ∀ b, ∀ l ≤ t, π (b + 1) l = ∑ j ∈ range (t + 1), π b j * C.p j l) (b : ℕ) :
    mass (π b) t ≤ 2 * Real.exp (-(Real.log 2) * b / (2 * M + 1)) * mass (π 0) t := by
  have hM0 : 0 ≤ M := (hm 0 (Nat.zero_le _)).1.trans (hm 0 (Nat.zero_le _)).2
  -- monotonicity
  have hmono : ∀ a k : ℕ, mass (π (a + k)) t ≤ mass (π a) t := by
    intro a k
    induction k with
    | zero => rfl
    | succ k ih => exact (mass_step C _ _ (hπ _) (hstep (a + k))).trans ih
  have hmass0 : ∀ a : ℕ, 0 ≤ mass (π a) t := fun a => sum_nonneg fun l _ => hπ a l
  -- the potential
  set Φ := fun a : ℕ => ∑ l ∈ range (t + 1), m l * π a l with hΦ
  have hΦ0 : ∀ a : ℕ, 0 ≤ Φ a := fun a => sum_nonneg fun l hl =>
    mul_nonneg (hm l (by simpa [Nat.lt_succ_iff] using hl)).1 (hπ a l)
  have hΦle : ∀ a : ℕ, Φ a ≤ M * mass (π a) t := by
    intro a
    simp only [hΦ]
    rw [sum_range_split, hm0, zero_mul, zero_add, mass, mul_sum]
    exact sum_le_sum fun l hl => mul_le_mul_of_nonneg_right (hm l (mem_Icc.mp hl).2).2 (hπ a l)
  have hdrop : ∀ a k : ℕ, Φ (a + k) + ∑ i ∈ range k, mass (π (a + i)) t ≤ Φ a := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have := pot_step C m hm0 hsup (π (a + k)) (π (a + k + 1)) (hπ _) (hstep _)
      simp only [hΦ] at ih ⊢
      rw [← add_assoc a k 1] at *
      linarith
  have hkey : ∀ a k : ℕ, (k : ℝ) * mass (π (a + k)) t ≤ M * mass (π a) t := by
    intro a k
    have h1 : (k : ℝ) * mass (π (a + k)) t ≤ ∑ i ∈ range k, mass (π (a + i)) t := by
      have : ∑ i ∈ range k, mass (π (a + k)) t ≤ ∑ i ∈ range k, mass (π (a + i)) t :=
        sum_le_sum fun i hi => by
          have := hmono (a + i) (k - i)
          rwa [show a + i + (k - i) = a + k by have := mem_range.mp hi; omega] at this
      simpa using this
    linarith [hdrop a k, hΦ0 (a + k), hΦle a]
  -- halving every `B` steps
  set B : ℕ := ⌊2 * M⌋₊ + 1 with hB
  have hB1 : (2 * M : ℝ) < B := by rw [hB]; push_cast; exact Nat.lt_floor_add_one _
  have hB2 : (B : ℝ) ≤ 2 * M + 1 := by
    rw [hB]; push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * M)]
  have hBpos : (0 : ℝ) < B := by positivity
  have hhalf : ∀ a : ℕ, mass (π (a + B)) t ≤ (1 / 2) * mass (π a) t := by
    intro a
    have h := hkey a B
    have h2 : M * mass (π a) t ≤ (B / 2) * mass (π a) t :=
      mul_le_mul_of_nonneg_right (by linarith) (hmass0 a)
    have : (B : ℝ) * mass (π (a + B)) t ≤ (B : ℝ) * ((1 / 2) * mass (π a) t) := by linarith
    exact le_of_mul_le_mul_left this hBpos
  have hiter : ∀ k : ℕ, mass (π (k * B)) t ≤ (1 / 2) ^ k * mass (π 0) t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, pow_succ]
      calc mass (π (k * B + B)) t ≤ (1 / 2) * mass (π (k * B)) t := hhalf _
        _ ≤ (1 / 2) * ((1 / 2) ^ k * mass (π 0) t) := by gcongr
        _ = _ := by ring
  -- conclusion
  set k := b / B with hk
  have hkb : k * B ≤ b := Nat.div_mul_le_self b B
  have h1 : mass (π b) t ≤ (1 / 2) ^ k * mass (π 0) t := by
    have := hmono (k * B) (b - k * B)
    rw [show k * B + (b - k * B) = b by omega] at this
    exact this.trans (hiter k)
  have hk' : (b : ℝ) / (2 * M + 1) - 1 ≤ k := by
    have hlt : b < (k + 1) * B := by
      rw [hk, mul_comm]; exact Nat.lt_mul_div_succ b (by omega)
    have : (b : ℝ) < (k + 1) * B := by exact_mod_cast hlt
    have h2M : (0 : ℝ) < 2 * M + 1 := by positivity
    rw [div_sub_one h2M.ne', div_le_iff₀ h2M]
    nlinarith
  have hpow : ((1 : ℝ) / 2) ^ k = Real.exp (-(Real.log 2) * k) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.log_div one_ne_zero
      two_ne_zero, Real.log_one]
    ring_nf
  rw [hpow] at h1
  have hexp : Real.exp (-(Real.log 2) * k) ≤ 2 * Real.exp (-(Real.log 2) * b / (2 * M + 1)) := by
    have hl : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    rw [show (2 : ℝ) = Real.exp (Real.log 2) by rw [Real.exp_log (by norm_num)], ← Real.exp_add]
    rw [Real.exp_log (by norm_num)]
    apply Real.exp_le_exp.mpr
    have : -(Real.log 2) * k ≤ -(Real.log 2) * ((b : ℝ) / (2 * M + 1) - 1) :=
      by nlinarith
    linarith [show -(Real.log 2) * ((b : ℝ) / (2 * M + 1) - 1)
      = Real.log 2 + -(Real.log 2) * b / (2 * M + 1) by ring]
  calc mass (π b) t ≤ Real.exp (-(Real.log 2) * k) * mass (π 0) t := h1
    _ ≤ (2 * Real.exp (-(Real.log 2) * b / (2 * M + 1))) * mass (π 0) t :=
        mul_le_mul_of_nonneg_right hexp (hmass0 0)

/-- The weights evolved by the chain from `π₀`: `π_{b+1}(l) = Σ_j π_b(j) p_{jl}`. -/
def evolve (π₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => π₀
  | b + 1 => fun l => ∑ j ∈ range (t + 1), evolve π₀ b j * C.p j l

lemma evolve_nonneg {π₀ : ℕ → ℝ} (h : ∀ l, 0 ≤ π₀ l) : ∀ b l, 0 ≤ C.evolve π₀ b l
  | 0, l => h l
  | b + 1, l => sum_nonneg fun j _ => mul_nonneg (evolve_nonneg h b j) (C.nonneg j l)

/-- `chain_decay` for the evolved weights. -/
theorem decay_evolve (m : ℕ → ℝ) (hm0 : m 0 = 0)
    (hsup : ∀ j, 1 ≤ j → j ≤ t → 1 + ∑ l ∈ range (t + 1), C.p j l * m l ≤ m j)
    {M : ℝ} (hm : ∀ l ≤ t, 0 ≤ m l ∧ m l ≤ M) {π₀ : ℕ → ℝ} (hπ₀ : ∀ l, 0 ≤ π₀ l) (b : ℕ) :
    mass (C.evolve π₀ b) t ≤ 2 * Real.exp (-(Real.log 2) * b / (2 * M + 1)) * mass π₀ t :=
  C.chain_decay m hm0 hsup hm (C.evolve π₀) (C.evolve_nonneg hπ₀) (fun _ _ _ => rfl) b

/-! ### Expected hitting times of a reversible tridiagonal chain -/

/-- `Δ_i = Σ_{l=i}^t w_l / (w_i p_{i,i-1})`. -/
def hitΔ (w : ℕ → ℝ) (i : ℕ) : ℝ := (∑ l ∈ Icc i t, w l) / (w i * C.p i (i - 1))

/-- `m_j = Σ_{i=1}^j Δ_i`. -/
def hitm (w : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Icc 1 j, C.hitΔ w i

lemma hitm_succ (w : ℕ → ℝ) (j : ℕ) : C.hitm w (j + 1) = C.hitm w j + C.hitΔ w (j + 1) := by
  unfold hitm
  exact Finset.sum_Icc_succ_top (by omega) _

/-- The first-step equations hold with equality. -/
theorem hit_sol (htri : ∀ j l, l + 2 ≤ j ∨ j + 2 ≤ l → C.p j l = 0)
    (w : ℕ → ℝ) (hw : ∀ j, 1 ≤ j → j ≤ t → 0 < w j)
    (hdb : ∀ j, 1 ≤ j → j < t → w j * C.p j (j + 1) = w (j + 1) * C.p (j + 1) j)
    (hdn : ∀ j, 1 ≤ j → j ≤ t → 0 < C.p j (j - 1)) (j : ℕ) (hj1 : 1 ≤ j) (hjt : j ≤ t) :
    1 + ∑ l ∈ range (t + 1), C.p j l * C.hitm w l = C.hitm w j := by
  have hS : ∀ i, 1 ≤ i → i ≤ t → C.p i (i - 1) * C.hitΔ w i = (∑ l ∈ Icc i t, w l) / w i := by
    intro i hi1 hit
    unfold hitΔ
    have := hw i hi1 hit; have := hdn i hi1 hit
    field_simp <;> ring
  -- the row sum and the tridiagonal sum
  have hloc : ∀ f : ℕ → ℝ, ∑ l ∈ range (t + 1), C.p j l * f l
      = C.p j (j - 1) * f (j - 1) + C.p j j * f j
        + (if j < t then C.p j (j + 1) * f (j + 1) else 0) := by
    intro f
    have hsub : (if j < t then ({j - 1, j, j + 1} : Finset ℕ) else {j - 1, j}) ⊆ range (t + 1) := by
      split_ifs with h
      · intro l hl; simp only [mem_insert, mem_singleton] at hl; simp only [mem_range]; omega
      · intro l hl; simp only [mem_insert, mem_singleton] at hl; simp only [mem_range]; omega
    rw [← sum_subset hsub]
    · split_ifs with h
      · rw [sum_insert (by simp; omega), sum_insert (by simp), sum_singleton]; ring
      · rw [sum_insert (by simp; omega), sum_singleton]; ring
    · intro l hl hl'
      have : l + 2 ≤ j ∨ j + 2 ≤ l := by
        split_ifs at hl' with h
        · simp only [mem_insert, mem_singleton, not_or] at hl'; simp only [mem_range] at hl; omega
        · simp only [mem_insert, mem_singleton, not_or] at hl'; simp only [mem_range] at hl; omega
      rw [htri j l this, zero_mul]
  have hrow := C.row j hjt
  have hrow' := hloc (fun _ => 1)
  simp only [mul_one] at hrow'
  rw [hrow] at hrow'
  rw [hloc]
  have hmj : C.hitm w j = C.hitm w (j - 1) + C.hitΔ w j := by
    have := C.hitm_succ w (j - 1)
    rwa [show j - 1 + 1 = j by omega] at this
  have hwj := hw j hj1 hjt
  split_ifs with h
  · have hmj1 := C.hitm_succ w j
    have hdb' := hdb j hj1 h
    have hS1 := hS (j + 1) (by omega) (by omega)
    have hS0 := hS j hj1 hjt
    have hIcc : ∑ l ∈ Icc j t, w l = w j + ∑ l ∈ Icc (j + 1) t, w l := by
      rw [← Finset.insert_Icc_succ_left_eq_Icc (by omega), sum_insert (by simp), Order.succ_eq_add_one]
    have hwj1 := hw (j + 1) (by omega) (by omega)
    have hdn1 := hdn (j + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hS1 hdn1
    -- `p_{j,j+1} Δ_{j+1} = (Σ_{l > j} w_l) / w_j`
    have hup : C.p j (j + 1) * C.hitΔ w (j + 1) = (∑ l ∈ Icc (j + 1) t, w l) / w j := by
      have e1 : C.p j (j + 1) = w (j + 1) * C.p (j + 1) j / w j := by
        field_simp; linarith
      rw [e1]
      calc w (j + 1) * C.p (j + 1) j / w j * C.hitΔ w (j + 1)
          = w (j + 1) / w j * (C.p (j + 1) j * C.hitΔ w (j + 1)) := by ring
        _ = _ := by rw [hS1]; field_simp <;> ring
    have : C.p j (j - 1) * C.hitΔ w j - C.p j (j + 1) * C.hitΔ w (j + 1) = 1 := by
      rw [hS0, hup, hIcc]; field_simp <;> ring
    rw [if_pos h] at hrow'
    linear_combination (-C.p j (j - 1)) * hmj + C.p j (j + 1) * hmj1 - C.hitm w j * hrow' - this
  · have hjt' : j = t := by omega
    have hS0 := hS j hj1 hjt
    have hIcc : ∑ l ∈ Icc j t, w l = w j := by rw [hjt', Finset.Icc_self, sum_singleton]
    rw [hIcc, div_self hwj.ne'] at hS0
    rw [if_neg h] at hrow'
    linear_combination (-C.p j (j - 1)) * hmj - C.hitm w j * hrow' - hS0

lemma hitm_nonneg (w : ℕ → ℝ) (hw : ∀ j, 1 ≤ j → j ≤ t → 0 < w j)
    (hdn : ∀ j, 1 ≤ j → j ≤ t → 0 < C.p j (j - 1)) (j : ℕ) (hjt : j ≤ t) :
    0 ≤ C.hitm w j := by
  unfold hitm hitΔ
  refine sum_nonneg fun i hi => ?_
  have hi1 := (mem_Icc.mp hi).1; have hit := (mem_Icc.mp hi).2
  have := hw i hi1 (by omega); have := hdn i hi1 (by omega)
  refine div_nonneg (sum_nonneg fun l hl => (hw l ?_ ?_).le) (by positivity)
  · exact le_trans hi1 (mem_Icc.mp hl).1
  · exact (mem_Icc.mp hl).2

lemma hitm_le (w : ℕ → ℝ) (hw : ∀ j, 1 ≤ j → j ≤ t → 0 < w j)
    (hdn : ∀ j, 1 ≤ j → j ≤ t → 0 < C.p j (j - 1)) (j : ℕ) (hjt : j ≤ t) :
    C.hitm w j ≤ C.hitm w t := by
  unfold hitm
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hjt) fun i hi _ => ?_
  have hi1 := (mem_Icc.mp hi).1; have hit := (mem_Icc.mp hi).2
  unfold hitΔ
  have := hw i hi1 hit; have := hdn i hi1 hit
  refine div_nonneg (sum_nonneg fun l hl => (hw l ?_ ?_).le) (by positivity)
  · exact le_trans hi1 (mem_Icc.mp hl).1
  · exact (mem_Icc.mp hl).2

/-- **Absorption for a reversible tridiagonal chain**: `μ_b ≤ 2 exp(-(log 2) b/(2 m_t + 1)) μ_0`. -/
theorem chain_absorb (htri : ∀ j l, l + 2 ≤ j ∨ j + 2 ≤ l → C.p j l = 0)
    (w : ℕ → ℝ) (hw : ∀ j, 1 ≤ j → j ≤ t → 0 < w j)
    (hdb : ∀ j, 1 ≤ j → j < t → w j * C.p j (j + 1) = w (j + 1) * C.p (j + 1) j)
    (hdn : ∀ j, 1 ≤ j → j ≤ t → 0 < C.p j (j - 1))
    (π : ℕ → ℕ → ℝ) (hπ : ∀ b l, 0 ≤ π b l)
    (hstep : ∀ b, ∀ l ≤ t, π (b + 1) l = ∑ j ∈ range (t + 1), π b j * C.p j l) (b : ℕ) :
    mass (π b) t
      ≤ 2 * Real.exp (-(Real.log 2) * b / (2 * C.hitm w t + 1)) * mass (π 0) t := by
  refine C.chain_decay (C.hitm w) (by simp [hitm]) (fun j hj1 hjt => (C.hit_sol htri w hw hdb hdn j
    hj1 hjt).le) (fun l hl => ⟨C.hitm_nonneg w hw hdn l hl, C.hitm_le w hw hdn l hl⟩) π hπ hstep b

end Chain

end Kpz.Rows.Finite
