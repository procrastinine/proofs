import Kpz.Singlet.Evolve

/-! A Lieb--Robinson comparison in the Hilbert--Schmidt norm.

Let `h 0, h 1, …` be Hermitian matrices such that `h k` and `h l` commute for `|k - l| ≥ 2`, and
let `A` commute with `h k` for `k ≥ 1`. If every commutator `[h k, ·]` has norm at most `κ` on the
Hilbert--Schmidt space, then the evolutions of `A` under the partial sums `h 0 + ⋯ + h (m-1)`
and `h 0 + ⋯ + h (M-1)` differ by at most `‖A‖ e^{4κ|t|} 4^{-m}`. This replaces the bounds of
Nachtergaele and Sims cited in the manuscript (sec:singlet, eq:singlet-LR) by a direct
argument for nearest-neighbour chains: an iterated Duhamel estimate. -/

noncomputable section
open Matrix
open scoped Matrix.Norms.Frobenius

namespace Kpz.Singlet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- If `P` is Hermitian and `P² = c P` with `c > 0`, then left multiplication by `P` has norm at
most `c` on the Hilbert--Schmidt space. -/
theorem norm_mul_le_of_sq {P : Matrix ι ι ℂ} (hP : Pᴴ = P) {c : ℝ} (hc : 0 ≤ c)
    (hPP : P * P = (c : ℂ) • P) (Y : Matrix ι ι ℂ) : ‖P * Y‖ ≤ c * ‖Y‖ := by
  set r : ℝ := (trace (Yᴴ * P * Y)).re with hr
  have h1 : hs (P * Y) = c * r := by
    unfold hs
    rw [Matrix.conjTranspose_mul, hP,
      show Yᴴ * P * (P * Y) = Yᴴ * (P * P) * Y by simp only [Matrix.mul_assoc], hPP]
    simp [hr]
  have h2 : hs (((c : ℂ) • (1 : Matrix ι ι ℂ) - P) * Y) = c ^ 2 * hs Y - c * r := by
    unfold hs
    have e1 : ((c : ℂ) • (1 : Matrix ι ι ℂ) - P)ᴴ = (c : ℂ) • (1 : Matrix ι ι ℂ) - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hP]; simp
    have e2 : ((c : ℂ) • (1 : Matrix ι ι ℂ) - P) * ((c : ℂ) • (1 : Matrix ι ι ℂ) - P) =
        ((c : ℂ) ^ 2) • (1 : Matrix ι ι ℂ) - (c : ℂ) • P := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, hPP]
      rw [pow_two]; module
    rw [Matrix.conjTranspose_mul, e1,
      show Yᴴ * ((c : ℂ) • (1 : Matrix ι ι ℂ) - P) * (((c : ℂ) • (1 : Matrix ι ι ℂ) - P) * Y) =
        Yᴴ * ((((c : ℂ) • (1 : Matrix ι ι ℂ) - P)) * ((c : ℂ) • (1 : Matrix ι ι ℂ) - P)) * Y by
        simp only [Matrix.mul_assoc], e2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, smul_eq_mul, hr]
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  have h3 := hs_nonneg (((c : ℂ) • (1 : Matrix ι ι ℂ) - P) * Y)
  rw [h2] at h3
  have h4 : hs (P * Y) ≤ (c * ‖Y‖) ^ 2 := by
    rw [h1, mul_pow, frobenius_sq]; linarith
  rw [frobenius_eq_sqrt (P * Y)]
  calc √(hs (P * Y)) ≤ √((c * ‖Y‖) ^ 2) := Real.sqrt_le_sqrt h4
    _ = c * ‖Y‖ := Real.sqrt_sq (by positivity)

theorem norm_mul_le_of_sq' {P : Matrix ι ι ℂ} (hP : Pᴴ = P) {c : ℝ} (hc : 0 ≤ c)
    (hPP : P * P = (c : ℂ) • P) (Y : Matrix ι ι ℂ) : ‖Y * P‖ ≤ c * ‖Y‖ := by
  rw [← Matrix.frobenius_norm_conjTranspose (Y * P), Matrix.conjTranspose_mul, hP,
    ← Matrix.frobenius_norm_conjTranspose Y]
  exact norm_mul_le_of_sq hP hc hPP _

theorem norm_commutator_le_of_sq {P : Matrix ι ι ℂ} (hP : Pᴴ = P) {c : ℝ} (hc : 0 ≤ c)
    (hPP : P * P = (c : ℂ) • P) (Y : Matrix ι ι ℂ) : ‖P * Y - Y * P‖ ≤ 2 * c * ‖Y‖ := by
  calc ‖P * Y - Y * P‖ ≤ ‖P * Y‖ + ‖Y * P‖ := norm_sub_le _ _
    _ ≤ c * ‖Y‖ + c * ‖Y‖ := add_le_add (norm_mul_le_of_sq hP hc hPP Y)
        (norm_mul_le_of_sq' hP hc hPP Y)
    _ = 2 * c * ‖Y‖ := by ring

section LR

variable (h : ℕ → Matrix ι ι ℂ)

/-- The sum of the first `m` terms of the interaction. -/
def partialH (m : ℕ) : Matrix ι ι ℂ := ∑ k ∈ Finset.range m, h k

omit [Fintype ι] [DecidableEq ι] in
theorem partialH_succ (m : ℕ) : partialH h (m + 1) = partialH h m + h m :=
  Finset.sum_range_succ _ _

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem partialH_zero : partialH h 0 = 0 := by simp [partialH]

variable {h}

omit [Fintype ι] [DecidableEq ι] in
theorem partialH_conjTranspose (hh : ∀ k, (h k)ᴴ = h k) (m : ℕ) :
    (partialH h m)ᴴ = partialH h m := by
  unfold partialH
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun k _ => hh k

theorem commute_evo_partialH (hcomm : ∀ k l, k + 2 ≤ l → Commute (h k) (h l))
    {A : Matrix ι ι ℂ} (hA : ∀ k, 1 ≤ k → Commute (h k) A) {m l : ℕ} (hl : m + 1 ≤ l) (u : ℝ) :
    Commute (h l) (evo (partialH h m) u A) := by
  have h1 : Commute (partialH h m) (h l) := by
    unfold partialH
    exact Commute.sum_left _ _ _ fun k hk => hcomm k l (by have := Finset.mem_range.1 hk; omega)
  have h2 : ∀ s : ℝ, Commute (h l) (expI (partialH h m) s) := fun s => (commute_expI h1 s).symm
  unfold evo
  exact ((h2 u).mul_right (hA l (by omega))).mul_right (h2 (-u))

/-- One Duhamel step: a bound on `[h m, τ^{(m)}_u(A)]` on `[0,t]` gives a bound on the difference
of the evolutions with and without `h m`. -/
theorem lr_integrate (hh : ∀ k, (h k)ᴴ = h k) (A : Matrix ι ι ℂ) {κ : ℝ} (m : ℕ) {t : ℝ}
    (ht : 0 ≤ t)
    (hG : ∀ u, 0 ≤ u → ‖h m * evo (partialH h m) u A - evo (partialH h m) u A * h m‖ ≤
      κ * ‖A‖ * (κ * u) ^ m / m.factorial) :
    ‖evo (partialH h (m + 1)) t A - evo (partialH h m) t A‖ ≤
      ‖A‖ * (κ * t) ^ (m + 1) / (m + 1).factorial := by
  set H₀ := partialH h m with hH₀
  set H₁ := partialH h (m + 1) with hH₁
  have hH₁h : H₁ᴴ = H₁ := partialH_conjTranspose hh _
  have hsucc : H₁ = H₀ + h m := partialH_succ h m
  let Y : ℝ → Matrix ι ι ℂ := fun s => evo H₀ (t - s) A
  have hY : ∀ s, HasDerivAt Y (-(Complex.I • (H₀ * Y s - Y s * H₀))) s := by
    intro s
    have h1 := (hasDerivAt_evo H₀ A (t - s)).scomp s ((hasDerivAt_id s).const_sub t)
    rw [evo_commutator] at h1
    refine h1.congr_deriv ?_
    simp [Y]
  let F : ℝ → Matrix ι ι ℂ := fun s => evo H₁ s (Y s)
  have hF : ∀ s, HasDerivAt F (evo H₁ s (Complex.I • (h m * Y s - Y s * h m))) s := by
    intro s
    refine (hasDerivAt_evo_comp H₁ (hY s)).congr_deriv ?_
    rw [← evo_add, hsucc]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_add, smul_sub, smul_add]
    abel
  let f : ℝ → Matrix ι ι ℂ := fun s => F s - F 0
  have hf : ∀ s, HasDerivAt f (evo H₁ s (Complex.I • (h m * Y s - Y s * h m))) s :=
    fun s => (hF s).sub_const _
  let c : ℝ := ‖A‖ * κ ^ (m + 1) / (m + 1).factorial
  let B : ℝ → ℝ := fun s => c * (t ^ (m + 1) - (t - s) ^ (m + 1))
  have hB : ∀ s, HasDerivAt B (‖A‖ * κ ^ (m + 1) * (t - s) ^ m / m.factorial) s := by
    intro s
    have h1 := (((hasDerivAt_id s).const_sub t).pow (m + 1)).const_sub (t ^ (m + 1))
    have h2 := h1.const_mul c
    refine h2.congr_deriv ?_
    simp only [c, id, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) t,
      ‖evo H₁ s (Complex.I • (h m * Y s - Y s * h m))‖ ≤
        ‖A‖ * κ ^ (m + 1) * (t - s) ^ m / m.factorial := by
    intro s hs
    rw [norm_evo hH₁h, norm_I_smul]
    have := hG (t - s) (by linarith [hs.2])
    calc ‖h m * Y s - Y s * h m‖ ≤ κ * ‖A‖ * (κ * (t - s)) ^ m / m.factorial := this
      _ = ‖A‖ * κ ^ (m + 1) * (t - s) ^ m / m.factorial := by rw [mul_pow, pow_succ]; ring
  have hcont : ContinuousOn f (Set.Icc 0 t) :=
    fun s _ => (hf s).continuousAt.continuousWithinAt
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f)
    (f' := fun s => evo H₁ s (Complex.I • (h m * Y s - Y s * h m))) (a := 0) (b := t)
    (B := B) (B' := fun s => ‖A‖ * κ ^ (m + 1) * (t - s) ^ m / m.factorial) hcont
    (fun s _ => (hf s).hasDerivWithinAt) (by simp [f, B]) hB hbound
    (Set.right_mem_Icc.2 ht)
  have e1 : f t = evo (partialH h (m + 1)) t A - evo (partialH h m) t A := by
    simp [f, F, Y, ← hH₀, ← hH₁]
  have e2 : B t = ‖A‖ * (κ * t) ^ (m + 1) / (m + 1).factorial := by
    simp only [B, c, sub_self]
    rw [zero_pow (by omega), sub_zero, mul_pow]; ring
  rw [e1, e2] at key
  exact key

/-- The iterated Duhamel estimate for nonnegative times. -/
theorem lr_step (hh : ∀ k, (h k)ᴴ = h k) (hcomm : ∀ k l, k + 2 ≤ l → Commute (h k) (h l))
    {A : Matrix ι ι ℂ} (hA : ∀ k, 1 ≤ k → Commute (h k) A) {κ : ℝ} (hκ : 0 ≤ κ)
    (hb : ∀ k Y, ‖h k * Y - Y * h k‖ ≤ κ * ‖Y‖) (m : ℕ) :
    (∀ u, 0 ≤ u → ‖h m * evo (partialH h m) u A - evo (partialH h m) u A * h m‖ ≤
      κ * ‖A‖ * (κ * u) ^ m / m.factorial) ∧
    (∀ u, 0 ≤ u → ‖evo (partialH h (m + 1)) u A - evo (partialH h m) u A‖ ≤
      ‖A‖ * (κ * u) ^ (m + 1) / (m + 1).factorial) := by
  induction m with
  | zero =>
    have hG : ∀ u, 0 ≤ u → ‖h 0 * evo (partialH h 0) u A - evo (partialH h 0) u A * h 0‖ ≤
        κ * ‖A‖ * (κ * u) ^ 0 / (0 : ℕ).factorial := by
      intro u _
      simpa using hb 0 A
    exact ⟨hG, fun u hu => lr_integrate hh A 0 hu hG⟩
  | succ m ih =>
    have hG : ∀ u, 0 ≤ u →
        ‖h (m + 1) * evo (partialH h (m + 1)) u A - evo (partialH h (m + 1)) u A * h (m + 1)‖ ≤
        κ * ‖A‖ * (κ * u) ^ (m + 1) / (m + 1).factorial := by
      intro u hu
      have hc := commute_evo_partialH hcomm hA (le_refl (m + 1)) u
      have e : h (m + 1) * evo (partialH h (m + 1)) u A - evo (partialH h (m + 1)) u A * h (m + 1) =
          h (m + 1) * (evo (partialH h (m + 1)) u A - evo (partialH h m) u A) -
            (evo (partialH h (m + 1)) u A - evo (partialH h m) u A) * h (m + 1) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hc.eq]; abel
      rw [e]
      calc _ ≤ κ * ‖evo (partialH h (m + 1)) u A - evo (partialH h m) u A‖ := hb _ _
        _ ≤ κ * (‖A‖ * (κ * u) ^ (m + 1) / (m + 1).factorial) :=
            mul_le_mul_of_nonneg_left (ih.2 u hu) hκ
        _ = _ := by ring
    exact ⟨hG, fun u hu => lr_integrate hh A (m + 1) hu hG⟩

/-- The difference of the evolutions with and without the term `h m`, for all times. -/
theorem lr_diff (hh : ∀ k, (h k)ᴴ = h k) (hcomm : ∀ k l, k + 2 ≤ l → Commute (h k) (h l))
    {A : Matrix ι ι ℂ} (hA : ∀ k, 1 ≤ k → Commute (h k) A) {κ : ℝ} (hκ : 0 ≤ κ)
    (hb : ∀ k Y, ‖h k * Y - Y * h k‖ ≤ κ * ‖Y‖) (m : ℕ) (t : ℝ) :
    ‖evo (partialH h (m + 1)) t A - evo (partialH h m) t A‖ ≤
      ‖A‖ * (κ * |t|) ^ (m + 1) / (m + 1).factorial := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact (lr_step hh hcomm hA hκ hb m).2 t ht
  · rw [abs_of_nonpos ht]
    have hneg : ∀ m, partialH (fun k => -h k) m = -partialH h m := by
      intro m; simp [partialH]
    have hb' : ∀ k Y, ‖(fun k => -h k) k * Y - Y * (fun k => -h k) k‖ ≤ κ * ‖Y‖ := by
      intro k Y
      have e : -h k * Y - Y * -h k = -(h k * Y - Y * h k) := by
        rw [Matrix.neg_mul, Matrix.mul_neg]; abel
      simp only [e, norm_neg]
      exact hb k Y
    have key := (lr_step (h := fun k => -h k) (fun k => by simp [hh k])
      (fun k l hkl => (hcomm k l hkl).neg_left.neg_right) (fun k hk => (hA k hk).neg_left) hκ
      hb' m).2 (-t) (by linarith)
    rw [hneg, hneg, evo_neg_matrix, evo_neg_matrix, neg_neg] at key
    exact key

/-- **Lieb--Robinson comparison.** The evolutions of `A` under the first `m` and the first `M`
terms of the interaction differ by at most `‖A‖ e^{4κ|t|} 4^{-m}` in Hilbert--Schmidt norm. -/
theorem lieb_robinson (hh : ∀ k, (h k)ᴴ = h k) (hcomm : ∀ k l, k + 2 ≤ l → Commute (h k) (h l))
    {A : Matrix ι ι ℂ} (hA : ∀ k, 1 ≤ k → Commute (h k) A) {κ : ℝ} (hκ : 0 ≤ κ)
    (hb : ∀ k Y, ‖h k * Y - Y * h k‖ ≤ κ * ‖Y‖) {m M : ℕ} (hmM : m ≤ M) (t : ℝ) :
    ‖evo (partialH h M) t A - evo (partialH h m) t A‖ ≤
      ‖A‖ * Real.exp (4 * κ * |t|) / 4 ^ m := by
  have hterm : ∀ k : ℕ, ‖A‖ * (κ * |t|) ^ (k + 1) / (k + 1).factorial ≤
      ‖A‖ * Real.exp (4 * κ * |t|) / 4 ^ (k + 1) := by
    intro k
    have h1 := Real.pow_div_factorial_le_exp (4 * κ * |t|) (by positivity) (k + 1)
    have h2 : (κ * |t|) ^ (k + 1) / (k + 1).factorial ≤ Real.exp (4 * κ * |t|) / 4 ^ (k + 1) := by
      rw [le_div_iff₀ (by positivity)]
      calc (κ * |t|) ^ (k + 1) / (k + 1).factorial * 4 ^ (k + 1)
          = (4 * κ * |t|) ^ (k + 1) / (k + 1).factorial := by
            rw [show 4 * κ * |t| = (κ * |t|) * 4 by ring, mul_pow]; ring
        _ ≤ _ := h1
    calc ‖A‖ * (κ * |t|) ^ (k + 1) / (k + 1).factorial
        = ‖A‖ * ((κ * |t|) ^ (k + 1) / (k + 1).factorial) := by ring
      _ ≤ ‖A‖ * (Real.exp (4 * κ * |t|) / 4 ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = _ := by ring
  have key : ∀ M, m ≤ M → ‖evo (partialH h M) t A - evo (partialH h m) t A‖ ≤
      ‖A‖ * Real.exp (4 * κ * |t|) * (1 / 4 ^ m - 1 / 4 ^ M) / 3 := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      calc ‖evo (partialH h (M + 1)) t A - evo (partialH h m) t A‖
          ≤ ‖evo (partialH h (M + 1)) t A - evo (partialH h M) t A‖ +
            ‖evo (partialH h M) t A - evo (partialH h m) t A‖ := by
              rw [← sub_add_sub_cancel]; exact norm_add_le _ _
        _ ≤ ‖A‖ * Real.exp (4 * κ * |t|) / 4 ^ (M + 1) +
            ‖A‖ * Real.exp (4 * κ * |t|) * (1 / 4 ^ m - 1 / 4 ^ M) / 3 :=
              add_le_add ((lr_diff hh hcomm hA hκ hb M t).trans (hterm M)) ih
        _ = _ := by rw [pow_succ]; field_simp; ring
  have hpos : 0 ≤ ‖A‖ * Real.exp (4 * κ * |t|) := by positivity
  have h1 : (0 : ℝ) ≤ 1 / 4 ^ M := by positivity
  have h2 : (0 : ℝ) ≤ 1 / 4 ^ m := by positivity
  calc _ ≤ ‖A‖ * Real.exp (4 * κ * |t|) * (1 / 4 ^ m - 1 / 4 ^ M) / 3 := key M hmM
    _ = (‖A‖ * Real.exp (4 * κ * |t|)) * ((1 / 4 ^ m - 1 / 4 ^ M) / 3) := by ring
    _ ≤ (‖A‖ * Real.exp (4 * κ * |t|)) * (1 / 4 ^ m) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos
    _ = _ := by ring

end LR

end Kpz.Singlet
