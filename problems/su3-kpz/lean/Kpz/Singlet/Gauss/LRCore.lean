import Kpz.Singlet.Window

/-! A Lieb–Robinson bound in which the size of the core enters only as a prefactor.

The bound `Kpz.Singlet.lieb_robinson` uses one constant `κ` for the commutators with all shells
`h k` of the interaction, so for an observable localized on a long block of bonds the length of
the block appears in the exponent. Here the commutator with the core `h 0` is bounded only on the
observable itself, by `κ₀ ‖A‖`, and the commutators with the other shells by `κ ‖Y‖`. The iterated
Duhamel estimate then gives `‖[h m, τ^{(m)}_u(A)]‖ ≤ κ₀ κ^m ‖A‖ u^m / m!`, and summing,

  `‖τ^{(M)}_t(A) - τ^{(m)}_t(A)‖ ≤ (κ₀/κ) ‖A‖ e^{4κ|t|} 4^{-m}`

(`lieb_robinson_core`). For the Temperley–Lieb chain and an observable commuting with all bonds
outside `a, …, b`, the windows of radius `r` and `R ≥ r` around these bonds give
`‖e^{itH_R} A e^{-itH_R} - e^{itH_r} A e^{-itH_r}‖ ≤ (b - a + 1)/2 · ‖A‖ e^{16 d |t|} 4^{-(r+1)}`
in the Hilbert–Schmidt norm (`lr_window_core`). -/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.Frobenius

namespace Kpz.Singlet

section LRCore

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {h : ℕ → Matrix ι ι ℂ}

/-- One Duhamel step with a general constant. -/
theorem lr_integrate_c (hh : ∀ k, (h k)ᴴ = h k) (A : Matrix ι ι ℂ) {c : ℝ} (m : ℕ) {t : ℝ}
    (ht : 0 ≤ t)
    (hG : ∀ u, 0 ≤ u → ‖h m * evo (partialH h m) u A - evo (partialH h m) u A * h m‖ ≤
      c * u ^ m / m.factorial) :
    ‖evo (partialH h (m + 1)) t A - evo (partialH h m) t A‖ ≤
      c * t ^ (m + 1) / (m + 1).factorial := by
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
  let c0 : ℝ := c / (m + 1).factorial
  let B : ℝ → ℝ := fun s => c0 * (t ^ (m + 1) - (t - s) ^ (m + 1))
  have hB : ∀ s, HasDerivAt B (c * (t - s) ^ m / m.factorial) s := by
    intro s
    have h1 := (((hasDerivAt_id s).const_sub t).pow (m + 1)).const_sub (t ^ (m + 1))
    have h2 := h1.const_mul c0
    refine h2.congr_deriv ?_
    simp only [c0, id, Nat.add_sub_cancel, Nat.factorial_succ]
    push_cast
    field_simp
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) t,
      ‖evo H₁ s (Complex.I • (h m * Y s - Y s * h m))‖ ≤ c * (t - s) ^ m / m.factorial := by
    intro s hs
    rw [norm_evo hH₁h, norm_I_smul]
    exact hG (t - s) (by linarith [hs.2])
  have hcont : ContinuousOn f (Set.Icc 0 t) :=
    fun s _ => (hf s).continuousAt.continuousWithinAt
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := f)
    (f' := fun s => evo H₁ s (Complex.I • (h m * Y s - Y s * h m))) (a := 0) (b := t)
    (B := B) (B' := fun s => c * (t - s) ^ m / m.factorial) hcont
    (fun s _ => (hf s).hasDerivWithinAt) (by simp [f, B]) hB hbound
    (Set.right_mem_Icc.2 ht)
  have e1 : f t = evo (partialH h (m + 1)) t A - evo (partialH h m) t A := by
    simp [f, F, Y, ← hH₀, ← hH₁]
  have e2 : B t = c * t ^ (m + 1) / (m + 1).factorial := by
    simp only [B, c0, sub_self]
    rw [zero_pow (by omega), sub_zero]; ring
  rw [e1, e2] at key
  exact key

/-- The iterated Duhamel estimate with a core constant, for nonnegative times. -/
theorem lr_step_core (hh : ∀ k, (h k)ᴴ = h k) (hcomm : ∀ k l, k + 2 ≤ l → Commute (h k) (h l))
    {A : Matrix ι ι ℂ} (hA : ∀ k, 1 ≤ k → Commute (h k) A) {κ₀ κ : ℝ} (hκ : 0 ≤ κ)
    (hb0 : ‖h 0 * A - A * h 0‖ ≤ κ₀ * ‖A‖)
    (hb : ∀ k, 1 ≤ k → ∀ Y, ‖h k * Y - Y * h k‖ ≤ κ * ‖Y‖) (m : ℕ) :
    (∀ u, 0 ≤ u → ‖h m * evo (partialH h m) u A - evo (partialH h m) u A * h m‖ ≤
      κ₀ * ‖A‖ * κ ^ m * u ^ m / m.factorial) ∧
    (∀ u, 0 ≤ u → ‖evo (partialH h (m + 1)) u A - evo (partialH h m) u A‖ ≤
      κ₀ * ‖A‖ * κ ^ m * u ^ (m + 1) / (m + 1).factorial) := by
  induction m with
  | zero =>
    have hG : ∀ u, 0 ≤ u → ‖h 0 * evo (partialH h 0) u A - evo (partialH h 0) u A * h 0‖ ≤
        κ₀ * ‖A‖ * κ ^ 0 * u ^ 0 / (0 : ℕ).factorial := by
      intro u _
      simpa using hb0
    exact ⟨hG, fun u hu => lr_integrate_c hh A 0 hu hG⟩
  | succ m ih =>
    have hG : ∀ u, 0 ≤ u →
        ‖h (m + 1) * evo (partialH h (m + 1)) u A - evo (partialH h (m + 1)) u A * h (m + 1)‖ ≤
        κ₀ * ‖A‖ * κ ^ (m + 1) * u ^ (m + 1) / (m + 1).factorial := by
      intro u hu
      have hc := commute_evo_partialH hcomm hA (le_refl (m + 1)) u
      have e : h (m + 1) * evo (partialH h (m + 1)) u A - evo (partialH h (m + 1)) u A * h (m + 1) =
          h (m + 1) * (evo (partialH h (m + 1)) u A - evo (partialH h m) u A) -
            (evo (partialH h (m + 1)) u A - evo (partialH h m) u A) * h (m + 1) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hc.eq]; abel
      rw [e]
      calc _ ≤ κ * ‖evo (partialH h (m + 1)) u A - evo (partialH h m) u A‖ := hb _ (by omega) _
        _ ≤ κ * (κ₀ * ‖A‖ * κ ^ m * u ^ (m + 1) / (m + 1).factorial) :=
            mul_le_mul_of_nonneg_left (ih.2 u hu) hκ
        _ = _ := by rw [pow_succ]; ring
    exact ⟨hG, fun u hu => lr_integrate_c hh A (m + 1) hu hG⟩

/-- The difference of the evolutions with and without the term `h m`, for all times. -/
theorem lr_diff_core (hh : ∀ k, (h k)ᴴ = h k) (hcomm : ∀ k l, k + 2 ≤ l → Commute (h k) (h l))
    {A : Matrix ι ι ℂ} (hA : ∀ k, 1 ≤ k → Commute (h k) A) {κ₀ κ : ℝ} (hκ : 0 ≤ κ)
    (hb0 : ‖h 0 * A - A * h 0‖ ≤ κ₀ * ‖A‖)
    (hb : ∀ k, 1 ≤ k → ∀ Y, ‖h k * Y - Y * h k‖ ≤ κ * ‖Y‖) (m : ℕ) (t : ℝ) :
    ‖evo (partialH h (m + 1)) t A - evo (partialH h m) t A‖ ≤
      κ₀ * ‖A‖ * κ ^ m * |t| ^ (m + 1) / (m + 1).factorial := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]; exact (lr_step_core hh hcomm hA hκ hb0 hb m).2 t ht
  · rw [abs_of_nonpos ht]
    have hneg : ∀ m, partialH (fun k => -h k) m = -partialH h m := by
      intro m; simp [partialH]
    have hb0' : ‖(fun k => -h k) 0 * A - A * (fun k => -h k) 0‖ ≤ κ₀ * ‖A‖ := by
      have e : -h 0 * A - A * -h 0 = -(h 0 * A - A * h 0) := by
        rw [Matrix.neg_mul, Matrix.mul_neg]; abel
      simp only [e, norm_neg]
      exact hb0
    have hb' : ∀ k, 1 ≤ k → ∀ Y, ‖(fun k => -h k) k * Y - Y * (fun k => -h k) k‖ ≤ κ * ‖Y‖ := by
      intro k hk Y
      have e : -h k * Y - Y * -h k = -(h k * Y - Y * h k) := by
        rw [Matrix.neg_mul, Matrix.mul_neg]; abel
      simp only [e, norm_neg]
      exact hb k hk Y
    have key := (lr_step_core (h := fun k => -h k) (fun k => by simp [hh k])
      (fun k l hkl => (hcomm k l hkl).neg_left.neg_right) (fun k hk => (hA k hk).neg_left) hκ
      hb0' hb' m).2 (-t) (by linarith)
    rw [hneg, hneg, evo_neg_matrix, evo_neg_matrix, neg_neg] at key
    exact key

/-- **Lieb–Robinson comparison with a core constant.** The evolutions of `A` under the first `m`
and the first `M` terms of the interaction differ by at most `(κ₀/κ) ‖A‖ e^{4κ|t|} 4^{-m}` in
Hilbert–Schmidt norm. -/
theorem lieb_robinson_core (hh : ∀ k, (h k)ᴴ = h k)
    (hcomm : ∀ k l, k + 2 ≤ l → Commute (h k) (h l))
    {A : Matrix ι ι ℂ} (hA : ∀ k, 1 ≤ k → Commute (h k) A) {κ₀ κ : ℝ} (hκ : 0 < κ)
    (hb0 : ‖h 0 * A - A * h 0‖ ≤ κ₀ * ‖A‖)
    (hb : ∀ k, 1 ≤ k → ∀ Y, ‖h k * Y - Y * h k‖ ≤ κ * ‖Y‖) {m M : ℕ} (hmM : m ≤ M) (t : ℝ) :
    ‖evo (partialH h M) t A - evo (partialH h m) t A‖ ≤
      κ₀ / κ * ‖A‖ * Real.exp (4 * κ * |t|) / 4 ^ m := by
  have hκ₀ : 0 ≤ κ₀ * ‖A‖ := by
    have h1 : 0 ≤ ‖h 0 * A - A * h 0‖ := norm_nonneg _
    by_cases hA0 : ‖A‖ = 0
    · rw [hA0, mul_zero]
    · have := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA0)
      linarith
  have hterm : ∀ k : ℕ, κ₀ * ‖A‖ * κ ^ k * |t| ^ (k + 1) / (k + 1).factorial ≤
      κ₀ * ‖A‖ / κ * Real.exp (4 * κ * |t|) / 4 ^ (k + 1) := by
    intro k
    have h1 := Real.pow_div_factorial_le_exp (4 * κ * |t|) (by positivity) (k + 1)
    have h2 : (κ * |t|) ^ (k + 1) / (k + 1).factorial ≤ Real.exp (4 * κ * |t|) / 4 ^ (k + 1) := by
      rw [le_div_iff₀ (by positivity)]
      calc (κ * |t|) ^ (k + 1) / (k + 1).factorial * 4 ^ (k + 1)
          = (4 * κ * |t|) ^ (k + 1) / (k + 1).factorial := by
            rw [show 4 * κ * |t| = (κ * |t|) * 4 by ring, mul_pow]; ring
        _ ≤ _ := h1
    have e : κ₀ * ‖A‖ * κ ^ k * |t| ^ (k + 1) / (k + 1).factorial =
        κ₀ * ‖A‖ / κ * ((κ * |t|) ^ (k + 1) / (k + 1).factorial) := by
      field_simp; ring
    rw [e]
    calc κ₀ * ‖A‖ / κ * ((κ * |t|) ^ (k + 1) / (k + 1).factorial)
        ≤ κ₀ * ‖A‖ / κ * (Real.exp (4 * κ * |t|) / 4 ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left h2 (div_nonneg hκ₀ hκ.le)
      _ = _ := by ring
  have key : ∀ M, m ≤ M → ‖evo (partialH h M) t A - evo (partialH h m) t A‖ ≤
      κ₀ * ‖A‖ / κ * Real.exp (4 * κ * |t|) * (1 / 4 ^ m - 1 / 4 ^ M) / 3 := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      calc ‖evo (partialH h (M + 1)) t A - evo (partialH h m) t A‖
          ≤ ‖evo (partialH h (M + 1)) t A - evo (partialH h M) t A‖ +
            ‖evo (partialH h M) t A - evo (partialH h m) t A‖ := by
              rw [← sub_add_sub_cancel]; exact norm_add_le _ _
        _ ≤ κ₀ * ‖A‖ / κ * Real.exp (4 * κ * |t|) / 4 ^ (M + 1) +
            κ₀ * ‖A‖ / κ * Real.exp (4 * κ * |t|) * (1 / 4 ^ m - 1 / 4 ^ M) / 3 :=
              add_le_add ((lr_diff_core hh hcomm hA hκ.le hb0 hb M t).trans (hterm M)) ih
        _ = _ := by rw [pow_succ]; field_simp; ring
  have hpos : 0 ≤ κ₀ * ‖A‖ / κ * Real.exp (4 * κ * |t|) :=
    mul_nonneg (div_nonneg hκ₀ hκ.le) (Real.exp_pos _).le
  have h1 : (0 : ℝ) ≤ 1 / 4 ^ M := by positivity
  have h2 : (0 : ℝ) ≤ 1 / 4 ^ m := by positivity
  calc _ ≤ κ₀ * ‖A‖ / κ * Real.exp (4 * κ * |t|) * (1 / 4 ^ m - 1 / 4 ^ M) / 3 := key M hmM
    _ = (κ₀ * ‖A‖ / κ * Real.exp (4 * κ * |t|)) * ((1 / 4 ^ m - 1 / 4 ^ M) / 3) := by ring
    _ ≤ (κ₀ * ‖A‖ / κ * Real.exp (4 * κ * |t|)) * (1 / 4 ^ m) :=
        mul_le_mul_of_nonneg_left (by linarith) hpos
    _ = _ := by ring

end LRCore

/-! ### Windows of the Temperley–Lieb chain -/

variable {d L : ℕ}

/-- The commutator with a sum of bonds over a set of at most `n` bonds. -/
theorem norm_sum_bond_commutator_le (P : ℕ → Prop) [DecidablePred P] {n : ℕ}
    (hcard : ((range L).filter P).card ≤ n) (Y : Op d L) :
    ‖(∑ l ∈ range L, if P l then (bond l : Op d L) else 0) * Y -
      Y * ∑ l ∈ range L, if P l then (bond l : Op d L) else 0‖ ≤ 2 * d * n * ‖Y‖ := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm : ∀ l ∈ range L,
      ‖(if P l then (bond l : Op d L) else 0) * Y - Y * (if P l then (bond l : Op d L) else 0)‖ ≤
        if P l then 2 * (d : ℝ) * ‖Y‖ else 0 := by
    intro l _
    split_ifs
    · exact norm_bond_commutator_le l Y
    · simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have : (((range L).filter P).card : ℝ) ≤ n := by exact_mod_cast hcard
  have h0 : 0 ≤ 2 * (d : ℝ) * ‖Y‖ := by positivity
  nlinarith

theorem norm_shell_zero_commutator_le {a b : ℕ} (hab : a ≤ b) (Y : Op d L) :
    ‖shell a b 0 * Y - Y * shell a b 0‖ ≤ 2 * d * (b + 1 - a) * ‖Y‖ := by
  have := norm_sum_bond_commutator_le (d := d) (L := L)
    (fun l => (0 = 0 ∧ a ≤ l ∧ l ≤ b) ∨ (1 ≤ 0 ∧ (l + 0 = a ∨ l = b + 0))) (n := b + 1 - a)
    (by
      refine (Finset.card_le_card (t := Icc a b) fun l hl => ?_).trans (by simp)
      simp only [Finset.mem_filter, Finset.mem_range] at hl
      simp only [Finset.mem_Icc]
      omega) Y
  have e : (((b + 1 - a : ℕ)) : ℝ) = b + 1 - a := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e] at this
  exact this

theorem norm_shell_pos_commutator_le {a b k : ℕ} (hk : 1 ≤ k) (Y : Op d L) :
    ‖shell a b k * Y - Y * shell a b k‖ ≤ 4 * d * ‖Y‖ := by
  have := norm_sum_bond_commutator_le (d := d) (L := L)
    (fun l => (k = 0 ∧ a ≤ l ∧ l ≤ b) ∨ (1 ≤ k ∧ (l + k = a ∨ l = b + k))) (n := 2)
    (by
      refine (Finset.card_le_card (t := {a - k, b + k}) fun l hl => ?_).trans Finset.card_le_two
      simp only [Finset.mem_filter, Finset.mem_range] at hl
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega) Y
  unfold shell
  calc _ ≤ 2 * d * ((2 : ℕ) : ℝ) * ‖Y‖ := this
    _ = _ := by push_cast; ring

/-- **Lieb–Robinson comparison for a window, with the core as a prefactor**: for `A` commuting
with all bonds outside `a, …, b` and `r ≤ R`,
`‖e^{itH_R} A e^{-itH_R} - e^{itH_r} A e^{-itH_r}‖ ≤ (b + 1 - a)/2 · ‖A‖ e^{16 d |t|} 4^{-(r+1)}`,
`H_r` the bonds at distance at most `r` from `a, …, b`. -/
theorem lr_window_core (hd : 0 < d) {a b : ℕ} (hab : a ≤ b) {A : Op d L}
    (hA : ∀ l, (l < a ∨ b < l) → Commute (bond l : Op d L) A) {r R : ℕ} (hrR : r ≤ R) (t : ℝ) :
    ‖evo (win a b R) t A - evo (win a b r) t A‖ ≤
      (b + 1 - a : ℝ) / 2 * ‖A‖ * Real.exp (16 * d * |t|) / 4 ^ (r + 1) := by
  rw [← partialH_shell hab, ← partialH_shell hab]
  have hκ : (0 : ℝ) < 4 * d := by have : (0 : ℝ) < d := by exact_mod_cast hd
                                  linarith
  have key := lieb_robinson_core (fun k => shell_conjTranspose a b k)
    (fun k l h => shell_commute hab h) (fun k hk => shell_commute_of hA hk) hκ
    (norm_shell_zero_commutator_le hab A) (fun k hk Y => norm_shell_pos_commutator_le hk Y)
    (show r + 1 ≤ R + 1 by omega) t
  have hdR : (d : ℝ) ≠ 0 := by positivity
  calc _ ≤ 2 * d * (b + 1 - a) / (4 * d) * ‖A‖ * Real.exp (4 * (4 * d) * |t|) / 4 ^ (r + 1) := key
    _ = _ := by
      rw [show 4 * (4 * (d : ℝ)) * |t| = 16 * d * |t| by ring]
      field_simp
      ring

end Kpz.Singlet
