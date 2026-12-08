import Kpz.Singlet.Window
import Kpz.Singlet.Walk
import Mathlib.Algebra.Lie.OfAssociative

/-! The energy current and the ballistic lower bound for the depth (lem:energy-current,
and the lower bound of thm:singlet-bond).

The energy current `𝓔 = Σ_l [e_l, e_{l+1}]` of the Temperley--Lieb chain satisfies
`[H, 𝓔] = 2 (e_last - e_first)` on the open chain: the energy leaves the system only at the two
ends. Pairing the evolution of the depth `B = |x_n|` of the walk with `𝓔` gives a quantity whose
time derivative is `2 ⟨τ_u(B) (e_last - e_first)⟩`. By the Lieb--Robinson comparison the two end
bonds do not feel the middle of the chain, so this derivative is the difference of the mean
depths conditioned on a returning step at the end and at the beginning of the walk, which is
`2 (E|x_n| - E|x_{n-2}|)/d ≥ 4v/d`. Since `‖𝓔‖² = O(n)` in the normalized Hilbert--Schmidt norm,
the depth changes by at least `c t/√n` in mean square. -/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.Frobenius

namespace Kpz.Singlet

variable {d L : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The energy current -/

/-- The local energy current `[e_l, e_{l+1}]`. -/
def cm (l : ℕ) : Op d L := ⁅(bond l : Op d L), (bond (l + 1) : Op d L)⁆

/-- The energy current of the bonds `0, …, m`. -/
def cur (m : ℕ) : Op d L := ∑ l ∈ range m, cm l

theorem lie_two_bonds {a b : Op d L} {δ : ℂ} (haa : a * a = δ • a) (hbb : b * b = δ • b)
    (haba : a * b * a = a) (hbab : b * a * b = b) :
    ⁅a, ⁅a, b⁆⁆ + ⁅b, ⁅a, b⁆⁆ = (2 : ℂ) • (b - a) := by
  simp only [Ring.lie_def]
  have h1 : a * (a * b) = δ • (a * b) := by rw [← mul_assoc, haa, smul_mul_assoc]
  have h2 : a * (b * a) = a := by rw [← mul_assoc, haba]
  have h4 : b * a * a = δ • (b * a) := by rw [mul_assoc, haa, mul_smul_comm]
  have h5 : b * (a * b) = b := by rw [← mul_assoc, hbab]
  have h6 : b * (b * a) = δ • (b * a) := by rw [← mul_assoc, hbb, smul_mul_assoc]
  have h7 : a * b * b = δ • (a * b) := by rw [mul_assoc, hbb, mul_smul_comm]
  simp only [mul_sub, sub_mul, h1, h2, haba, h4, h5, h6, h7, hbab, two_smul]
  abel

theorem lie_cross {a b c : Op d L} (hac : Commute a c) : ⁅c, ⁅a, b⁆⁆ + ⁅a, ⁅b, c⁆⁆ = 0 := by
  have h := lie_skew ⁅a, b⁆ c
  rw [leibniz_lie a b c, hac.lie_eq, lie_zero, add_zero, ← h]
  exact add_neg_cancel _

theorem commute_bond_cm {l l' : ℕ} (h : l + 2 ≤ l' ∨ l' + 3 ≤ l) :
    Commute (bond l : Op d L) (cm l' : Op d L) := by
  have h1 : Commute (bond l : Op d L) (bond l') := bond_commute' (by omega)
  have h2 : Commute (bond l : Op d L) (bond (l' + 1)) := bond_commute' (by omega)
  unfold cm
  rw [Ring.lie_def]
  exact (h1.mul_right h2).sub_right (h2.mul_right h1)

theorem lie_step (m : ℕ) (hm : m + 2 < L) :
    ⁅(∑ l ∈ range (m + 1), bond l : Op d L), (cm m : Op d L)⁆ + ⁅(bond (m + 1) : Op d L), (cur m : Op d L)⁆ +
      ⁅(bond (m + 1) : Op d L), (cm m : Op d L)⁆ = (2 : ℂ) • (bond (m + 1) - bond m) := by
  cases m with
  | zero =>
    have : (cur 0 : Op d L) = 0 := by simp [cur]
    rw [this, lie_zero, add_zero, Finset.sum_range_one]
    exact lie_two_bonds (bond_mul_self 0) (bond_mul_self 1) (bond_mul_succ_mul hm)
      (bond_succ_mul_mul hm)
  | succ k =>
    have e1 : ⁅(∑ l ∈ range k, bond l : Op d L), (cm (k + 1) : Op d L)⁆ = 0 := by
      rw [sum_lie]
      exact Finset.sum_eq_zero fun l hl =>
        (commute_bond_cm (Or.inl (by have := Finset.mem_range.1 hl; omega))).lie_eq
    have e2 : ⁅(bond (k + 1 + 1) : Op d L), (cur k : Op d L)⁆ = 0 := by
      unfold cur
      rw [lie_sum]
      exact Finset.sum_eq_zero fun l hl =>
        (commute_bond_cm (Or.inr (by have := Finset.mem_range.1 hl; omega))).lie_eq
    have e3 : (cur (k + 1) : Op d L) = cur k + cm k := Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_lie, add_lie, e1, zero_add, e3, lie_add,
      e2, zero_add]
    have h1 := lie_cross (b := (bond (k + 1) : Op d L)) (bond_commute (l := k) (m := k + 2) le_rfl)
    have h2 := lie_two_bonds (bond_mul_self (L := L) (d := d) (k + 1)) (bond_mul_self (k + 2))
      (bond_mul_succ_mul (l := k + 1) hm) (bond_succ_mul_mul (l := k + 1) hm)
    show ⁅(bond k : Op d L), (cm (k + 1) : Op d L)⁆ + ⁅(bond (k + 1) : Op d L), (cm (k + 1) : Op d L)⁆ +
      ⁅(bond (k + 2) : Op d L), (cm k : Op d L)⁆ +
      ⁅(bond (k + 2) : Op d L), (cm (k + 1) : Op d L)⁆ = (2 : ℂ) • (bond (k + 2) - bond (k + 1))
    unfold cm
    rw [← h2]
    have h1' : ⁅(bond (k + 2) : Op d L), ⁅(bond k : Op d L), bond (k + 1)⁆⁆ =
        -⁅(bond k : Op d L), ⁅(bond (k + 1) : Op d L), bond (k + 2)⁆⁆ :=
      eq_neg_of_add_eq_zero_left h1
    rw [h1']
    abel

theorem lie_partial_cur (m : ℕ) (hm : m + 1 < L) :
    ⁅(∑ l ∈ range (m + 1), bond l : Op d L), (cur m : Op d L)⁆ = (2 : ℂ) • (bond m - bond 0) := by
  induction m with
  | zero => simp [cur]
  | succ m ih =>
    have ih := ih (by omega)
    have hs := lie_step (d := d) m hm
    have e3 : (cur (m + 1) : Op d L) = cur m + cm m := Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ, e3, add_lie, lie_add, lie_add, ih]
    have : ⁅(∑ l ∈ range (m + 1), bond l : Op d L), (cm m : Op d L)⁆ + ⁅(bond (m + 1) : Op d L), (cur m : Op d L)⁆ +
        ⁅(bond (m + 1) : Op d L), (cm m : Op d L)⁆ = (2 : ℂ) • (bond (m + 1) - bond m) := hs
    calc (2 : ℂ) • (bond m - bond 0) + ⁅(∑ l ∈ range (m + 1), bond l : Op d L), (cm m : Op d L)⁆ +
          (⁅(bond (m + 1) : Op d L), (cur m : Op d L)⁆ + ⁅(bond (m + 1) : Op d L), (cm m : Op d L)⁆)
        = (2 : ℂ) • (bond m - bond 0) + (⁅(∑ l ∈ range (m + 1), bond l : Op d L), (cm m : Op d L)⁆ +
          ⁅(bond (m + 1) : Op d L), (cur m : Op d L)⁆ + ⁅(bond (m + 1) : Op d L), (cm m : Op d L)⁆) := by abel
      _ = (2 : ℂ) • (bond (m + 1) - bond 0) := by
          rw [this, ← smul_add]; congr 1; abel

/-- lem:energy-current on the open chain: `[H, 𝓔] = 2 (e_last - e_first)`. -/
theorem lie_tlH_cur (m : ℕ) (hL : L = m + 2) :
    ⁅tlH d L, (cur m : Op d L)⁆ = (2 : ℂ) • ((bond m : Op d L) - bond 0) := by
  subst hL
  unfold tlH
  rw [Finset.sum_range_succ, bond_of_ge le_rfl, add_zero]
  exact lie_partial_cur m (by omega)

/-! ### The Hilbert--Schmidt norm of the current -/

section HS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem hs_add (A B : Matrix ι ι ℂ) :
    hs (A + B) = hs A + hs B + 2 * (trace (Aᴴ * B)).re := by
  unfold hs
  have h : trace (Bᴴ * A) = star (trace (Aᴴ * B)) := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  rw [conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add,
    trace_add, h]
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

omit [DecidableEq ι] in
theorem hs_neg (A : Matrix ι ι ℂ) : hs (-A) = hs A := by
  unfold hs; rw [conjTranspose_neg, neg_mul_neg]

theorem two_re_trace_le (A B : Matrix ι ι ℂ) : 2 * (trace (Aᴴ * B)).re ≤ hs A + hs B := by
  have h := hs_nonneg (A + -B)
  rw [hs_add, hs_neg, Matrix.mul_neg, trace_neg, Complex.neg_re] at h
  linarith

/-- The squared norm of a sum whose terms at distance at least two are orthogonal. -/
theorem hs_sum_le (x : ℕ → Matrix ι ι ℂ)
    (horth : ∀ l l', l + 2 ≤ l' → (trace ((x l)ᴴ * x l')).re = 0) (m : ℕ) :
    hs (∑ l ∈ range m, x l) ≤ 3 * ∑ l ∈ range m, hs (x l) := by
  have key : ∀ m, hs (∑ l ∈ range (m + 1), x l) + hs (x m) ≤ 3 * ∑ l ∈ range (m + 1), hs (x l) := by
    intro m
    induction m with
    | zero => simp; linarith [hs_nonneg (x 0)]
    | succ m ih =>
      rw [Finset.sum_range_succ x (m + 1), hs_add, Finset.sum_range_succ (fun l => hs (x l)) (m + 1)]
      have e : (trace ((∑ l ∈ range (m + 1), x l)ᴴ * x (m + 1))).re =
          (trace ((x m)ᴴ * x (m + 1))).re := by
        rw [conjTranspose_sum, Finset.sum_mul, trace_sum, Complex.re_sum, Finset.sum_range_succ,
          Finset.sum_eq_zero fun l hl => horth l (m + 1) (by have := Finset.mem_range.1 hl; omega),
          zero_add]
      rw [e]
      have := two_re_trace_le (x m) (x (m + 1))
      linarith
  cases m with
  | zero => simp [hs]
  | succ m => linarith [key m, hs_nonneg (x m)]

end HS

theorem cm_conjTranspose (l : ℕ) : (cm l : Op d L)ᴴ = -cm l := by
  unfold cm
  rw [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, bond_conjTranspose,
    bond_conjTranspose, neg_sub]

theorem cm_orth {l l' : ℕ} (h : l + 2 ≤ l') :
    (trace ((cm l : Op d L)ᴴ * cm l')).re = 0 := by
  have hc : Commute (bond l : Op d L) (cm l') := commute_bond_cm (Or.inl h)
  have e : trace ((bond (l + 1) : Op d L) * bond l * cm l') =
      trace ((bond l : Op d L) * bond (l + 1) * cm l') := by
    rw [Matrix.mul_assoc (bond (l + 1)), hc.eq, ← Matrix.mul_assoc (bond (l + 1)),
      trace_mul_comm (bond (l + 1) * cm l'), ← Matrix.mul_assoc (bond l)]
  have : trace ((cm l : Op d L) * cm l') = 0 := by
    conv_lhs => rw [cm, Ring.lie_def]
    rw [Matrix.sub_mul, trace_sub, e, sub_self]
  rw [cm_conjTranspose, Matrix.neg_mul, trace_neg, this]; simp

theorem re_trace_bond_le (l : ℕ) : (trace (bond l : Op d L)).re ≤ (d : ℝ) ^ L := by
  unfold trace
  rw [Complex.re_sum]
  have h1 : ∀ w ∈ (Finset.univ : Finset (Config d L)), ((bond l : Op d L).diag w).re ≤ 1 := by
    intro w _
    rw [diag_apply]
    by_cases h : l + 1 < L
    · rw [bond_apply_self h]; split_ifs <;> simp
    · rw [bond_of_ge (by omega)]; simp
  refine (Finset.sum_le_sum h1).trans ?_
  simp

theorem hs_bond_le (l : ℕ) : hs (bond l : Op d L) ≤ d * (d : ℝ) ^ L := by
  rw [hs_of_hermitian (bond_conjTranspose l), bond_mul_self, trace_smul, smul_eq_mul]
  have : ((d : ℂ) * trace (bond l : Op d L)).re = d * (trace (bond l : Op d L)).re := by
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  rw [this]
  exact mul_le_mul_of_nonneg_left (re_trace_bond_le l) (Nat.cast_nonneg d)

theorem hs_cm_le (l : ℕ) : hs (cm l : Op d L) ≤ 4 * (d : ℝ) ^ 3 * (d : ℝ) ^ L := by
  have h1 : ‖(cm l : Op d L)‖ ≤ 2 * d * ‖(bond (l + 1) : Op d L)‖ := by
    unfold cm; rw [Ring.lie_def]; exact norm_bond_commutator_le l _
  have h2 := hs_bond_le (d := d) (L := L) (l + 1)
  rw [← frobenius_sq] at h2 ⊢
  have h3 : ‖(cm l : Op d L)‖ ^ 2 ≤ (2 * d * ‖(bond (l + 1) : Op d L)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc ‖(cm l : Op d L)‖ ^ 2 ≤ (2 * d * ‖(bond (l + 1) : Op d L)‖) ^ 2 := h3
    _ = 4 * (d : ℝ) ^ 2 * ‖(bond (l + 1) : Op d L)‖ ^ 2 := by ring
    _ ≤ 4 * (d : ℝ) ^ 2 * (d * (d : ℝ) ^ L) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 4 * (d : ℝ) ^ 3 * (d : ℝ) ^ L := by ring

/-- The normalized Hilbert--Schmidt norm of the energy current grows like the length. -/
theorem hs_cur_le (m : ℕ) : hs (cur m : Op d L) ≤ 12 * (d : ℝ) ^ 3 * m * (d : ℝ) ^ L := by
  unfold cur
  refine (hs_sum_le (fun l => (cm l : Op d L)) (fun l l' h => cm_orth h) m).trans ?_
  have : ∑ l ∈ range m, hs (cm l : Op d L) ≤ ∑ _l ∈ range m, 4 * (d : ℝ) ^ 3 * (d : ℝ) ^ L :=
    Finset.sum_le_sum fun l _ => hs_cm_le l
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  linarith

/-! ### Local expectations do not feel the far part of the chain -/

section Trace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_evo_mul (H : Matrix ι ι ℂ) (u : ℝ) (B A : Matrix ι ι ℂ) :
    trace (evo H u B * A) = trace (B * evo H (-u) A) := by
  unfold evo
  rw [neg_neg, show expI H u * B * expI H (-u) * A = expI H u * (B * expI H (-u) * A) by
    simp only [Matrix.mul_assoc], trace_mul_comm]
  simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem hasDerivAt_re_trace_mul {Y : ℝ → Matrix ι ι ℂ} {Y' : Matrix ι ι ℂ} {t : ℝ}
    (hY : HasDerivAt Y Y' t) (K : Matrix ι ι ℂ) :
    HasDerivAt (fun s => (trace (Y s * K)).re) (trace (Y' * K)).re t := by
  have h1 : HasDerivAt (fun s => ∑ i, ∑ j, Y s i j * K j i) (∑ i, ∑ j, Y' i j * K j i) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (hasDerivAt_pi.1 (hasDerivAt_pi.1 hY i) j).mul_const _
  have h2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  have e : ∀ M : Matrix ι ι ℂ, (trace (M * K)).re = Complex.reCLM (∑ i, ∑ j, M i j * K j i) := by
    intro M
    simp [trace, Matrix.mul_apply]
  rw [e Y']
  exact h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => e (Y s))

theorem hs_evo_sub_neg {H : Matrix ι ι ℂ} (hH : Hᴴ = H) (t : ℝ) (B : Matrix ι ι ℂ) :
    hs (evo H (-t) B - B) = hs (evo H t B - B) := by
  rw [← hs_evo hH (-t) (evo H t B - B), evo_sub, evo_evo, neg_add_cancel, evo_zero_time,
    ← hs_neg, neg_sub]

end Trace

/-- Lieb--Robinson stability of a local expectation: if `A` lives on the bonds `a, …, b` and `B`
commutes with the bonds at distance at most `r` from them, then `⟨τ_u(B) A⟩` is close to
`⟨B A⟩`. -/
theorem re_trace_evo_window {a b r c : ℕ} (hab : a ≤ b) (hc : b + 3 ≤ a + c) (ha : a ≤ L)
    (hr : r ≤ L) {A B : Op d L} (hB : Bᴴ = B)
    (hA : ∀ l, (l < a ∨ b < l) → Commute (bond l : Op d L) A)
    (hBw : ∀ l, a ≤ l + r → l ≤ b + r → Commute (bond l : Op d L) B) (u : ℝ) :
    |(trace (evo (tlH d L) u B * A)).re - (trace (B * A)).re| ≤
      ‖B‖ * (‖A‖ * Real.exp (8 * d * c * |u|) / 4 ^ (r + 1)) := by
  have h1 : trace (evo (tlH d L) u B * A) = trace (B * evo (tlH d L) (-u) A) :=
    trace_evo_mul _ _ _ _
  have hW : Commute (win a b r : Op d L) B := win_commute_of hBw
  have h2 : trace (B * A) = trace (B * evo (win a b r) (-u) A) := by
    rw [← trace_evo_mul, evo_of_commute hW]
  have h3 := lr_window hab hA hr (-u)
  rw [win_eq_tlH ha (by omega), abs_neg] at h3
  rw [h1, h2, ← Complex.sub_re, ← trace_sub, ← Matrix.mul_sub]
  have h4 := abs_re_trace_le B (evo (tlH d L) (-u) A - evo (win a b r) (-u) A)
  rw [hB] at h4
  refine h4.trans (mul_le_mul_of_nonneg_left (h3.trans ?_) (norm_nonneg _))
  have h5 : ((2 * d * (b - a + 3) : ℕ) : ℝ) ≤ 2 * d * c := by
    have : 2 * d * (b - a + 3) ≤ 2 * d * c := Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast this
  have h6 := mul_le_mul_of_nonneg_right h5 (abs_nonneg u)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith))
    (norm_nonneg _)) (by positivity)

/-! ### The depth operator -/

/-- The depth `|x_n|` of the walk at time `n` as a diagonal operator. -/
def depOp (n : ℕ) : Op d L := diagonal fun w => (((dep w n : ℕ) : ℝ) : ℂ)

theorem depOp_conjTranspose (n : ℕ) : (depOp n : Op d L)ᴴ = depOp n := by
  unfold depOp
  rw [diagonal_conjTranspose]
  exact congrArg _ (funext fun w => Complex.conj_ofReal _)

theorem bond_commute_depOp {l n : ℕ} (h : n ≠ l + 1) :
    Commute (bond l : Op d L) (depOp n) :=
  bond_commute_diagonal_stk (fun s => (((s.length : ℕ) : ℝ) : ℂ)) h

theorem hs_depOp_le (n : ℕ) : hs (depOp n : Op d L) ≤ (n : ℝ) ^ 2 * (d : ℝ) ^ L := by
  rw [hs_eq_sum]
  have h : ∀ w ∈ (Finset.univ : Finset (Config d L)),
      ∑ w', ‖(depOp n : Op d L) w w'‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
    intro w _
    rw [Finset.sum_eq_single w (fun w' _ h => by rw [depOp, diagonal_apply_ne _ h.symm]; simp)
      (fun h => absurd (Finset.mem_univ w) h), depOp, diagonal_apply_eq, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have := dep_le w n
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast this) 2
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_pow]
  apply le_of_eq; ring

theorem re_trace_diagonal_bond (g : Config d L → ℝ) {l : ℕ} (h : l + 1 < L) :
    (trace ((diagonal fun w => (g w : ℂ)) * (bond l : Op d L))).re =
      ∑ w : Config d L, g w * (if w ⟨l, by omega⟩ = w ⟨l + 1, h⟩ then 1 else 0) := by
  rw [Matrix.trace, Complex.re_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [diag_apply, diagonal_mul, bond_apply_self h]
  split_ifs <;> simp

/-- A returning step at a bond is independent of everything which does not involve its second
site. -/
theorem avg_mul_eq_last (hd : 0 < d) {l : ℕ} (h : l + 1 < L) (G : Config d L → ℝ)
    (hG : ∀ w a, G (Function.update w ⟨l + 1, h⟩ a) = G w) :
    avg (fun w => G w * (if w ⟨l, by omega⟩ = w ⟨l + 1, h⟩ then 1 else 0)) = avg G / d := by
  rw [avg_update hd ⟨l + 1, h⟩]
  have e : ∀ (w : Config d L) (a : Fin d), G (Function.update w ⟨l + 1, h⟩ a) *
      (if Function.update w ⟨l + 1, h⟩ a ⟨l, by omega⟩ = Function.update w ⟨l + 1, h⟩ a ⟨l + 1, h⟩
        then (1 : ℝ) else 0) = if w ⟨l, by omega⟩ = a then G w else 0 := by
    intro w a
    rw [hG, Function.update_self, Function.update_of_ne (show (⟨l, by omega⟩ : Fin L) ≠ ⟨l + 1, h⟩ by
      simp)]
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [show (fun w : Config d L => G w / (d : ℝ)) = fun w => (1 / (d : ℝ)) * G w by
    funext w; ring, avg_mul_left]
  ring

/-! ### Rotation of the chain by two sites -/

/-- The rotation `i ↦ i + 2` of the sites. -/
def rot2 (m : ℕ) : Equiv.Perm (Fin (m + 2)) where
  toFun i := if h : i.val < m then ⟨i.val + 2, by omega⟩ else ⟨i.val - m, by omega⟩
  invFun j := if h : 2 ≤ j.val then ⟨j.val - 2, by omega⟩ else ⟨j.val + m, by omega⟩
  left_inv i := by
    apply Fin.ext
    by_cases h : i.val < m
    · simp [h]
    · have h2 : ¬ 2 ≤ i.val - m := by omega
      simp [h, h2]; omega
  right_inv j := by
    apply Fin.ext
    by_cases h : 2 ≤ j.val
    · have h2 : j.val - 2 < m := by omega
      simp [h, h2]
    · have h2 : ¬ j.val + m < m := by omega
      simp [h, h2]

theorem rot2_of_lt {m : ℕ} {i : Fin (m + 2)} (h : i.val < m) :
    rot2 m i = ⟨i.val + 2, by omega⟩ := by
  simp [rot2, h]

theorem rot2_of_ge {m : ℕ} {i : Fin (m + 2)} (h : m ≤ i.val) :
    rot2 m i = ⟨i.val - m, by omega⟩ := by
  simp [rot2, show ¬ i.val < m by omega]

/-- The rotation of the configurations by two sites. -/
def rotC (m : ℕ) : Equiv.Perm (Config d (m + 2)) := (rot2 m).symm.arrowCongr (Equiv.refl (Fin d))

theorem rotC_apply {m : ℕ} (w : Config d (m + 2)) (i : Fin (m + 2)) :
    rotC m w i = w (rot2 m i) := rfl

/-- After a returning first step, the walk is the walk of the rotated configuration delayed by two
steps. -/
theorem stk_rotC {m : ℕ} {w : Config d (m + 2)} (hw : w ⟨0, by omega⟩ = w ⟨1, by omega⟩) :
    ∀ l, l ≤ m → stk w (l + 2) = stk (rotC m w) l := by
  intro l
  induction l with
  | zero =>
    intro _
    rw [stk_zero]
    exact (stk_add_two (l := 0) (by omega) hw).trans (stk_zero w)
  | succ l ih =>
    intro hl
    rw [show l + 1 + 2 = l + 2 + 1 by ring, stk_succ w (show l + 2 < m + 2 by omega),
      stk_succ (rotC m w) (show l < m + 2 by omega), ih (by omega), rotC_apply,
      rot2_of_lt (show (⟨l, by omega⟩ : Fin (m + 2)).val < m by simp; omega)]

theorem sum_dep_first {m k : ℕ} (hk : k ≤ m) :
    ∑ w : Config d (m + 2), (dep w (k + 2) : ℝ) *
        (if w ⟨0, by omega⟩ = w ⟨0 + 1, by omega⟩ then 1 else 0) =
      ∑ w : Config d (m + 2), (dep w k : ℝ) *
        (if w ⟨m, by omega⟩ = w ⟨m + 1, by omega⟩ then 1 else 0) := by
  rw [← Equiv.sum_comp (rotC m) (fun w : Config d (m + 2) => (dep w k : ℝ) *
        (if w ⟨m, by omega⟩ = w ⟨m + 1, by omega⟩ then 1 else 0))]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e1 : rotC m w ⟨m, by omega⟩ = w ⟨0, by omega⟩ := by
    rw [rotC_apply, rot2_of_ge (by simp)]; congr 1; simp
  have e2 : rotC m w ⟨m + 1, by omega⟩ = w ⟨0 + 1, by omega⟩ := by
    rw [rotC_apply, rot2_of_ge (by simp)]; congr 1; simp
  rw [e1, e2]
  by_cases hw : w ⟨0, by omega⟩ = w ⟨0 + 1, by omega⟩
  · rw [dep, dep, stk_rotC hw k hk]
  · simp only [hw, ↓reduceIte, mul_zero]

/-- The depth is larger given a returning step at the end of the chain than given a returning
step at its beginning. -/
theorem trace_gap (hd : 2 ≤ d) {m n : ℕ} (hL : L = m + 2) (hn2 : 2 ≤ n) (hn : n ≤ m + 1) :
    2 * vel d / d * (d : ℝ) ^ L ≤
      (trace ((depOp n : Op d L) * ((bond m : Op d L) - bond 0))).re := by
  subst hL
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hd0 : (0 : ℝ) < d := by positivity
  have hD : (0 : ℝ) < (d : ℝ) ^ (m + 2) := by positivity
  rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
  unfold depOp
  rw [re_trace_diagonal_bond (fun w => (dep w (k + 2) : ℝ)) (l := m) (by omega),
    re_trace_diagonal_bond (fun w => (dep w (k + 2) : ℝ)) (l := 0) (by omega),
    sum_dep_first (by omega)]
  have hsum : ∀ j : ℕ, j ≤ m + 1 → ∑ w : Config d (m + 2), (dep w j : ℝ) *
      (if w ⟨m, by omega⟩ = w ⟨m + 1, by omega⟩ then 1 else 0) =
      avg (fun w : Config d (m + 2) => (dep w j : ℝ)) / d * (d : ℝ) ^ (m + 2) := by
    intro j hj
    rw [← avg_mul_eq_last (by omega) (l := m) (by omega) (fun w : Config d (m + 2) => (dep w j : ℝ))
      (fun w a => by rw [dep_update_of_le w (by simpa using hj)])]
    unfold avg
    rw [div_mul_cancel₀ _ hD.ne']
  rw [hsum _ hn, hsum _ (by omega)]
  have h1 := avg_dep_succ_ge (L := m + 2) hd (l := k) (by omega)
  have h2 := avg_dep_succ_ge (L := m + 2) hd (l := k + 1) (by omega)
  have h3 : 2 * vel d / d ≤ avg (fun w : Config d (m + 2) => (dep w (k + 2) : ℝ)) / d -
      avg (fun w : Config d (m + 2) => (dep w k : ℝ)) / d := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) hd0.le
  nlinarith [mul_le_mul_of_nonneg_right h3 hD.le]

/-! ### The ballistic growth of the depth forces a spread of the depth -/

theorem norm_depOp_le (n : ℕ) : ‖(depOp n : Op d L)‖ ≤ n * √((d : ℝ) ^ L) := by
  have h := hs_depOp_le (d := d) (L := L) n
  rw [← frobenius_sq] at h
  have hD : (0 : ℝ) ≤ (d : ℝ) ^ L := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hD]
  exact h

theorem norm_bond_le (l : ℕ) : ‖(bond l : Op d L)‖ ≤ d * √((d : ℝ) ^ L) := by
  have h := hs_bond_le (d := d) (L := L) l
  rw [← frobenius_sq] at h
  have hD : (0 : ℝ) ≤ (d : ℝ) ^ L := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hD]
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0; simpa using h
  · have h1 : (1 : ℝ) ≤ d := by exact_mod_cast h0
    nlinarith

/-- The time derivative of the pairing of the evolved depth with the energy current. -/
theorem hasDerivAt_depth_current {p : ℕ} (hL : L = p + 3) (n : ℕ) (u : ℝ) :
    HasDerivAt (fun s => (trace (evo (tlH d L) s (depOp n) * (Complex.I • (cur (p + 1) : Op d L)))).re)
      (2 * (trace (evo (tlH d L) u (depOp n) * ((bond (p + 1) : Op d L) - bond 0))).re) u := by
  have h0 := hasDerivAt_re_trace_mul (hasDerivAt_evo (tlH d L) (depOp n) u)
    (Complex.I • (cur (p + 1) : Op d L))
  have hl := lie_tlH_cur (d := d) (L := L) (p + 1) (by omega)
  rw [Ring.lie_def] at hl
  set Y := evo (tlH d L) u (depOp n) with hY
  have e : trace (evo (tlH d L) u (Complex.I • (tlH d L * depOp n - depOp n * tlH d L)) *
      (Complex.I • (cur (p + 1) : Op d L))) = 2 * trace (Y * ((bond (p + 1) : Op d L) - bond 0)) := by
    calc trace (evo (tlH d L) u (Complex.I • (tlH d L * depOp n - depOp n * tlH d L)) *
          (Complex.I • (cur (p + 1) : Op d L)))
        = trace (Y * (tlH d L * cur (p + 1) - cur (p + 1) * tlH d L)) := by
          rw [evo_commutator, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
            neg_one_smul, trace_neg, Matrix.sub_mul, trace_sub, Matrix.mul_sub, trace_sub,
            Matrix.mul_assoc (tlH d L), trace_mul_comm (tlH d L)]
          simp only [Matrix.mul_assoc]
          ring
      _ = 2 * trace (Y * ((bond (p + 1) : Op d L) - bond 0)) := by
          rw [hl, Matrix.mul_smul, trace_smul, smul_eq_mul]
  refine h0.congr_deriv ?_
  rw [e, Complex.mul_re]
  simp

/-- The depth of the walk at time `n` spreads at least like `t/√L` under the dynamics, as long as
the two ends of the chain are outside the light cone of the middle (the lower bound of
thm:singlet-bond; the mechanism is the conservation of the energy current,
lem:energy-current). -/
theorem depth_spread_of_nonneg (hd : 2 ≤ d) {n r : ℕ} (hr1 : r + 3 ≤ n) (hr2 : n + r + 3 ≤ L)
    {t : ℝ} (ht : 0 ≤ t)
    (hε : (n : ℝ) * d * Real.exp (40 * d * t) / 4 ^ (r + 1) ≤ vel d / (2 * d)) :
    vel d ^ 2 * t ^ 2 ≤
      3 * (d : ℝ) ^ 5 * L * (hs (evo (tlH d L) t (depOp n) - depOp n) / (d : ℝ) ^ L) := by
  obtain ⟨p, hL⟩ : ∃ p, L = p + 3 := ⟨L - 3, by omega⟩
  have hd0 : (0 : ℝ) < d := by positivity
  have hD : (0 : ℝ) < (d : ℝ) ^ L := by positivity
  have hH : (tlH d L)ᴴ = tlH d L := tlH_conjTranspose
  set B : Op d L := depOp n with hB
  set K : Op d L := Complex.I • (cur (p + 1) : Op d L) with hK
  set φ : ℝ → ℝ := fun s => (trace (evo (tlH d L) s B * K)).re with hφ
  have hφ' : ∀ u, HasDerivAt φ
      (2 * (trace (evo (tlH d L) u B * ((bond (p + 1) : Op d L) - bond 0))).re) u :=
    fun u => hasDerivAt_depth_current hL n u
  have hv := vel_nonneg hd
  -- the derivative is bounded below inside the light cone
  have hlow : ∀ u, |u| ≤ t → 2 * (vel d / d * (d : ℝ) ^ L) ≤
      2 * (trace (evo (tlH d L) u B * ((bond (p + 1) : Op d L) - bond 0))).re := by
    intro u hu
    have hg := trace_gap (L := L) hd (m := p + 1) (n := n) (by omega) (by omega) (by omega)
    have hlast := re_trace_evo_window (L := L) (d := d) (a := p) (b := p + 2) (r := r) (c := 5)
      (by omega) (by omega) (by omega) (by omega) (depOp_conjTranspose n)
      (A := bond (p + 1)) (fun l hl => bond_commute' (by omega))
      (fun l h1 h2 => bond_commute_depOp (by omega)) u
    have hfirst := re_trace_evo_window (L := L) (d := d) (a := 0) (b := 1) (r := r) (c := 5)
      (by omega) (by omega) (by omega) (by omega) (depOp_conjTranspose n)
      (A := bond 0) (fun l hl => bond_commute' (by omega))
      (fun l h1 h2 => bond_commute_depOp (by omega)) u
    have hS : √((d : ℝ) ^ L) * √((d : ℝ) ^ L) = (d : ℝ) ^ L := Real.mul_self_sqrt hD.le
    have hS0 : 0 ≤ √((d : ℝ) ^ L) := Real.sqrt_nonneg _
    have herr : ∀ l : ℕ, ‖B‖ * (‖(bond l : Op d L)‖ * Real.exp (8 * d * (5 : ℕ) * |u|) / 4 ^ (r + 1)) ≤
        vel d / (2 * d) * (d : ℝ) ^ L := by
      intro l
      have h1 := norm_depOp_le (d := d) (L := L) n
      have h2 := norm_bond_le (d := d) (L := L) l
      have h3 : Real.exp (8 * d * (5 : ℕ) * |u|) ≤ Real.exp (40 * d * t) := by
        apply Real.exp_le_exp.2
        push_cast
        nlinarith [abs_nonneg u]
      have h4 : (0 : ℝ) < 4 ^ (r + 1) := by positivity
      have h5 : ‖B‖ * ‖(bond l : Op d L)‖ ≤ n * d * (d : ℝ) ^ L := by
        calc ‖B‖ * ‖(bond l : Op d L)‖ ≤ (n * √((d : ℝ) ^ L)) * (d * √((d : ℝ) ^ L)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = n * d * (d : ℝ) ^ L := by
              rw [show (n : ℝ) * √((d : ℝ) ^ L) * (d * √((d : ℝ) ^ L)) =
                n * d * (√((d : ℝ) ^ L) * √((d : ℝ) ^ L)) by ring, hS]
      calc ‖B‖ * (‖(bond l : Op d L)‖ * Real.exp (8 * d * (5 : ℕ) * |u|) / 4 ^ (r + 1))
          = (‖B‖ * ‖(bond l : Op d L)‖) * (Real.exp (8 * d * (5 : ℕ) * |u|) / 4 ^ (r + 1)) := by ring
        _ ≤ (n * d * (d : ℝ) ^ L) * (Real.exp (40 * d * t) / 4 ^ (r + 1)) :=
            mul_le_mul h5 (div_le_div_of_nonneg_right h3 h4.le) (by positivity) (by positivity)
        _ = (n * d * Real.exp (40 * d * t) / 4 ^ (r + 1)) * (d : ℝ) ^ L := by ring
        _ ≤ vel d / (2 * d) * (d : ℝ) ^ L := mul_le_mul_of_nonneg_right hε hD.le
    have e1 := (abs_le.1 (hlast.trans (herr _))).1
    have e2 := (abs_le.1 (hfirst.trans (herr _))).2
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re]
    rw [Matrix.mul_sub, trace_sub, Complex.sub_re] at hg
    have e3 : vel d / d * (d : ℝ) ^ L = 2 * (vel d / (2 * d) * (d : ℝ) ^ L) := by
      field_simp
    have e4 : 2 * vel d / d * (d : ℝ) ^ L = 4 * (vel d / (2 * d) * (d : ℝ) ^ L) := by
      field_simp; ring
    rw [e3]
    rw [e4] at hg
    linarith
  -- mean value inequality
  have hmv := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (0 : ℝ) t)
    (f := φ) (fun x _ => (hφ' x).continuousAt.continuousWithinAt)
    (fun x _ => (hφ' x).differentiableAt.differentiableWithinAt)
    (C := 2 * (vel d / d * (d : ℝ) ^ L))
    (fun x hx => by
      rw [interior_Icc] at hx
      rw [(hφ' x).deriv]
      exact hlow x (by rw [abs_of_pos hx.1]; exact hx.2.le))
    0 (Set.left_mem_Icc.2 ht) t (Set.right_mem_Icc.2 ht) ht
  rw [sub_zero] at hmv
  -- the change of the pairing is bounded by the spread of the depth
  have hBh : (evo (tlH d L) t B - B)ᴴ = evo (tlH d L) t B - B := by
    rw [conjTranspose_sub, evo_conjTranspose hH, hB, depOp_conjTranspose]
  have hdiff : φ t - φ 0 = (trace ((evo (tlH d L) t B - B)ᴴ * K)).re := by
    rw [hBh, hφ]
    simp only [evo_zero_time]
    rw [Matrix.sub_mul, trace_sub, Complex.sub_re]
  have hcs := abs_re_trace_le (evo (tlH d L) t B - B) K
  rw [← hdiff, hK, norm_I_smul] at hcs
  have hup : 2 * (vel d / d * (d : ℝ) ^ L) * t ≤
      ‖evo (tlH d L) t B - B‖ * ‖(cur (p + 1) : Op d L)‖ := hmv.trans ((le_abs_self _).trans hcs)
  have hcur := hs_cur_le (d := d) (L := L) (p + 1)
  have hsq : (2 * (vel d / d * (d : ℝ) ^ L) * t) ^ 2 ≤
      hs (evo (tlH d L) t B - B) * hs (cur (p + 1) : Op d L) := by
    rw [← frobenius_sq, ← frobenius_sq, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hup 2
  have hh := hs_nonneg (evo (tlH d L) t B - B)
  have hsq2 : (2 * (vel d / d * (d : ℝ) ^ L) * t) ^ 2 ≤
      hs (evo (tlH d L) t B - B) * (12 * (d : ℝ) ^ 3 * ((p + 1 : ℕ) : ℝ) * (d : ℝ) ^ L) :=
    hsq.trans (mul_le_mul_of_nonneg_left hcur hh)
  have hpL : ((p + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast (show p + 1 ≤ L by omega)
  have e5 : (2 * (vel d / d * (d : ℝ) ^ L) * t) ^ 2 * (d : ℝ) ^ 2 =
      4 * (vel d ^ 2 * t ^ 2) * ((d : ℝ) ^ L) ^ 2 := by
    field_simp
    ring
  have h6 : 4 * (vel d ^ 2 * t ^ 2) * ((d : ℝ) ^ L) ^ 2 ≤
      hs (evo (tlH d L) t B - B) * (12 * (d : ℝ) ^ 3 * L * (d : ℝ) ^ L) * (d : ℝ) ^ 2 := by
    rw [← e5]
    refine mul_le_mul_of_nonneg_right (hsq2.trans (mul_le_mul_of_nonneg_left ?_ hh)) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpL (by positivity)) hD.le
  have h7 : vel d ^ 2 * t ^ 2 * (d : ℝ) ^ L ≤
      3 * (d : ℝ) ^ 5 * L * hs (evo (tlH d L) t B - B) := by
    refine le_of_mul_le_mul_right ?_ hD
    nlinarith
  rw [← mul_div_assoc, le_div_iff₀ hD]
  exact h7

theorem depth_spread (hd : 2 ≤ d) {n r : ℕ} (hr1 : r + 3 ≤ n) (hr2 : n + r + 3 ≤ L) (t : ℝ)
    (hε : (n : ℝ) * d * Real.exp (40 * d * |t|) / 4 ^ (r + 1) ≤ vel d / (2 * d)) :
    vel d ^ 2 * t ^ 2 ≤
      3 * (d : ℝ) ^ 5 * L * (hs (evo (tlH d L) t (depOp n) - depOp n) / (d : ℝ) ^ L) := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at hε
    exact depth_spread_of_nonneg hd hr1 hr2 ht hε
  · rw [abs_of_nonpos ht] at hε
    have h := depth_spread_of_nonneg (L := L) hd hr1 hr2 (t := -t) (by linarith) hε
    rwa [hs_evo_sub_neg tlH_conjTranspose, neg_sq] at h

end Kpz.Singlet
