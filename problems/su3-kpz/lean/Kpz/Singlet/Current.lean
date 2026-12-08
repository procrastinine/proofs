import Kpz.Singlet.Energy

/-! The energy current of the Temperley--Lieb chain (lem:energy-current,
lem:overlap).

With `[e_l, e_{l+1}]` the local energy current (the manuscript's `𝓔_l` is `i` times it) and
`C = [e_l, [e_{l+1}, e_{l+2}]]`, this file proves

* lem:energy-current (i): `[e_l + e_{l+1}, [e_l, e_{l+1}]] = 2 (e_{l+1} - e_l)`,
  `[e_{l+2}, [e_l, e_{l+1}]] = -C`, the open-chain identity `[H, 𝓔] = 2i (e_last - e_first)` and
  the local continuity equation `[H, [e_l, e_{l+1}]] = 2 (e_{l+1} - e_l) + C_l - C_{l+1}` in the
  interior of the chain;
* lem:energy-current (iii): the normalized Hilbert--Schmidt norms `‖𝓔_l‖² = 2 (1 - d⁻²)`,
  `‖C_l‖² = 4 (1 - d⁻²)`, `‖e_l - d⁻¹‖² = 1 - d⁻²`, the orthogonality of distinct translates of
  `𝓔_l` and of `e_m - d⁻¹` to `C_l`, and `‖𝓔‖² = 2 (N - 2) (1 - d⁻²)` on the open chain of `N`
  sites;
* the two overlap formulas of lem:overlap, for an arbitrary operator `B`.

Squared norms are written with `hs A = tr(A* A)`, so the normalized values are multiplied by the
dimension `d ^ L`. -/

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.Frobenius

namespace Kpz.Singlet

variable {d L : ℕ}

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### lem:energy-current (i) -/

/-- The operator `[e_l, [e_{l+1}, e_{l+2}]]` (the manuscript's `C_{l+1}`). -/
def cc (l : ℕ) : Op d L := ⁅(bond l : Op d L), (cm (l + 1) : Op d L)⁆

/-- lem:energy-current (i): `[e_l + e_{l+1}, [e_l, e_{l+1}]] = 2 (e_{l+1} - e_l)`. -/
theorem lie_bond_add_cm {l : ℕ} (h : l + 2 < L) :
    ⁅(bond l + bond (l + 1) : Op d L), (cm l : Op d L)⁆ =
      (2 : ℂ) • ((bond (l + 1) : Op d L) - bond l) := by
  rw [add_lie]
  unfold cm
  exact lie_two_bonds (bond_mul_self l) (bond_mul_self (l + 1)) (bond_mul_succ_mul h)
    (bond_succ_mul_mul h)

/-- lem:energy-current (i): `[e_{l+2}, [e_l, e_{l+1}]] = -[e_l, [e_{l+1}, e_{l+2}]]`. -/
theorem lie_bond_cm (l : ℕ) : ⁅(bond (l + 2) : Op d L), (cm l : Op d L)⁆ = -cc l := by
  unfold cc cm
  exact eq_neg_of_add_eq_zero_left (lie_cross (bond_commute le_rfl))

/-- lem:energy-current (i), the local continuity equation of the energy current in the
interior of the chain: `[H, [e_l, e_{l+1}]] = 2 (e_{l+1} - e_l) + C_l - C_{l+1}`. -/
theorem lie_tlH_cm {l : ℕ} (h : l + 4 < L) :
    ⁅tlH d L, (cm (l + 1) : Op d L)⁆ =
      (2 : ℂ) • ((bond (l + 2) : Op d L) - bond (l + 1)) + (cc l - cc (l + 1)) := by
  obtain ⟨r, rfl⟩ : ∃ r, L = l + (4 + r) := ⟨L - l - 4, by omega⟩
  unfold tlH
  rw [sum_lie, Finset.sum_range_add, Finset.sum_range_add]
  have h1 : ∑ x ∈ range l, ⁅(bond x : Op d (l + (4 + r))), (cm (l + 1) : Op d (l + (4 + r)))⁆ = 0 :=
    Finset.sum_eq_zero fun x hx =>
      (commute_bond_cm (Or.inl (by have := Finset.mem_range.1 hx; omega))).lie_eq
  have h2 : ∑ x ∈ range r, ⁅(bond (l + (4 + x)) : Op d (l + (4 + r))),
      (cm (l + 1) : Op d (l + (4 + r)))⁆ = 0 :=
    Finset.sum_eq_zero fun x _ => (commute_bond_cm (Or.inr (by omega))).lie_eq
  have h3 := lie_bond_add_cm (d := d) (L := l + (4 + r)) (l := l + 1) (by omega)
  have h4 := lie_bond_cm (d := d) (L := l + (4 + r)) (l + 1)
  rw [add_lie] at h3
  rw [h1, h2, zero_add, add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero]
  rw [show l + 1 + 2 = l + 3 from rfl] at h4
  rw [show l + 1 + 1 = l + 2 from rfl] at h3
  rw [h4, ← h3]
  unfold cc
  abel

/-- lem:energy-current (i) on the open chain of `N = m + 2` sites, with the
manuscript's normalization `𝓔 = i Σ_l [e_l, e_{l+1}]`: `[H_N, 𝓔] = 2i (e_{N-1} - e_1)`. -/
theorem lie_tlH_energyCurrent (m : ℕ) (hL : L = m + 2) :
    ⁅tlH d L, (Complex.I • cur m : Op d L)⁆ =
      (2 * Complex.I) • ((bond m : Op d L) - bond 0) := by
  have h := lie_tlH_cur (d := d) (L := L) m hL
  rw [Ring.lie_def] at h ⊢
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, h, smul_smul, mul_comm]

/-! ### Traces of products of generators -/

theorem sum_ite_last (hd : 0 < d) {l : ℕ} (h : l + 1 < L) (G : Config d L → ℝ)
    (hG : ∀ w a, G (Function.update w ⟨l + 1, h⟩ a) = G w) :
    ∑ w : Config d L, G w * (if w ⟨l, by omega⟩ = w ⟨l + 1, h⟩ then 1 else 0) =
      (∑ w, G w) / d := by
  have h1 := avg_mul_eq_last hd h G hG
  unfold avg at h1
  have hD : (d : ℝ) ^ L ≠ 0 := by positivity
  rw [div_div, mul_comm ((d : ℝ) ^ L) (d : ℝ), ← div_div] at h1
  exact (div_left_inj₀ hD).1 h1

theorem sum_one_config : ∑ _w : Config d L, (1 : ℝ) = (d : ℝ) ^ L := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ, Nat.cast_pow]

theorem sum_ite_bond (hd : 0 < d) {l : ℕ} (h : l + 1 < L) :
    ∑ w : Config d L, (if w ⟨l, by omega⟩ = w ⟨l + 1, h⟩ then (1 : ℝ) else 0) =
      (d : ℝ) ^ L / d := by
  have h1 := sum_ite_last hd h (fun _ => (1 : ℝ)) (fun _ _ => rfl)
  rw [sum_one_config] at h1
  rw [← h1]
  exact Finset.sum_congr rfl fun w _ => (one_mul _).symm

/-- `tr e_l = d^{L-1}`. -/
theorem trace_bond (hd : 0 < d) {l : ℕ} (h : l + 1 < L) :
    trace (bond l : Op d L) = (((d : ℝ) ^ L / d : ℝ) : ℂ) := by
  rw [← sum_ite_bond hd h, Complex.ofReal_sum]
  unfold trace
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [diag_apply, bond_apply_self h]
  split_ifs <;> simp

/-- `tr (e_l e_m) = d^{L-2}` for disjoint bonds. -/
theorem trace_bond_mul_bond (hd : 0 < d) {l m : ℕ} (hlm : l + 2 ≤ m) (h : m + 1 < L) :
    trace ((bond l : Op d L) * bond m) = (((d : ℝ) ^ L / d / d : ℝ) : ℂ) := by
  have hl : l + 1 < L := by omega
  have h1 := sum_ite_last hd h
    (fun w : Config d L => if w ⟨l, by omega⟩ = w ⟨l + 1, hl⟩ then (1 : ℝ) else 0)
    (fun w a => by
      rw [Function.update_of_ne (by fin_omega), Function.update_of_ne (by fin_omega)])
  rw [sum_ite_bond hd hl] at h1
  rw [← h1, Complex.ofReal_sum]
  unfold trace
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [diag_apply, bond_of_lt hl, bond_of_lt h,
    tl_mul_tl_disjoint (by fin_omega) (by fin_omega) (by fin_omega) (by fin_omega) (by fin_omega)]
  by_cases a : w ⟨l, by omega⟩ = w ⟨l + 1, hl⟩ <;>
    by_cases b : w ⟨m, by omega⟩ = w ⟨m + 1, h⟩ <;> simp [a, b]

section Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem trace_mul_of_tl {a b : Matrix ι ι ℂ} {δ : ℂ} (haa : a * a = δ • a)
    (haba : a * b * a = a) : δ * trace (a * b) = trace a := by
  have h : trace (a * b * a) = δ * trace (a * b) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, haa, Matrix.smul_mul, trace_smul, smul_eq_mul]
  rw [← h, haba]

omit [DecidableEq ι] in
theorem trace_three_of_tl {a b c : Matrix ι ι ℂ} {δ : ℂ} (haa : a * a = δ • a)
    (haba : a * b * a = a) (hac : Commute a c) : δ * trace (a * b * c) = trace (a * c) := by
  have h1 : trace (a * (a * b * c)) = δ * trace (a * b * c) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, haa, Matrix.smul_mul, Matrix.smul_mul, trace_smul,
      smul_eq_mul]
  have h2 : trace (a * (a * b * c)) = trace (a * c) := by
    rw [trace_mul_comm, Matrix.mul_assoc (a * b), ← hac.eq, ← Matrix.mul_assoc, haba]
  rw [← h1, h2]

omit [DecidableEq ι] in
/-- `[a, b]² = ab + ba - δ (a + b)` for two neighbouring Temperley--Lieb generators. -/
theorem lie_mul_lie {a b : Matrix ι ι ℂ} {δ : ℂ} (haa : a * a = δ • a) (hbb : b * b = δ • b)
    (haba : a * b * a = a) (hbab : b * a * b = b) :
    (a * b - b * a) * (a * b - b * a) = a * b + b * a - δ • (a + b) := by
  have h1 : a * b * (a * b) = a * b := by rw [← Matrix.mul_assoc, haba]
  have h2 : a * b * (b * a) = δ • a := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc b b a, hbb, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, haba]
  have h3 : b * a * (a * b) = δ • b := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc a a b, haa, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.mul_assoc, hbab]
  have h4 : b * a * (b * a) = b * a := by rw [← Matrix.mul_assoc, hbab]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1, h2, h3, h4, smul_add]
  abel

/-- The squared norm of a sum of pairwise orthogonal terms. -/
theorem hs_sum_orth (x : ℕ → Matrix ι ι ℂ) (m : ℕ)
    (horth : ∀ l l', l < l' → l' < m → (trace ((x l)ᴴ * x l')).re = 0) :
    hs (∑ l ∈ range m, x l) = ∑ l ∈ range m, hs (x l) := by
  induction m with
  | zero => simp [hs]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hs_add,
      ih fun l l' h h' => horth l l' h (by omega), conjTranspose_sum, Finset.sum_mul, trace_sum,
      Complex.re_sum, Finset.sum_eq_zero fun l hl => horth l m (Finset.mem_range.1 hl) (by omega)]
    ring

end Algebra

/-- `tr (e_l e_{l+1}) = d^{L-2}`. -/
theorem trace_bond_mul_succ (hd : 0 < d) {l : ℕ} (h : l + 2 < L) :
    trace ((bond l : Op d L) * bond (l + 1)) = (((d : ℝ) ^ L / d / d : ℝ) : ℂ) := by
  have h1 := trace_mul_of_tl (bond_mul_self (d := d) (L := L) l) (bond_mul_succ_mul h)
  rw [trace_bond hd (by omega)] at h1
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Complex.ofReal_div ((d : ℝ) ^ L / d) d, Complex.ofReal_natCast, eq_div_iff hd', mul_comm]
  exact h1

/-- `tr (e_l e_{l+1} e_{l+2}) = d^{L-3}`. -/
theorem trace_bond_three (hd : 0 < d) {l : ℕ} (h : l + 3 < L) :
    trace ((bond l : Op d L) * bond (l + 1) * bond (l + 2)) =
      (((d : ℝ) ^ L / d / d / d : ℝ) : ℂ) := by
  have h1 := trace_three_of_tl (bond_mul_self (d := d) (L := L) l)
    (bond_mul_succ_mul (by omega)) (bond_commute (l := l) (m := l + 2) le_rfl)
  rw [trace_bond_mul_bond hd le_rfl h] at h1
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Complex.ofReal_div ((d : ℝ) ^ L / d / d) d, Complex.ofReal_natCast, eq_div_iff hd', mul_comm]
  exact h1

/-! ### lem:energy-current (iii) -/

/-- lem:energy-current (iii): `‖𝓔_l‖² = 2 (1 - d⁻²)`. -/
theorem hs_cm (hd : 0 < d) {l : ℕ} (h : l + 2 < L) :
    hs (cm l : Op d L) = 2 * (1 - 1 / (d : ℝ) ^ 2) * (d : ℝ) ^ L := by
  have e : (cm l : Op d L) * cm l = bond l * bond (l + 1) + bond (l + 1) * bond l -
      (d : ℂ) • (bond l + bond (l + 1)) := by
    unfold cm
    rw [Ring.lie_def]
    exact lie_mul_lie (bond_mul_self l) (bond_mul_self (l + 1)) (bond_mul_succ_mul h)
      (bond_succ_mul_mul h)
  unfold hs
  rw [cm_conjTranspose, Matrix.neg_mul, trace_neg, Complex.neg_re, e, trace_sub, trace_add,
    trace_smul, trace_add, trace_mul_comm (bond (l + 1)), trace_bond_mul_succ hd h,
    trace_bond hd (show l + 1 < L by omega), trace_bond hd (show l + 1 + 1 < L by omega)]
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  simp only [smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.natCast_re, Complex.natCast_im, Complex.add_im, Complex.ofReal_im]
  field_simp
  ring

/-- lem:energy-current (iii): `‖e_l - d⁻¹‖² = 1 - d⁻²`. -/
theorem hs_bond_sub (hd : 0 < d) {l : ℕ} (h : l + 1 < L) :
    hs ((bond l : Op d L) - (((1 / d : ℝ) : ℂ)) • (1 : Op d L)) =
      (1 - 1 / (d : ℝ) ^ 2) * (d : ℝ) ^ L := by
  set c : ℂ := ((1 / d : ℝ) : ℂ) with hc
  have hH : ((bond l : Op d L) - c • (1 : Op d L))ᴴ = bond l - c • 1 := by
    rw [conjTranspose_sub, conjTranspose_smul, bond_conjTranspose, conjTranspose_one, hc,
      Complex.star_def, Complex.conj_ofReal]
  have e : ((bond l : Op d L) - c • (1 : Op d L)) * (bond l - c • 1) =
      ((d : ℂ) - 2 * c) • bond l + (c * c) • 1 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, bond_mul_self]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    module
  have h1 : trace (1 : Op d L) = (((d : ℝ) ^ L : ℝ) : ℂ) := by
    rw [trace_one]
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
      Nat.cast_pow, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hs_of_hermitian hH, e, trace_add, trace_smul, trace_smul, trace_bond hd h, h1, hc]
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  simp only [smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_im, Complex.sub_im,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
  field_simp
  ring

/-- lem:energy-current (iii): neighbouring translates of `𝓔_l` are orthogonal. -/
theorem cm_orth_succ (hd : 0 < d) {l : ℕ} (h : l + 3 < L) :
    (trace ((cm l : Op d L)ᴴ * cm (l + 1))).re = 0 := by
  set a : Op d L := bond l with ha
  set b : Op d L := bond (l + 1) with hb
  set c : Op d L := bond (l + 2) with hc
  have hbb : b * b = (d : ℂ) • b := bond_mul_self (l + 1)
  have hbcb : b * c * b = b := bond_mul_succ_mul (l := l + 1) (by omega)
  have hbab : b * a * b = b := bond_succ_mul_mul (l := l) (by omega)
  have hac : Commute a c := bond_commute le_rfl
  have e : (a * b - b * a) * (b * c - c * b) =
      (d : ℂ) • (a * b * c) - a * b - b * c + b * a * (c * b) := by
    have h1 : a * b * (b * c) = (d : ℂ) • (a * b * c) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc b b c, hbb, Matrix.smul_mul, Matrix.mul_smul,
        ← Matrix.mul_assoc]
    have h2 : a * b * (c * b) = a * b := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc b c b, hbcb]
    have h3 : b * a * (b * c) = b * c := by rw [← Matrix.mul_assoc, hbab]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1, h2, h3]
    abel
  have t1 : trace (b * a * (c * b)) = (d : ℂ) * trace (a * b * c) := by
    rw [trace_mul_comm, Matrix.mul_assoc c b, ← Matrix.mul_assoc b b a, hbb, Matrix.smul_mul,
      Matrix.mul_smul, trace_smul, smul_eq_mul, trace_mul_comm c, Matrix.mul_assoc b a c, hac.eq,
      ← Matrix.mul_assoc, trace_mul_comm (b * c) a, ← Matrix.mul_assoc]
  have hcm : (cm l : Op d L)ᴴ * cm (l + 1) = -((a * b - b * a) * (b * c - c * b)) := by
    rw [cm_conjTranspose, Matrix.neg_mul]
    rfl
  rw [hcm, trace_neg, Complex.neg_re, e, trace_add, trace_sub, trace_sub, trace_smul, t1, ha, hb,
    hc, trace_bond_three hd h, trace_bond_mul_succ hd (show l + 2 < L by omega),
    trace_bond_mul_succ hd (show l + 1 + 2 < L by omega)]
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  simp only [smul_eq_mul, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_im]
  field_simp
  ring

/-- lem:energy-current (iii): distinct translates of `𝓔_l` are orthogonal. -/
theorem cm_orth_of_lt (hd : 0 < d) {l l' : ℕ} (h : l < l') (hl' : l' + 2 < L) :
    (trace ((cm l : Op d L)ᴴ * cm l')).re = 0 := by
  rcases Nat.lt_or_ge l' (l + 2) with h1 | h1
  · obtain rfl : l' = l + 1 := by omega
    exact cm_orth_succ hd (by omega)
  · exact cm_orth h1

/-- The squared norm of the energy current of the open chain of `N = m + 2` sites,
`‖𝓔‖² = 2 (N - 2) (1 - d⁻²)` (proof of lem:colour-chain). -/
theorem hs_cur (hd : 0 < d) (m : ℕ) (hL : L = m + 2) :
    hs (cur m : Op d L) = 2 * (1 - 1 / (d : ℝ) ^ 2) * m * (d : ℝ) ^ L := by
  unfold cur
  rw [hs_sum_orth (fun l => (cm l : Op d L)) m
    fun l l' h h' => cm_orth_of_lt hd h (by omega),
    Finset.sum_congr rfl fun l hl => hs_cm hd (show l + 2 < L by
      have := Finset.mem_range.1 hl; omega),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- `C = [e_l, [e_{l+1}, e_{l+2}]]` is Hermitian. -/
theorem cc_conjTranspose (l : ℕ) : (cc l : Op d L)ᴴ = cc l := by
  unfold cc
  rw [Ring.lie_def, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, bond_conjTranspose,
    cm_conjTranspose, Matrix.neg_mul, Matrix.mul_neg]
  abel

/-- lem:energy-current (iii): `‖C_l‖² = 4 (1 - d⁻²)`. -/
theorem hs_cc (hd : 0 < d) {l : ℕ} (h : l + 3 < L) :
    hs (cc l : Op d L) = 4 * (1 - 1 / (d : ℝ) ^ 2) * (d : ℝ) ^ L := by
  set p : Op d L := bond l with hp
  set a : Op d L := bond (l + 1) with ha
  set b : Op d L := bond (l + 2) with hb
  set A : Op d L := a * b - b * a with hA
  have hpp : p * p = (d : ℂ) • p := bond_mul_self l
  have hpap : p * a * p = p := bond_mul_succ_mul (l := l) (by omega)
  have hpb : Commute p b := bond_commute le_rfl
  have hAA : A * A = a * b + b * a - (d : ℂ) • (a + b) :=
    lie_mul_lie (bond_mul_self (l + 1)) (bond_mul_self (l + 2)) (bond_mul_succ_mul (l := l + 1) h)
      (bond_succ_mul_mul (l := l + 1) h)
  have hpAp : p * A * p = 0 := by
    rw [hA, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (p * a) b p,
      ← hpb.eq, ← Matrix.mul_assoc, hpap, ← Matrix.mul_assoc, hpb.eq, Matrix.mul_assoc (b * p),
      Matrix.mul_assoc b p, ← Matrix.mul_assoc p a p, hpap, sub_self]
  have hcc : (cc l : Op d L) = p * A - A * p := by
    unfold cc cm
    rw [Ring.lie_def, Ring.lie_def]
  have e : (p * A - A * p) * (p * A - A * p) =
      p * A * p * A - p * (A * A) * p - A * (p * p) * A + A * (p * A * p) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have t1 : trace (p * (A * A) * p) = (d : ℂ) * trace (p * (A * A)) := by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hpp, Matrix.smul_mul, trace_smul, smul_eq_mul]
  have t2 : trace (A * (p * p) * A) = (d : ℂ) * trace (p * (A * A)) := by
    rw [hpp, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, trace_mul_comm (A * p) A,
      ← Matrix.mul_assoc, trace_mul_comm (A * A) p]
  have t3 : trace (p * (b * a)) = trace (p * (a * b)) := by
    rw [← trace_transpose, transpose_mul, transpose_mul, hp, ha, hb, bond_transpose,
      bond_transpose, bond_transpose, trace_mul_comm]
  have t4 : trace (p * (a * b)) = (((d : ℝ) ^ L / d / d / d : ℝ) : ℂ) := by
    rw [← Matrix.mul_assoc, hp, ha, hb]
    exact trace_bond_three hd h
  have t5 : trace (p * (A * A)) = 2 * (((d : ℝ) ^ L / d / d / d : ℝ) : ℂ) -
      (d : ℂ) * (2 * (((d : ℝ) ^ L / d / d : ℝ) : ℂ)) := by
    rw [hAA, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_add, trace_sub,
      trace_add, trace_smul, trace_add, t3, t4, hp, ha, hb,
      trace_bond_mul_succ hd (show l + 2 < L by omega), trace_bond_mul_bond hd le_rfl h,
      smul_eq_mul]
    ring
  rw [hs_of_hermitian (cc_conjTranspose l), hcc, e, hpAp, Matrix.zero_mul, Matrix.mul_zero,
    add_zero, zero_sub, trace_sub, trace_neg, t1, t2, t5]
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_im, Complex.sub_im,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat]
  field_simp
  ring

/-- `tr C = 0`. -/
theorem trace_cc (l : ℕ) : trace (cc l : Op d L) = 0 := by
  unfold cc
  rw [Ring.lie_def, trace_sub, trace_mul_comm, sub_self]

/-- `tr(e_m C_l) = 0` for every bond `m`. -/
theorem trace_bond_mul_cc (hd : 0 < d) (m : ℕ) {l : ℕ} (h : l + 3 < L) :
    trace ((bond m : Op d L) * cc l) = 0 := by
  set p : Op d L := bond l with hp
  set a : Op d L := bond (l + 1) with ha
  set b : Op d L := bond (l + 2) with hb
  have hcc : (cc l : Op d L) = p * (a * b - b * a) - (a * b - b * a) * p := by
    unfold cc cm
    rw [Ring.lie_def, Ring.lie_def]
  rw [hcc]
  by_cases hm : m = l + 1
  · subst hm
    have haa : a * a = (d : ℂ) • a := bond_mul_self (l + 1)
    have hapa : a * p * a = a := bond_succ_mul_mul (l := l) (by omega)
    have haba : a * b * a = a := bond_mul_succ_mul (l := l + 1) h
    have hpb : Commute p b := bond_commute le_rfl
    have e : a * (p * (a * b - b * a) - (a * b - b * a) * p) =
        a * p * a * b - a * p * b * a - a * a * b * p + a * b * a * p := by noncomm_ring
    have t1 : trace (a * b * p) = (((d : ℝ) ^ L / d / d / d : ℝ) : ℂ) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hp, ha, hb]
      exact trace_bond_three hd h
    have t2 : trace (a * p * b * a) = (d : ℂ) * trace (a * b * p) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, haa, Matrix.smul_mul,
        Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.mul_assoc a p b, hpb.eq,
        ← Matrix.mul_assoc]
    have t3 : trace (a * a * b * p) = (d : ℂ) * trace (a * b * p) := by
      rw [haa, Matrix.smul_mul, Matrix.smul_mul, trace_smul, smul_eq_mul]
    have t4 : trace (a * p) = (((d : ℝ) ^ L / d / d : ℝ) : ℂ) := by
      rw [trace_mul_comm, hp, ha]
      exact trace_bond_mul_succ hd (by omega)
    have t5 : trace (a * b) = (((d : ℝ) ^ L / d / d : ℝ) : ℂ) := by
      rw [ha, hb]
      exact trace_bond_mul_succ hd (l := l + 1) h
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    rw [e, trace_add, trace_sub, trace_sub, hapa, haba, t2, t3, t1, t4, t5]
    push_cast
    field_simp
    ring
  · set c : Op d L := bond m with hc
    by_cases hm0 : m = l
    · have hcp : c = p := by rw [hc, hp, hm0]
      have e1 : trace (p * ((a * b - b * a) * p)) = trace (p * (p * (a * b - b * a))) := by
        rw [trace_mul_comm p ((a * b - b * a) * p), Matrix.mul_assoc,
          trace_mul_comm (a * b - b * a) (p * p), Matrix.mul_assoc]
      rw [hcp, Matrix.mul_sub, trace_sub, e1, sub_self]
    · rcases (show l + 2 ≤ m ∨ m + 1 ≤ l by omega) with h1 | h1
      · have hcp : Commute c p := bond_commute' (Or.inr h1)
        have e1 : trace (c * (p * (a * b - b * a))) = trace (p * c * (a * b - b * a)) := by
          rw [← Matrix.mul_assoc, hcp.eq]
        have e2 : trace (c * ((a * b - b * a) * p)) = trace (p * c * (a * b - b * a)) := by
          rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
        rw [Matrix.mul_sub, trace_sub, e1, e2, sub_self]
      · have hca : Commute c a := bond_commute' (Or.inl (by omega))
        have hcb : Commute c b := bond_commute' (Or.inl (by omega))
        have hcA : Commute c (a * b - b * a) :=
          (hca.mul_right hcb).sub_right (hcb.mul_right hca)
        have e1 : trace (c * (p * (a * b - b * a))) = trace (c * (a * b - b * a) * p) := by
          rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← hcA.eq]
        have e2 : trace (c * ((a * b - b * a) * p)) = trace (c * (a * b - b * a) * p) := by
          rw [Matrix.mul_assoc]
        rw [Matrix.mul_sub, trace_sub, e1, e2, sub_self]

theorem bond_sub_conjTranspose (l : ℕ) (c : ℝ) :
    ((bond l : Op d L) - (c : ℂ) • (1 : Op d L))ᴴ = bond l - (c : ℂ) • 1 := by
  rw [conjTranspose_sub, conjTranspose_smul, bond_conjTranspose, conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal]

/-- lem:energy-current (iii): `e_m - d⁻¹` is orthogonal to `C_l`. -/
theorem bond_sub_cc_orth (hd : 0 < d) (m : ℕ) {l : ℕ} (h : l + 3 < L) :
    trace (((bond m : Op d L) - (((1 / d : ℝ) : ℂ)) • (1 : Op d L))ᴴ * cc l) = 0 := by
  rw [bond_sub_conjTranspose, Matrix.sub_mul, trace_sub, trace_bond_mul_cc hd m h, Matrix.smul_mul,
    Matrix.one_mul, trace_smul, trace_cc, smul_zero, sub_zero]

/-- The squared norm of `2 (e_m - d⁻¹) - C_l`, which is `8 (1 - d⁻²)` (proof of thm:hidden). -/
theorem hs_two_bond_sub_cc (hd : 0 < d) {m l : ℕ} (hm : m + 1 < L) (h : l + 3 < L) :
    hs ((2 : ℂ) • ((bond m : Op d L) - (((1 / d : ℝ) : ℂ)) • (1 : Op d L)) - cc l) =
      8 * (1 - 1 / (d : ℝ) ^ 2) * (d : ℝ) ^ L := by
  set X : Op d L := (bond m : Op d L) - (((1 / d : ℝ) : ℂ)) • (1 : Op d L) with hX
  have h1 : hs ((2 : ℂ) • X) = 4 * hs X := by
    unfold hs
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul]
    have : star (2 : ℂ) = 2 := by simp
    rw [this, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have e : (2 : ℂ) * 2 = ((4 : ℝ) : ℂ) := by norm_num
    rw [e, Complex.re_ofReal_mul]
  have h2 : (trace (((2 : ℂ) • X)ᴴ * -cc l)).re = 0 := by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_neg, trace_smul, trace_neg,
      bond_sub_cc_orth hd m h]
    simp
  rw [sub_eq_add_neg, hs_add, hs_neg, h1, h2, hs_bond_sub hd hm, hs_cc hd h]
  ring

/-! ### lem:overlap -/

/-- lem:overlap, first formula, with `J_B = i [e_j, B]` and `𝓔_{j-1} = i [e_{j-1}, e_j]`:
`tr(J_B 𝓔_{j-1}) = 2 tr(B e_j) - d tr(B (e_{j-1} e_j + e_j e_{j-1}))`. -/
theorem overlap_left {j : ℕ} (h : j + 2 < L) (B : Op d L) :
    trace ((Complex.I • ⁅(bond (j + 1) : Op d L), B⁆) * (Complex.I • (cm j : Op d L))) =
      2 * trace (B * bond (j + 1)) -
        (d : ℂ) * trace (B * ((bond j : Op d L) * bond (j + 1) + bond (j + 1) * bond j)) := by
  set p : Op d L := bond j with hp
  set e : Op d L := bond (j + 1) with he
  have hee : e * e = (d : ℂ) • e := bond_mul_self (j + 1)
  have hepe : e * p * e = e := bond_succ_mul_mul h
  have h1 : trace ((e * B - B * e) * (p * e - e * p)) =
      trace (B * ((p * e - e * p) * e - e * (p * e - e * p))) := by
    rw [Matrix.sub_mul, trace_sub, Matrix.mul_assoc e B, trace_mul_comm e, Matrix.mul_assoc B,
      Matrix.mul_assoc B, ← trace_sub, ← Matrix.mul_sub]
  have h2 : (p * e - e * p) * e - e * (p * e - e * p) =
      (d : ℂ) • (p * e + e * p) - (2 : ℂ) • e := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc p e e, hee, ← Matrix.mul_assoc e p e,
      hepe, ← Matrix.mul_assoc e e p, hee, Matrix.mul_smul, Matrix.smul_mul]
    module
  unfold cm
  rw [Ring.lie_def, Ring.lie_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
    trace_smul, h1, h2, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, trace_sub, trace_smul,
    trace_smul]
  simp only [smul_eq_mul]
  ring

/-- lem:overlap, second formula:
`tr(J_B 𝓔_j) = d tr(B (e_j e_{j+1} + e_{j+1} e_j)) - 2 tr(B e_j)`. -/
theorem overlap_right {j : ℕ} (h : j + 2 < L) (B : Op d L) :
    trace ((Complex.I • ⁅(bond j : Op d L), B⁆) * (Complex.I • (cm j : Op d L))) =
      (d : ℂ) * trace (B * ((bond j : Op d L) * bond (j + 1) + bond (j + 1) * bond j)) -
        2 * trace (B * bond j) := by
  set e : Op d L := bond j with he
  set r : Op d L := bond (j + 1) with hr
  have hee : e * e = (d : ℂ) • e := bond_mul_self j
  have here : e * r * e = e := bond_mul_succ_mul h
  have h1 : trace ((e * B - B * e) * (e * r - r * e)) =
      trace (B * ((e * r - r * e) * e - e * (e * r - r * e))) := by
    rw [Matrix.sub_mul, trace_sub, Matrix.mul_assoc e B, trace_mul_comm e, Matrix.mul_assoc B,
      Matrix.mul_assoc B, ← trace_sub, ← Matrix.mul_sub]
  have h2 : (e * r - r * e) * e - e * (e * r - r * e) =
      (2 : ℂ) • e - (d : ℂ) • (e * r + r * e) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, here, Matrix.mul_assoc r e e, hee, ← Matrix.mul_assoc e e r,
      hee, ← Matrix.mul_assoc e r e, here, Matrix.mul_smul, Matrix.smul_mul]
    module
  unfold cm
  rw [Ring.lie_def, Ring.lie_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
    trace_smul, h1, h2, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, trace_sub, trace_smul,
    trace_smul]
  simp only [smul_eq_mul]
  ring

end Kpz.Singlet
