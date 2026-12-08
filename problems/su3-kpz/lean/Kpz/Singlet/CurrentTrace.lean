import Kpz.Singlet.InfiniteChain
import Kpz.Singlet.Current
import Kpz.CurrentBound.Gram

/-! # Partial traces of the energy current (lem:energy-current (ii), (iii))

On the open chain, `𝓔_l = i[e_l, e_{l+1}]` (`I • cm l`), `C_{l+1} = [e_l, [e_{l+1}, e_{l+2}]]`
(`cc l`) and `ē_l = e_l - d⁻¹` have vanishing normalized partial traces over the leftmost and the
rightmost site of their supports (lem:energy-current (ii)). The partial trace over site `k` is
`(siteMU k).ptr`. Since `tr(XY) = tr(ptr_k(X) Y)` whenever `Y` commutes with site `k`, this gives
the orthogonality relations of lem:energy-current (iii): distinct translates of `𝓔_l`, of `ē_l`
and of `C_l` are orthogonal (`e_m - d⁻¹ ⊥ C_l` is `Kpz.Singlet.bond_sub_cc_orth`). -/

noncomputable section

open Matrix Finset Kpz.Lax

namespace Kpz.Singlet

variable {d L : ℕ} [NeZero d]

attribute [local instance 100] LieRing.ofAssociativeRing

omit [NeZero d] in
/-- `Σ_{a,b} (d⁻¹ tr E^{ab}) E^{ab}_j = d⁻¹`. -/
theorem sum_ptr_single (j : Fin L) :
    ∑ a, ∑ b, (((d : ℂ)⁻¹ * trace (Matrix.single a b (1 : ℂ))) •
      loc j (Matrix.single a b (1 : ℂ)) : Op d L) = (d : ℂ)⁻¹ • 1 := by
  have htr : ∀ a b : Fin d, trace (Matrix.single a b (1 : ℂ)) = if a = b then 1 else 0 := by
    intro a b
    split_ifs with hab
    · subst hab; exact Matrix.trace_single_eq_same (i := a) (c := (1 : ℂ))
    · exact Matrix.trace_single_eq_of_ne (i := a) (j := b) (c := (1 : ℂ)) hab
  simp only [htr, mul_ite, mul_one, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [← Finset.smul_sum, ← loc_sum, ← loc_one j]
  congr 2
  exact sum_eu_diag

/-- lem:energy-current (ii): the partial trace of `e_l` over its right site is `d⁻¹`. -/
theorem ptr_bond_right {l : ℕ} (h : l + 1 < L) :
    (siteMU (⟨l + 1, h⟩ : Fin L)).ptr (bond l : Op d L) = (d : ℂ)⁻¹ • 1 := by
  have hij : (⟨l, by omega⟩ : Fin L) ≠ ⟨l + 1, h⟩ := by simp
  rw [bond_of_lt h, tl_eq_singletBond, singletBond_eq_sum 1 hij]
  simp only [MU.ptr_sum, MU.ptr_smul, Kpz.CurrentBound.ptr_loc_loc_right hij, conjTranspose_one]
  simp [Matrix.one_apply]
  exact sum_ptr_single _

/-- lem:energy-current (ii): the partial trace of `e_l` over its left site is `d⁻¹`. -/
theorem ptr_bond_left {l : ℕ} (h : l + 1 < L) :
    (siteMU (⟨l, by omega⟩ : Fin L)).ptr (bond l : Op d L) = (d : ℂ)⁻¹ • 1 := by
  have hij : (⟨l, by omega⟩ : Fin L) ≠ ⟨l + 1, h⟩ := by simp
  rw [bond_of_lt h, tl_eq_singletBond, singletBond_eq_sum 1 hij]
  simp only [MU.ptr_sum, MU.ptr_smul, Kpz.CurrentBound.ptr_loc_loc_left hij, conjTranspose_one]
  simp [Matrix.one_apply]
  exact sum_ptr_single _

/-- `e_l` commutes with the matrix units of every site outside `{l, l+1}`. -/
theorem comm_bond {l : ℕ} (k : Fin L) (h0 : k.val ≠ l) (h1 : k.val ≠ l + 1) :
    (siteMU k).Comm (bond l : Op d L) := by
  by_cases h : l + 1 < L
  · have hij : (⟨l, by omega⟩ : Fin L) ≠ ⟨l + 1, h⟩ := by simp
    rw [bond_of_lt h, tl_eq_singletBond, singletBond_eq_sum 1 hij]
    refine (siteMU k).comm_sum _ fun a _ => (siteMU k).comm_sum _ fun b _ =>
      (siteMU k).comm_sum _ fun c _ => (siteMU k).comm_sum _ fun e _ => ?_
    refine (siteMU k).comm_smul _ ((siteMU k).comm_mul (comm_loc_of_ne ?_ _) (comm_loc_of_ne ?_ _))
    · intro e; apply h0; rw [← e]
    · intro e; apply h1; rw [← e]
  · rw [bond_of_ge (by omega)]
    intro a b
    simp

/-- `[e_l, e_{l+1}]` commutes with the matrix units of every site outside `{l, l+1, l+2}`. -/
theorem comm_cm {l : ℕ} (k : Fin L) (h0 : k.val ≠ l) (h1 : k.val ≠ l + 1) (h2 : k.val ≠ l + 2) :
    (siteMU k).Comm (cm l : Op d L) := by
  unfold cm
  rw [Ring.lie_def]
  exact (siteMU k).comm_sub ((siteMU k).comm_mul (comm_bond k h0 h1) (comm_bond k h1 h2))
    ((siteMU k).comm_mul (comm_bond k h1 h2) (comm_bond k h0 h1))

/-- `C_{l+1}` commutes with the matrix units of every site outside `{l, …, l+3}`. -/
theorem comm_cc {l : ℕ} (k : Fin L) (h0 : k.val ≠ l) (h1 : k.val ≠ l + 1) (h2 : k.val ≠ l + 2)
    (h3 : k.val ≠ l + 3) : (siteMU k).Comm (cc l : Op d L) := by
  unfold cc
  rw [Ring.lie_def]
  exact (siteMU k).comm_sub ((siteMU k).comm_mul (comm_bond k h0 h1) (comm_cm k h1 h2 h3))
    ((siteMU k).comm_mul (comm_cm k h1 h2 h3) (comm_bond k h0 h1))

/-- lem:energy-current (ii): the partial trace of `[e_l, e_{l+1}]` over its leftmost site
vanishes. -/
theorem ptr_cm_left {l : ℕ} (h : l + 2 < L) :
    (siteMU (⟨l, by omega⟩ : Fin L)).ptr (cm l : Op d L) = 0 := by
  have hc := comm_bond (d := d) (l := l + 1) (⟨l, by omega⟩ : Fin L)
      (by simp only [ne_eq]; omega) (by simp only [ne_eq]; omega)
  unfold cm
  rw [Ring.lie_def, MU.ptr_sub, (siteMU _).ptr_mul_right hc, (siteMU _).ptr_mul_left hc,
    ptr_bond_left (by omega), smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
    sub_self]

/-- lem:energy-current (ii): the partial trace of `[e_l, e_{l+1}]` over its rightmost site
vanishes. -/
theorem ptr_cm_right {l : ℕ} (h : l + 2 < L) :
    (siteMU (⟨l + 2, h⟩ : Fin L)).ptr (cm l : Op d L) = 0 := by
  have hc := comm_bond (d := d) (l := l) (⟨l + 2, h⟩ : Fin L)
      (by simp only [ne_eq]; omega) (by simp only [ne_eq]; omega)
  unfold cm
  rw [Ring.lie_def, MU.ptr_sub, (siteMU _).ptr_mul_left hc, (siteMU _).ptr_mul_right hc,
    ptr_bond_right (l := l + 1) h, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
    sub_self]

/-- lem:energy-current (ii) for `𝓔_l = i[e_l, e_{l+1}]`, leftmost site. -/
theorem ptr_energyCurrent_left {l : ℕ} (h : l + 2 < L) :
    (siteMU (⟨l, by omega⟩ : Fin L)).ptr (Complex.I • cm l : Op d L) = 0 := by
  rw [MU.ptr_smul, ptr_cm_left h, smul_zero]

/-- lem:energy-current (ii) for `𝓔_l = i[e_l, e_{l+1}]`, rightmost site. -/
theorem ptr_energyCurrent_right {l : ℕ} (h : l + 2 < L) :
    (siteMU (⟨l + 2, h⟩ : Fin L)).ptr (Complex.I • cm l : Op d L) = 0 := by
  rw [MU.ptr_smul, ptr_cm_right h, smul_zero]

/-- lem:energy-current (ii): the partial trace of `C_{l+1} = [e_l, [e_{l+1}, e_{l+2}]]` over its
leftmost site vanishes. -/
theorem ptr_cc_left {l : ℕ} (h : l + 3 < L) :
    (siteMU (⟨l, by omega⟩ : Fin L)).ptr (cc l : Op d L) = 0 := by
  have hc := comm_cm (d := d) (l := l + 1) (⟨l, by omega⟩ : Fin L)
      (by simp only [ne_eq]; omega) (by simp only [ne_eq]; omega) (by simp only [ne_eq]; omega)
  unfold cc
  rw [Ring.lie_def, MU.ptr_sub, (siteMU _).ptr_mul_right hc, (siteMU _).ptr_mul_left hc,
    ptr_bond_left (by omega), smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
    sub_self]

/-- lem:energy-current (ii): the partial trace of `C_{l+1} = [e_l, [e_{l+1}, e_{l+2}]]` over its
rightmost site vanishes. -/
theorem ptr_cc_right {l : ℕ} (h : l + 3 < L) :
    (siteMU (⟨l + 3, h⟩ : Fin L)).ptr (cc l : Op d L) = 0 := by
  have hc := comm_bond (d := d) (l := l) (⟨l + 3, h⟩ : Fin L)
      (by simp only [ne_eq]; omega) (by simp only [ne_eq]; omega)
  unfold cc
  rw [Ring.lie_def, MU.ptr_sub, (siteMU _).ptr_mul_left hc, (siteMU _).ptr_mul_right hc,
    ptr_cm_right (l := l + 1) h, Matrix.mul_zero, Matrix.zero_mul, sub_self]

omit [NeZero d] in
theorem ofReal_one_div_nat : (((1 / d : ℝ)) : ℂ) = (d : ℂ)⁻¹ := by
  push_cast; ring

/-- lem:energy-current (ii): the partial trace of `ē_l = e_l - d⁻¹` over its left site
vanishes. -/
theorem ptr_bond_sub_left {l : ℕ} (h : l + 1 < L) :
    (siteMU (⟨l, by omega⟩ : Fin L)).ptr
      ((bond l : Op d L) - (((1 / d : ℝ) : ℂ)) • (1 : Op d L)) = 0 := by
  rw [MU.ptr_sub, MU.ptr_smul, (siteMU _).ptr_of_comm (siteMU _).comm_one, ptr_bond_left h,
    ofReal_one_div_nat, sub_self]

/-- lem:energy-current (ii): the partial trace of `ē_l = e_l - d⁻¹` over its right site
vanishes. -/
theorem ptr_bond_sub_right {l : ℕ} (h : l + 1 < L) :
    (siteMU (⟨l + 1, h⟩ : Fin L)).ptr
      ((bond l : Op d L) - (((1 / d : ℝ) : ℂ)) • (1 : Op d L)) = 0 := by
  rw [MU.ptr_sub, MU.ptr_smul, (siteMU _).ptr_of_comm (siteMU _).comm_one, ptr_bond_right h,
    ofReal_one_div_nat, sub_self]

/-- `tr(XY) = 0` if `X` has vanishing partial trace over a site with which `Y` commutes. -/
theorem trace_mul_eq_zero_of_ptr {k : Fin L} {X Y : Op d L} (hX : (siteMU k).ptr X = 0)
    (hY : (siteMU k).Comm Y) : trace (X * Y) = 0 := by
  rw [← (siteMU k).trace_ptr, (siteMU k).ptr_mul_right hY, hX, Matrix.zero_mul, trace_zero]

/-- lem:energy-current (iii): distinct translates of `𝓔_l` are orthogonal (the full inner
product; `Kpz.Singlet.cm_orth_of_lt` is its real part). -/
theorem trace_cm_orth {l m : ℕ} (hlm : l ≠ m) (hl : l + 2 < L) (hm : m + 2 < L) :
    trace ((cm l : Op d L)ᴴ * cm m) = 0 := by
  rw [cm_conjTranspose, Matrix.neg_mul, trace_neg, neg_eq_zero]
  rcases Nat.lt_or_gt_of_ne hlm with h | h
  · refine trace_mul_eq_zero_of_ptr (ptr_cm_left hl) (comm_cm _ ?_ ?_ ?_) <;>
      simp only [ne_eq] <;> omega
  · rw [trace_mul_comm]
    refine trace_mul_eq_zero_of_ptr (ptr_cm_left hm) (comm_cm _ ?_ ?_ ?_) <;>
      simp only [ne_eq] <;> omega

/-- lem:energy-current (iii): `ē_l ⊥ ē_m` for `l ≠ m`. -/
theorem bond_sub_orth {l m : ℕ} (hlm : l ≠ m) (hl : l + 1 < L) (hm : m + 1 < L) :
    trace (((bond l : Op d L) - (((1 / d : ℝ) : ℂ)) • (1 : Op d L))ᴴ *
      ((bond m : Op d L) - (((1 / d : ℝ) : ℂ)) • (1 : Op d L))) = 0 := by
  rw [bond_sub_conjTranspose]
  have hcomm : ∀ (k : Fin L) (n : ℕ), k.val ≠ n → k.val ≠ n + 1 →
      (siteMU k).Comm ((bond n : Op d L) - (((1 / d : ℝ) : ℂ)) • (1 : Op d L)) :=
    fun k n h0 h1 => (siteMU k).comm_sub (comm_bond k h0 h1)
      ((siteMU k).comm_smul _ (siteMU k).comm_one)
  rcases Nat.lt_or_gt_of_ne hlm with h | h
  · refine trace_mul_eq_zero_of_ptr (ptr_bond_sub_left hl) (hcomm _ m ?_ ?_) <;>
      simp only [ne_eq] <;> omega
  · rw [trace_mul_comm]
    refine trace_mul_eq_zero_of_ptr (ptr_bond_sub_left hm) (hcomm _ l ?_ ?_) <;>
      simp only [ne_eq] <;> omega

/-- lem:energy-current (iii): `C_l ⊥ C_m` for `l ≠ m`. -/
theorem cc_orth {l m : ℕ} (hlm : l ≠ m) (hl : l + 3 < L) (hm : m + 3 < L) :
    trace ((cc l : Op d L)ᴴ * cc m) = 0 := by
  rw [cc_conjTranspose]
  rcases Nat.lt_or_gt_of_ne hlm with h | h
  · refine trace_mul_eq_zero_of_ptr (ptr_cc_left hl) (comm_cc _ ?_ ?_ ?_ ?_) <;>
      simp only [ne_eq] <;> omega
  · rw [trace_mul_comm]
    refine trace_mul_eq_zero_of_ptr (ptr_cc_left hm) (comm_cc _ ?_ ?_ ?_ ?_) <;>
      simp only [ne_eq] <;> omega

end Kpz.Singlet
