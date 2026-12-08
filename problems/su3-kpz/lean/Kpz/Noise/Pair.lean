import Kpz.Noise.Charge

/-! The exchange currents `F_{xy} = i P_{xy} (q_x - q_y)` (proof of thm:noise-diffusion).

For a diagonal charge, `F_{xy}` maps a product basis state to the state with the colours at `x`
and `y` exchanged, with the amplitude `i (q(w_x) - q(w_y))`. The operators `F_{xy}` for distinct
unordered pairs are orthogonal, `‖F_{xy}‖² = 2χ`, and each is orthogonal to all diagonal
operators. Consequently `‖Σ_{x,y} V(x,y) F_{xy}‖² ≤ 4χ Σ_{x,y} |V(x,y)|²` for every weight `V`. -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Noise

open HilbertSchmidt

variable {d L : ℕ}

theorem swapOp_comm (x y : Fin L) : (swapOp x y : Op d L) = swapOp y x := by
  unfold swapOp
  rw [Equiv.swap_comm]

theorem ip_swapOp_mul (x y : Fin L) (X Y : Op d L) :
    ip (swapOp x y * X) (swapOp x y * Y) = ip X Y := by
  unfold ip
  rw [conjTranspose_mul, swapOp_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (swapOp x y),
    swapOp_mul_self, Matrix.one_mul]

/-- The entrywise form of the inner product. -/
theorem ip_eq_sum (X Y : Op d L) :
    ip X Y = (∑ w, ∑ w', conj (X w w') * Y w w') / (d : ℂ) ^ L := by
  unfold ip ntrace
  congr 1
  rw [trace, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [conjTranspose_apply, Complex.star_def]

/-- The exchange current `F_{xy} = i P_{xy} (q_x - q_y)` of a diagonal charge. -/
def Fp (lam : Fin d → ℝ) (x y : Fin L) : Op d L :=
  Complex.I • (swapOp x y * (qd lam x - qd lam y))

theorem Fp_apply (lam : Fin d → ℝ) (x y : Fin L) (w w' : Config d L) :
    Fp lam x y w w' = if w ∘ Equiv.swap x y = w' then
      Complex.I * ((lam (w' x) : ℂ) - (lam (w' y) : ℂ)) else 0 := by
  unfold Fp qd
  rw [Matrix.smul_apply, swapOp_mul_apply, Matrix.sub_apply, diagonal_apply, diagonal_apply,
    smul_eq_mul]
  split_ifs with h
  · rw [h]
  · simp

theorem Fp_swap (lam : Fin d → ℝ) (x y : Fin L) : (Fp lam y x : Op d L) = -Fp lam x y := by
  unfold Fp
  rw [swapOp_comm y x, ← smul_neg, ← Matrix.mul_neg, neg_sub]

theorem Fp_self (lam : Fin d → ℝ) (x : Fin L) : (Fp lam x x : Op d L) = 0 := by
  unfold Fp
  rw [sub_self, Matrix.mul_zero, smul_zero]

theorem relabel_Fp (σ : Equiv.Perm (Fin L)) (lam : Fin d → ℝ) (x y : Fin L) :
    relabel σ (Fp lam x y : Op d L) = Fp lam (σ x) (σ y) := by
  unfold Fp
  rw [relabel_smul, relabel_mul, relabel_swapOp, relabel_sub, relabel_qd, relabel_qd]

/-- The currents are orthogonal to the diagonal operators. -/
theorem ip_diagonal_Fp (lam : Fin d → ℝ) (g : Config d L → ℂ) (x y : Fin L) :
    ip (diagonal g) (Fp lam x y) = 0 := by
  rw [ip_eq_sum]
  convert zero_div _
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun w' _ => ?_
  by_cases h : w = w'
  · subst h
    rw [Fp_apply]
    split_ifs with h1
    · have h2 := congrFun h1 x
      rw [Function.comp_apply, Equiv.swap_apply_left] at h2
      rw [h2, sub_self, mul_zero, mul_zero]
    · rw [mul_zero]
  · rw [diagonal_apply_ne _ h, map_zero, zero_mul]

theorem ip_Fp_self (lam : Fin d → ℝ) (hlam : ∑ a, lam a = 0) (x y : Fin L) :
    ip (Fp lam x y : Op d L) (Fp lam x y) = if x = y then 0 else 2 * (chiD lam : ℂ) := by
  by_cases h : x = y
  · subst h
    rw [Fp_self, ite_eq_left rfl, ← inner_eq_ip, inner_zero_left]
  · have hI : conj Complex.I * Complex.I = 1 := by rw [Complex.conj_I]; simp
    unfold Fp
    rw [ip_smul_left, ← inner_eq_ip, inner_smul_right, inner_eq_ip, ip_swapOp_mul, ← mul_assoc,
      hI, one_mul, ← inner_eq_ip, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [inner_eq_ip, ip_qd_qd lam hlam, ite_eq_left, ite_eq_right h,
      ite_eq_right (Ne.symm h)]
    ring

theorem ip_Fp_of_ne (lam : Fin d → ℝ) {x y x' y' : Fin L} (h1 : ¬(x = x' ∧ y = y'))
    (h2 : ¬(x = y' ∧ y = x')) : ip (Fp lam x y : Op d L) (Fp lam x' y') = 0 := by
  rw [ip_eq_sum]
  convert zero_div _
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun w' _ => ?_
  rw [Fp_apply, Fp_apply]
  split_ifs with h3 h4
  · -- `w'` is invariant under both transpositions composed
    have e : ∀ z, w' (Equiv.swap x y z) = w' (Equiv.swap x' y' z) := by
      intro z
      have a1 := congrFun h3 (Equiv.swap x y z)
      have a2 := congrFun h4 (Equiv.swap x' y' z)
      simp only [Function.comp_apply, Equiv.swap_apply_self] at a1 a2
      rw [← a1, ← a2]
    have key : w' x = w' y ∨ w' x' = w' y' := by
      by_cases hx' : x' = x
      · by_cases hy' : y' = x
        · right; rw [hx', hy']
        · by_cases hy'' : y' = y
          · exact absurd ⟨hx'.symm, hy''.symm⟩ h1
          · right
            have := e y'
            rw [Equiv.swap_apply_of_ne_of_ne hy' hy'', Equiv.swap_apply_right] at this
            exact this.symm
      · by_cases hx'' : x' = y
        · by_cases hy' : y' = y
          · right; rw [hx'', hy']
          · by_cases hy'' : y' = x
            · exact absurd ⟨hy''.symm, hx''.symm⟩ h2
            · right
              have := e y'
              rw [Equiv.swap_apply_of_ne_of_ne hy'' hy', Equiv.swap_apply_right] at this
              exact this.symm
        · right
          have := e x'
          rw [Equiv.swap_apply_of_ne_of_ne hx' hx'', Equiv.swap_apply_left] at this
          exact this
    rcases key with k | k
    · rw [k, sub_self, mul_zero, map_zero, zero_mul]
    · rw [k, sub_self, mul_zero, mul_zero]
  · rw [mul_zero]
  · rw [map_zero, zero_mul]
  · rw [mul_zero]

/-- The Gram matrix of the currents (proof of thm:noise-diffusion): distinct unordered pairs are orthogonal and
`‖F_{xy}‖² = 2χ`. -/
theorem ip_Fp_Fp (lam : Fin d → ℝ) (hlam : ∑ a, lam a = 0) (p p' : Fin L × Fin L) :
    ip (Fp lam p.1 p.2 : Op d L) (Fp lam p'.1 p'.2)
      = 2 * (chiD lam : ℂ) * ((if p = p' then 1 else 0) - (if p.swap = p' then 1 else 0)) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := p'
  simp only [Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases h1 : x = x' ∧ y = y'
  · obtain ⟨rfl, rfl⟩ := h1
    rw [ip_Fp_self lam hlam]
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  · by_cases h2 : y = x' ∧ x = y'
    · obtain ⟨rfl, rfl⟩ := h2
      have hxy : x ≠ y := fun h => h1 ⟨h, h.symm⟩
      rw [Fp_swap lam x y, ← inner_eq_ip, inner_neg_right, inner_eq_ip, ip_Fp_self lam hlam,
        ite_eq_right hxy]
      simp [h1]
    · rw [ip_Fp_of_ne lam h1 (fun hh => h2 ⟨hh.2, hh.1⟩)]
      simp [h1, h2]

/-- The combination `Σ_{x,y} V(x,y) F_{xy}`. -/
def pairSum (lam : Fin d → ℝ) (V : Fin L × Fin L → ℂ) : Op d L :=
  ∑ p : Fin L × Fin L, V p • Fp lam p.1 p.2

theorem pairSum_sub (lam : Fin d → ℝ) (V V' : Fin L × Fin L → ℂ) :
    (pairSum lam (fun p => V p - V' p) : Op d L) = pairSum lam V - pairSum lam V' := by
  unfold pairSum
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => sub_smul _ _ _

theorem relabel_pairSum (σ : Equiv.Perm (Fin L)) (lam : Fin d → ℝ) (V : Fin L × Fin L → ℂ) :
    relabel σ (pairSum lam V : Op d L) = pairSum lam fun p => V (σ.symm p.1, σ.symm p.2) := by
  unfold pairSum
  rw [relabel_sum]
  simp only [relabel_smul, relabel_Fp]
  rw [← Equiv.sum_comp (Equiv.prodCongr σ σ)
    fun p => V (σ.symm p.1, σ.symm p.2) • (Fp lam p.1 p.2 : Op d L)]
  simp

theorem ip_diagonal_pairSum (lam : Fin d → ℝ) (g : Config d L → ℂ) (V : Fin L × Fin L → ℂ) :
    ip (diagonal g) (pairSum lam V) = 0 := by
  unfold pairSum
  rw [← inner_eq_ip, inner_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [inner_smul_right, inner_eq_ip, ip_diagonal_Fp, mul_zero]

/-- `‖Σ V(x,y) F_{xy}‖² ≤ 4χ Σ |V(x,y)|²`. -/
theorem norm_pairSum_sq_le (lam : Fin d → ℝ) (hlam : ∑ a, lam a = 0) (hχ : 0 ≤ chiD lam)
    (V : Fin L × Fin L → ℂ) :
    ‖(pairSum lam V : Op d L)‖ ^ 2 ≤ 4 * chiD lam * ∑ p, ‖V p‖ ^ 2 := by
  have key : ⟪(pairSum lam V : Op d L), pairSum lam V⟫_ℂ
      = 2 * (chiD lam : ℂ) * ∑ p, conj (V p) * (V p - V p.swap) := by
    unfold pairSum
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_sum]
    simp only [inner_smul_left, inner_smul_right, inner_eq_ip, ip_Fp_Fp lam hlam, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    ring
  have h1 : ‖(pairSum lam V : Op d L)‖ ^ 2
      = 2 * chiD lam * ∑ p, (conj (V p) * (V p - V p.swap)).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), key, RCLike.re_to_complex,
      show (2 : ℂ) * (chiD lam : ℂ) = ((2 * chiD lam : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul, Complex.re_sum]
  have h2 : ∀ p : Fin L × Fin L, (conj (V p) * (V p - V p.swap)).re
      ≤ 3 / 2 * ‖V p‖ ^ 2 + 1 / 2 * ‖V p.swap‖ ^ 2 := by
    intro p
    have e1 : (conj (V p) * (V p - V p.swap)).re
        = ‖V p‖ ^ 2 - (conj (V p) * V p.swap).re := by
      rw [mul_sub, Complex.sub_re, Complex.conj_mul']
      norm_cast
    have e2 : -(conj (V p) * V p.swap).re ≤ ‖V p‖ * ‖V p.swap‖ := by
      have := Complex.abs_re_le_norm (conj (V p) * V p.swap)
      rw [norm_mul, Complex.norm_conj] at this
      linarith [neg_abs_le (conj (V p) * V p.swap).re]
    nlinarith [sq_nonneg (‖V p‖ - ‖V p.swap‖)]
  have h3 : ∑ p : Fin L × Fin L, ‖V p.swap‖ ^ 2 = ∑ p, ‖V p‖ ^ 2 :=
    Equiv.sum_comp (Equiv.prodComm (Fin L) (Fin L)) fun p => ‖V p‖ ^ 2
  rw [h1]
  have h4 : ∑ p, (conj (V p) * (V p - V p.swap)).re ≤ 2 * ∑ p, ‖V p‖ ^ 2 := by
    calc ∑ p, (conj (V p) * (V p - V p.swap)).re
        ≤ ∑ p : Fin L × Fin L, (3 / 2 * ‖V p‖ ^ 2 + 1 / 2 * ‖V p.swap‖ ^ 2) :=
          Finset.sum_le_sum fun p _ => h2 p
      _ = 2 * ∑ p, ‖V p‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3]; ring
  nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hχ)]

end Kpz.Noise
