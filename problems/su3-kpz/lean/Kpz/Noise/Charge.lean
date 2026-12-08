import Kpz.Noise.Gradient

/-! Diagonal charges and the charge wave (sec:noise before lem:noise-pd; proof of thm:noise-diffusion).

For a real function `lam` of the colour, `qd lam x` is the diagonal one-site charge at the site
`x`. This file computes the traces `τ(q_x q_y) = χ δ_{xy}`, introduces the characters of the
ring (the phases `e^{ikx}`), and proves the three properties of the wave
`e_k = (L χ)^{-1/2} Σ_x e^{ikx} q_x` used in the proof of thm:noise-diffusion: `‖e_k‖ = 1`,
`(1 - U_j) e_k = (L χ)^{-1/2} (1 - e^{ik}) e^{ikj} (q_j - q_{j+1})`, and
`∇*∇ e_k = κ² e_k`. -/

noncomputable section
open Matrix Finset
open scoped ComplexConjugate InnerProductSpace

namespace Kpz.Noise

open HilbertSchmidt

variable {d L : ℕ}

/-! ### Sums over configurations -/

/-- Exchanging the colour at the site `x` with a spare colour. -/
def resamplePerm (x : Fin L) : Equiv.Perm (Config d L × Fin d) :=
  Function.Involutive.toPerm (fun p => (Function.update p.1 x p.2, p.1 x)) (by
    rintro ⟨w, a⟩
    simp)

/-- Summing a function of the configuration over all colours at the site `x`. -/
theorem sum_resample (x : Fin L) (h : Config d L → ℂ) :
    ∑ w, ∑ a, h (Function.update w x a) = (d : ℂ) * ∑ w, h w := by
  rw [← Fintype.sum_prod_type' (f := fun w a => h (Function.update w x a))]
  have := Equiv.sum_comp (resamplePerm x) (fun p : Config d L × Fin d => h p.1)
  rw [show (∑ p : Config d L × Fin d, h (Function.update p.1 x p.2))
    = ∑ p, h ((resamplePerm x) p).1 from rfl, this, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp

theorem sum_site (x : Fin L) (f : Fin d → ℂ) :
    (d : ℂ) * ∑ w : Config d L, f (w x) = (d : ℂ) ^ L * ∑ a, f a := by
  rw [← sum_resample x]
  simp only [Function.update_self, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
    Finset.prod_const, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  rfl

theorem sum_site_zero (x : Fin L) (f : Fin d → ℂ) (hf : ∑ a, f a = 0) (g : Config d L → ℂ)
    (hg : ∀ w a, g (Function.update w x a) = g w) : ∑ w : Config d L, f (w x) * g w = 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact Finset.sum_eq_zero fun w _ => (w x).elim0
  have h := sum_resample x fun w => f (w x) * g w
  simp only [Function.update_self, hg, ← Finset.sum_mul, hf, zero_mul, Finset.sum_const_zero]
    at h
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  exact (mul_eq_zero.1 h.symm).resolve_left hd'

theorem ntrace_diagonal (g : Config d L → ℂ) :
    ntrace (diagonal g) = (∑ w, g w) / (d : ℂ) ^ L := by
  unfold ntrace
  rw [trace_diagonal]

/-! ### Diagonal charges -/

/-- The diagonal charge `q_x` at the site `x`, for the one-site matrix `diag(lam)`. -/
def qd (lam : Fin d → ℝ) (x : Fin L) : Op d L := diagonal fun w => (lam (w x) : ℂ)

/-- The susceptibility `χ = Σ_a lam(a)² / d`. -/
def chiD (lam : Fin d → ℝ) : ℝ := (∑ a, lam a ^ 2) / d

theorem siteOp_diagonal (lam : Fin d → ℝ) (x : Fin L) :
    siteOp x (diagonal fun a => (lam a : ℂ)) = qd lam x := by
  ext w w'
  unfold siteOp qd
  rw [diagonal_apply, diagonal_apply]
  by_cases h : w = w'
  · subst h
    simp
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exact absurd (calc w = Function.update w x (w x) := (Function.update_eq_self x w).symm
        _ = Function.update w x (w' x) := by rw [h2]
        _ = w' := h1.symm) h
    · rfl
    · rfl

theorem susceptibility_diagonal (lam : Fin d → ℝ) :
    susceptibility (diagonal fun a => (lam a : ℂ)) = chiD lam := by
  unfold susceptibility chiD
  rw [diagonal_mul_diagonal, trace_diagonal]
  have : (∑ a, ((lam a : ℂ) * (lam a : ℂ))) = ((∑ a, lam a ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this]
  rfl

theorem qd_conjTranspose (lam : Fin d → ℝ) (x : Fin L) : (qd lam x : Op d L)ᴴ = qd lam x := by
  unfold qd
  rw [diagonal_conjTranspose]
  congr 1

theorem relabel_qd (σ : Equiv.Perm (Fin L)) (lam : Fin d → ℝ) (x : Fin L) :
    relabel σ (qd lam x : Op d L) = qd lam (σ x) := by
  unfold qd
  rw [relabel_diagonal]
  rfl

theorem ntrace_qd_mul_qd (lam : Fin d → ℝ) (hlam : ∑ a, lam a = 0) (x y : Fin L) :
    ntrace (qd lam x * qd lam y : Op d L) = if x = y then (chiD lam : ℂ) else 0 := by
  unfold qd
  rw [diagonal_mul_diagonal, ntrace_diagonal]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : ∑ w : Config 0 L, ((lam (w x) : ℂ) * (lam (w y) : ℂ)) = 0 :=
      Finset.sum_eq_zero fun w _ => (w x).elim0
    rw [this, zero_div]
    unfold chiD
    simp
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  split_ifs with h
  · subst h
    have := sum_site (L := L) x fun a => ((lam a : ℂ) * (lam a : ℂ))
    unfold chiD
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hd') hd']
    simp only [pow_two]
    linear_combination this
  · have := sum_site_zero (L := L) x (fun a => (lam a : ℂ)) (by exact_mod_cast hlam)
      (fun w => (lam (w y) : ℂ)) (fun w a => by rw [Function.update_of_ne (Ne.symm h)])
    rw [this, zero_div]

theorem ip_qd_qd (lam : Fin d → ℝ) (hlam : ∑ a, lam a = 0) (x y : Fin L) :
    ip (qd lam x : Op d L) (qd lam y) = if x = y then (chiD lam : ℂ) else 0 := by
  unfold ip
  rw [qd_conjTranspose, ntrace_qd_mul_qd lam hlam]

/-! ### Characters of the ring -/

/-- The site to the right of `j` is `j + 1`. -/
theorem next_eq [NeZero L] (j : Fin L) : next j = j + 1 := by
  apply Fin.ext
  rw [Fin.val_add]
  unfold next
  simp only []
  rw [Fin.val_one', Nat.add_mod_mod]

/-- A character of the ring: a function `φ` on the sites with `φ(x + y) = φ(x) φ(y)` and
`|φ| = 1`. The phases `e^{ikx}`, `k ∈ (2π/L)ℤ`, are the characters. -/
structure IsChar [NeZero L] (φ : Fin L → ℂ) : Prop where
  map_add : ∀ x y, φ (x + y) = φ x * φ y
  norm_eq : ∀ x, ‖φ x‖ = 1

namespace IsChar

variable [NeZero L] {φ : Fin L → ℂ} (hφ : IsChar φ)
include hφ

theorem ne_zero (x : Fin L) : φ x ≠ 0 := by
  intro h
  have := hφ.norm_eq x
  rw [h, norm_zero] at this
  exact zero_ne_one this

theorem map_zero : φ 0 = 1 := by
  have h := hφ.map_add 0 0
  rw [add_zero] at h
  have h0 := hφ.ne_zero 0
  field_simp at h
  exact h.symm

theorem conj_mul_self (x : Fin L) : conj (φ x) * φ x = 1 := by
  rw [Complex.conj_mul', hφ.norm_eq]; norm_num

theorem map_neg (x : Fin L) : φ (-x) = conj (φ x) := by
  have h1 : φ (-x) * φ x = 1 := by rw [← hφ.map_add, neg_add_cancel, hφ.map_zero]
  have h2 := hφ.conj_mul_self x
  exact mul_right_cancel₀ (hφ.ne_zero x) (h1.trans h2.symm)

theorem map_sub (x y : Fin L) : φ (x - y) = φ x * conj (φ y) := by
  rw [sub_eq_add_neg, hφ.map_add, hφ.map_neg]

end IsChar

/-- The phase `x ↦ e^{ikx}` for `k = 2πn/L`. -/
def phase (L : ℕ) (n : ℤ) (x : Fin L) : ℂ :=
  Complex.exp (Complex.I * (waveNumber L n : ℝ) * x.val)

theorem phase_eq_exp [NeZero L] (n : ℤ) (m : ℕ) :
    Complex.exp (Complex.I * (waveNumber L n : ℝ) * ((m % L : ℕ) : ℂ))
      = Complex.exp (Complex.I * (waveNumber L n : ℝ) * m) := by
  have hL : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  obtain ⟨q, r, hq, hr⟩ : ∃ q r : ℕ, q = m / L ∧ r = m % L := ⟨_, _, rfl, rfl⟩
  have hm : (m : ℂ) = (r : ℂ) + (L : ℂ) * (q : ℂ) := by
    rw [hq, hr]
    exact_mod_cast (Nat.mod_add_div m L).symm
  rw [← hr]
  have h1 : Complex.I * (waveNumber L n : ℝ) * m
      = Complex.I * (waveNumber L n : ℝ) * (r : ℂ)
        + ((n * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hm]
    unfold waveNumber
    push_cast
    field_simp
  rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem isChar_phase [NeZero L] (n : ℤ) : IsChar (phase L n) where
  map_add x y := by
    unfold phase
    rw [Fin.val_add, phase_eq_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  norm_eq x := by
    unfold phase
    rw [show Complex.I * (waveNumber L n : ℝ) * (x.val : ℂ)
      = ((waveNumber L n * x.val : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _

theorem phase_one (hL : 1 < L) (n : ℤ) :
    phase L n ⟨1, hL⟩ = Complex.exp (Complex.I * (waveNumber L n : ℝ)) := by
  unfold phase
  simp

/-! ### The wave -/

/-- The wave `(L χ)^{-1/2} Σ_x φ(x) q_x` for a diagonal charge and a character `φ`. -/
def waveD (lam : Fin d → ℝ) (φ : Fin L → ℂ) : Op d L :=
  ((1 / √(L * chiD lam) : ℝ) : ℂ) • ∑ x : Fin L, φ x • qd lam x

theorem wave_diagonal (lam : Fin d → ℝ) (n : ℤ) :
    wave L (diagonal fun a => (lam a : ℂ)) (waveNumber L n) = waveD lam (phase L n) := by
  unfold wave waveD
  rw [susceptibility_diagonal]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [siteOp_diagonal]
  rfl

/-- The wave is a diagonal operator. -/
theorem waveD_eq_diagonal (lam : Fin d → ℝ) (φ : Fin L → ℂ) :
    waveD lam φ = diagonal fun w : Config d L =>
      ((1 / √(L * chiD lam) : ℝ) : ℂ) * ∑ x : Fin L, φ x * (lam (w x) : ℂ) := by
  ext w w'
  unfold waveD qd
  rw [Matrix.smul_apply, Matrix.sum_apply, diagonal_apply]
  split_ifs with h
  · subst h
    rw [smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]
  · rw [smul_eq_mul]
    convert mul_zero _
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Matrix.smul_apply, diagonal_apply_ne _ h, smul_zero]

variable [NeZero L]

/-- `‖e_k‖ = 1`. -/
theorem ip_waveD_self (lam : Fin d → ℝ) (hlam : ∑ a, lam a = 0) (hχ : 0 < chiD lam)
    {φ : Fin L → ℂ} (hφ : IsChar φ) : ip (waveD lam φ : Op d L) (waveD lam φ) = 1 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  rw [← inner_eq_ip]
  unfold waveD
  rw [inner_smul_left, inner_smul_right, sum_inner]
  have h1 : ∀ x : Fin L, ⟪φ x • (qd lam x : Op d L), ∑ y, φ y • qd lam y⟫_ℂ = (chiD lam : ℂ) := by
    intro x
    rw [inner_sum, Finset.sum_eq_single x]
    · rw [inner_smul_left, inner_smul_right, inner_eq_ip, ip_qd_qd lam hlam, ite_eq_left rfl,
        ← mul_assoc, hφ.conj_mul_self, one_mul]
    · intro y _ hy
      rw [inner_smul_left, inner_smul_right, inner_eq_ip, ip_qd_qd lam hlam, ite_eq_right (Ne.symm hy),
        mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, div_mul_div_comm,
    one_mul, Real.mul_self_sqrt (by positivity)]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    one_div_mul_cancel (by positivity)]
  norm_num

/-- `(1 - U_j) e_k = (L χ)^{-1/2} (1 - e^{ik}) e^{ikj} (q_j - q_{j+1})` (proof of thm:noise-diffusion). -/
theorem waveD_sub_conj (hL : 2 ≤ L) (lam : Fin d → ℝ) {φ : Fin L → ℂ} (hφ : IsChar φ)
    (j : Fin L) :
    (waveD lam φ : Op d L) - bondSwap j * waveD lam φ * bondSwap j
      = (((1 / √(L * chiD lam) : ℝ) : ℂ) * (φ j * (1 - φ 1))) • (qd lam j - qd lam (j + 1)) := by
  have hne : j ≠ j + 1 := by
    intro h
    have h1 : (1 : Fin L) = 0 := by
      have := congrArg (fun t => t - j) h
      simpa using this.symm
    have := congrArg Fin.val h1
    rw [Fin.val_one', Fin.val_zero, Nat.one_mod_eq_one.2 (by omega)] at this
    exact one_ne_zero this
  unfold bondSwap
  rw [swapOp_conj, next_eq]
  unfold waveD
  rw [relabel_smul, relabel_sum, ← smul_sub, ← Finset.sum_sub_distrib, mul_smul]
  congr 1
  simp only [relabel_smul, relabel_qd]
  rw [Finset.sum_sub_distrib]
  have h2 : ∑ x : Fin L, φ x • (qd lam ((Equiv.swap j (j + 1)) x) : Op d L)
      = ∑ x : Fin L, φ ((Equiv.swap j (j + 1)) x) • (qd lam x : Op d L) := by
    rw [← Equiv.sum_comp (Equiv.swap j (j + 1))
      fun x => φ ((Equiv.swap j (j + 1)) x) • (qd lam x : Op d L)]
    simp only [Equiv.swap_apply_self]
  rw [h2, ← Finset.sum_sub_distrib]
  simp only [← sub_smul]
  rw [Fintype.sum_eq_add j (j + 1) hne]
  · rw [Equiv.swap_apply_left, Equiv.swap_apply_right, hφ.map_add]
    module
  · intro x hx
    rw [Equiv.swap_apply_of_ne_of_ne hx.1 hx.2, sub_self, zero_smul]

/-- `∇*∇ e_k = κ² e_k` (proof of thm:noise-diffusion). -/
theorem gradS_grad_waveD (hL : 2 ≤ L) (lam : Fin d → ℝ) {φ : Fin L → ℂ} (hφ : IsChar φ) :
    gradS (grad (waveD lam φ : Op d L)) = ((‖1 - φ 1‖ ^ 2 : ℝ) : ℂ) • waveD lam φ := by
  rw [gradS_grad]
  simp only [waveD_sub_conj hL lam hφ]
  have h1 : ∑ j : Fin L, (((1 / √(L * chiD lam) : ℝ) : ℂ) * (φ j * (1 - φ 1))) •
      ((qd lam j : Op d L) - qd lam (j + 1))
      = (((1 / √(L * chiD lam) : ℝ) : ℂ) * (1 - φ 1)) •
        (∑ j : Fin L, φ j • (qd lam j : Op d L) - ∑ j : Fin L, φ j • (qd lam (j + 1) : Op d L)) := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    module
  have h2 : ∑ j : Fin L, φ j • (qd lam (j + 1) : Op d L)
      = conj (φ 1) • ∑ j : Fin L, φ j • (qd lam j : Op d L) := by
    have h := Equiv.sum_comp (Equiv.addRight (1 : Fin L))
      fun j => φ (j - 1) • (qd lam j : Op d L)
    simp only [Equiv.coe_addRight, add_sub_cancel_right] at h
    rw [h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, hφ.map_sub, mul_comm]
  rw [h1, h2]
  unfold waveD
  have h3 : ((‖1 - φ 1‖ ^ 2 : ℝ) : ℂ) = (1 - φ 1) * (1 - conj (φ 1)) := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul' (1 - φ 1), map_sub, map_one]; ring
  rw [h3]
  module

end Kpz.Noise
