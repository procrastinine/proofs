import Kpz.Yangian.RationalSquare

/-!
# Derivatives of the regular scattering phases

Clearing the denominator in the edge equation gives a recursion for
derivatives of every order. It requires neither a choice of logarithm
nor a choice of path from the root.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Matrix.Norms.Operator

namespace Kpz.Yangian

lemma phase_smooth {δ : ℝ} (h : δ ≠ 0) (n : ℕ) : ContDiff ℝ n (phase δ) := by
  have h₀ : ContDiff ℝ n (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
  unfold phase
  simp_rw [div_eq_mul_inv]
  exact (h₀.add contDiff_const).mul ((h₀.sub contDiff_const).inv (phase_denom h))

private lemma phase_balance {δ : ℝ} (h : δ ≠ 0) (u : ℝ) (b : ℂ) :
    -phase δ u * b - b =
      (-Complex.I * (4 / (δ : ℂ)) / 2) * ((u : ℂ) * (-phase δ u * b + b)) := by
  have hd : (δ : ℂ) ≠ 0 := by exact_mod_cast h
  have hn := phase_denom h u
  rw [phase]
  generalize hδ : Complex.I / 2 * (δ : ℂ) = c at hn ⊢
  field_simp
  subst c
  ring_nf
  simp [Complex.I_sq]

private lemma real_deriv_zero (n : ℕ) :
    iteratedDeriv n (fun u : ℝ => (u : ℂ)) 0 = if n = 1 then 1 else 0 := by
  have h : deriv (fun u : ℝ => (u : ℂ)) = fun _ => 1 := by
    funext x
    simpa using (hasDerivAt_id' x).ofReal_comp.deriv
  cases n with
  | zero => simp
  | succ n => simp [iteratedDeriv_succ', h, iteratedDeriv_const]

lemma real_mul_deriv {n : ℕ} {f : ℝ → ℂ} (hf : ContDiff ℝ (↑(n+1 : ℕ)) f) :
    iteratedDeriv (n+1) (fun u : ℝ => (u : ℂ) * f u) 0 =
      ((n+1 : ℕ) : ℂ) * iteratedDeriv n f 0 := by
  have h₀ : ContDiff ℝ (↑(n+1 : ℕ)) (fun u : ℝ => (u : ℂ)) := Complex.ofRealCLM.contDiff
  rw [iteratedDeriv_fun_mul h₀.contDiffAt hf.contDiffAt, sum_eq_single 1]
  · simp [real_deriv_zero]
  · intro i _ hi
    simp [real_deriv_zero, hi]
  · simp

namespace RationalSquare

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)

/-- An eigenvalue of the scattering operator after multiplication by the swap. -/
def amplitude (j : Fin Q.size) (u : ℝ) : ℂ := (Q.S.ε j : ℂ) * Q.z u j

/-- Energies in the normalization of the rational physical generator. -/
def level (j : Fin Q.size) : ℝ := (PairSpectrum.energy Q.z j).re

lemma amplitude_root : Q.amplitude Q.root = fun _ => 1 := by
  funext u
  simp [amplitude, Q.labels.root_value, Q.symmetric]

lemma level_root : Q.level Q.root = 0 := by simp [level, Q.labels.energy_root]

lemma amplitude_smooth (j : Fin Q.size) (n : ℕ) : ContDiff ℝ n (Q.amplitude j) := by
  have h : ContDiff ℝ n (fun u => Q.z u j) := by
    apply along_graph (p := fun k => ContDiff ℝ n (fun u => Q.z u k))
      Q.S.preconnected (root := Q.root) _ _ j
    · simp only [Q.labels.root_value]
      exact contDiff_const
    · intro l k e hk
      have he : Q.S.pair.graph.Adj l k := by rw [Q.S.pair_graph]; exact e
      rw [show (fun u => Q.z u l) = (fun u => phase (Q.S.pair.x l - Q.S.pair.x k) u * Q.z u k)
            from funext (Q.labels.step he)]
      exact (phase_smooth (sub_ne_zero.mpr (Q.labels.gaps he)) n).mul hk
  exact contDiff_const.mul h

variable [NeZero d]

lemma amplitude_zero (j : Fin Q.size) : Q.amplitude j 0 = 1 := by
  have h := Q.labels.unit 0 j
  rw [TensorSquare.signs Q.labels Q.symmetric, Complex.star_def, Complex.conj_ofReal] at h
  rw [amplitude, TensorSquare.signs Q.labels Q.symmetric, h]

lemma amplitude_balance {j k : Fin Q.size} (e : Q.S.graph.Adj j k) :
    (fun u => Q.amplitude j u - Q.amplitude k u) =
    (fun u : ℝ => (-Complex.I * ((Q.level j : ℂ) - Q.level k) / 2) *
      ((u : ℂ) * (Q.amplitude j u + Q.amplitude k u))) := by
  have he : Q.S.pair.graph.Adj j k := by rw [Q.S.pair_graph]; exact e
  funext u
  have h : Q.amplitude j u = -phase (Q.S.pair.x j - Q.S.pair.x k) u * Q.amplitude k u := by
    rw [amplitude, amplitude, Q.S.edge_parity e, Q.labels.step he, Complex.ofReal_neg]
    ring
  rw [h, ← Complex.ofReal_sub, show Q.level j - Q.level k = _ from Q.labels.energy_diff he,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  exact phase_balance (sub_ne_zero.mpr (Q.labels.gaps he)) u _

/-- All Taylor coefficients can be computed from the energy gaps. -/
theorem amplitude_step {j k : Fin Q.size} (e : Q.S.graph.Adj j k) (n : ℕ) :
    iteratedDeriv (n+1) (Q.amplitude j) 0 - iteratedDeriv (n+1) (Q.amplitude k) 0 =
    (-Complex.I * ((Q.level j : ℂ) - Q.level k) / 2) * (((n+1 : ℕ) : ℂ) *
      (iteratedDeriv n (Q.amplitude j) 0 + iteratedDeriv n (Q.amplitude k) 0)) := by
  rw [← iteratedDeriv_fun_sub (Q.amplitude_smooth j (n+1)).contDiffAt
    (Q.amplitude_smooth k (n+1)).contDiffAt, Q.amplitude_balance e,
    iteratedDeriv_const_mul_field, real_mul_deriv ((Q.amplitude_smooth j (n+1)).add
    (Q.amplitude_smooth k (n+1))), iteratedDeriv_fun_add
    (Q.amplitude_smooth j n).contDiffAt (Q.amplitude_smooth k n).contDiffAt]
theorem amplitude_one (j : Fin Q.size) :
    iteratedDeriv 1 (Q.amplitude j) 0 = -Complex.I * Q.level j := by
  apply along_graph (p := fun k => iteratedDeriv 1 (Q.amplitude k) 0 =
    -Complex.I * Q.level k) Q.S.preconnected (root := Q.root) _ _ j
  · simp [Q.amplitude_root, Q.level_root, iteratedDeriv_const]
  · intro l k he hk
    have h := Q.amplitude_step he 0
    norm_num [Q.amplitude_zero] at h
    simp only [iteratedDeriv_one] at hk ⊢
    rw [← sub_add_cancel (deriv (Q.amplitude l) 0)
      (deriv (Q.amplitude k) 0), h, hk]
    ring

theorem amplitude_two (j : Fin Q.size) :
    iteratedDeriv 2 (Q.amplitude j) 0 = -(Q.level j : ℂ) ^ 2 := by
  apply along_graph (p := fun k => iteratedDeriv 2 (Q.amplitude k) 0 =
    -(Q.level k : ℂ)^2) Q.S.preconnected (root := Q.root) _ _ j
  · simp [Q.amplitude_root, Q.level_root, iteratedDeriv_const]
  · intro l k he hk
    have h := Q.amplitude_step he 1
    norm_num [Q.amplitude_one] at h
    rw [← sub_add_cancel (iteratedDeriv 2 (Q.amplitude l) 0)
      (iteratedDeriv 2 (Q.amplitude k) 0), h, hk]
    ring_nf
    simp [Complex.I_sq]

lemma amplitude_three_step {j k : Fin Q.size} (e : Q.S.graph.Adj j k) :
    iteratedDeriv 3 (Q.amplitude j) 0 - iteratedDeriv 3 (Q.amplitude k) 0 =
    Complex.I * (((Q.level j ^ 3 - Q.level k ^ 3 +
      (Q.level j - Q.level k) ^ 3 / 2 : ℝ) : ℂ)) := by
  rw [show 3 = (2+1 : ℕ) by rfl, Q.amplitude_step e 2, Q.amplitude_two, Q.amplitude_two]
  push_cast
  ring

lemma amplitude_three_re (j : Fin Q.size) :
    (iteratedDeriv 3 (Q.amplitude j) 0).re = 0 := by
  apply along_graph (p := fun k => (iteratedDeriv 3 (Q.amplitude k) 0).re = 0)
    Q.S.preconnected (root := Q.root) _ _ j
  · simp [Q.amplitude_root, iteratedDeriv_const]
  · intro l k he hk
    rw [sub_eq_iff_eq_add.mp (Q.amplitude_three_step he)]
    simp only [Complex.add_re, hk, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]

/-- Cubic coefficients of the normalized logarithm, divided by i. -/
def cubic (j : Fin Q.size) : ℝ := (iteratedDeriv 3 (Q.amplitude j) 0).im - Q.level j ^ 3

omit [NeZero d] in
lemma cubic_root : Q.cubic Q.root = 0 := by
  simp [cubic, Q.amplitude_root, iteratedDeriv_const, Q.level_root]

theorem cubic_step {j k : Fin Q.size} (e : Q.S.graph.Adj j k) :
    Q.cubic j - Q.cubic k = (Q.level j - Q.level k) ^ 3 / 2 := by
  have h := congrArg Complex.im (Q.amplitude_three_step e)
  rw [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    zero_mul, one_mul, zero_add] at h
  unfold cubic
  linarith

theorem amplitude_three (j : Fin Q.size) :
    iteratedDeriv 3 (Q.amplitude j) 0 =
      Complex.I * ((Q.level j : ℂ)^3 + Q.cubic j) := by
  rw [cubic, Complex.ofReal_sub, Complex.ofReal_pow]
  rw [add_sub_cancel]
  apply Complex.ext <;> simp [Q.amplitude_three_re]

end RationalSquare

end Kpz.Yangian
