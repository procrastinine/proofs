module

public import Quench.Potts.Transfer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Recovering the quantum Hamiltonian

At zero weight the transfer is the identity. Its first derivative is a sum
of a diagonal bond term and a single-site all-ones matrix. This identifies
the clock and proves commutation of the Hamiltonian with the entire family.
-/

@[expose] public section
noncomputable section

open Finset Matrix Real Set
namespace Quench.Potts

variable {C J : Type*} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]

omit [Fintype C] [DecidableEq J] in
theorem prod_delta (a b : J → C) : ∏ i, δ (a i) (b i) = δ b a := by
  by_cases h : b = a
  · subst b
    simp
  · rw [δ, ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact prod_eq_zero (mem_univ i) (by simp [δ, Ne.symm hi])

omit [DecidableEq J] in
theorem T_zero (s : Equiv.Perm J) :
    (T s 0 : Matrix (J → C) (J → C) ℝ) = 1 := by
  ext b a
  simp only [T, row, mul_zero, zero_mul, mul_one, add_zero, prod_delta,
    Matrix.one_apply]
  rfl

/-- An all-ones matrix at i, tensored with identities at all other sites. -/
def recolour (i : J) : Matrix (J → C) (J → C) ℝ :=
  fun b a => ∏ j ∈ univ.erase i, δ (a j) (b j)

/-- Critical ferromagnetic Potts Hamiltonian with additive constant twice
the number of sites and exchange coefficient one. -/
def H (s : Equiv.Perm J) : Matrix (J → C) (J → C) ℝ :=
  fun b a => ∑ i, ((2 - q C * δ (a i) (a (s i))) * δ b a - recolour i b a)

/-- Generator in the unnormalised transfer. -/
def G (s : Equiv.Perm J) : Matrix (J → C) (J → C) ℝ :=
  (2 * Fintype.card J : ℝ) • (1 : Matrix (J → C) (J → C) ℝ) - H s

theorem G_apply (s : Equiv.Perm J) (b a : J → C) :
    G s b a = ∑ i, (recolour i b a + q C * δ (a i) (a (s i)) * δ b a) := by
  rw [G, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  change 2 * ↑(Fintype.card J) * δ b a - (∑ i : J, _) = _
  rw [show 2 * ↑(Fintype.card J) * δ b a = ∑ _i : J, (2 * δ b a) by
        simp only [sum_const, card_univ, nsmul_eq_mul]; ring, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem single_deriv (a b c : C) :
    HasDerivAt (fun r => (δ a b + r) * (1 + q C * r * δ c b))
      (1 + δ a b * (q C * δ c b)) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  simpa using (h.const_add (δ a b)).fun_mul
    (((h.const_mul (q C)).mul_const (δ c b)).const_add 1)

theorem T_deriv (s : Equiv.Perm J) (b a : J → C) :
    HasDerivAt (fun r => T s r b a) (G s b a) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := univ) (fun i _ =>
    single_deriv (a i) (b i) (a (s i)))
  simp only [add_zero, mul_zero, zero_mul, mul_one, smul_eq_mul] at h
  rw [G_apply]
  convert h using 1
  · rfl
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : δ (a i) (b i) * (∏ j ∈ univ.erase i, δ (a j) (b j)) = δ b a :=
    (mul_prod_erase _ (fun j => δ (a j) (b j)) (mem_univ i)).trans (prod_delta a b)
  unfold recolour
  by_cases hab : b = a
  · subst b
    rw [δ_symm (a (s i)) (a i)]
    linear_combination -q C * δ (a i) (a (s i)) * he
  · have hn : δ b a = 0 := by simp [δ, hab]
    rw [hn] at he ⊢
    linear_combination -q C * δ (a (s i)) (b i) * he

theorem G_commute (s : Equiv.Perm J) {r : ℝ} (hr : 0 ≤ r) :
    (G s * T s r : Matrix (J → C) (J → C) ℝ) = T s r * G s := by
  ext b a
  have hL : HasDerivAt (fun t => (T s t * T s r : Matrix (J → C) (J → C) ℝ) b a)
      ((G s * T s r : Matrix (J → C) (J → C) ℝ) b a) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun j _ => (T_deriv s b j).mul_const _
  have hR : HasDerivAt (fun t => (T s r * T s t : Matrix (J → C) (J → C) ℝ) b a)
      ((T s r * G s : Matrix (J → C) (J → C) ℝ) b a) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun j _ => (T_deriv s j a).const_mul _
  have he : ∀ t ∈ Ici (0 : ℝ), (T s t * T s r : Matrix (J → C) (J → C) ℝ) b a =
      (T s r * T s t : Matrix (J → C) (J → C) ℝ) b a := fun t ht =>
    by rw [T_commute s hr ht]
  have hR' := (hR.hasDerivWithinAt.congr he (he 0 le_rfl)).derivWithin (uniqueDiffWithinAt_Ici 0)
  exact (hL.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans hR'

theorem H_commute (s : Equiv.Perm J) {r : ℝ} (hr : 0 ≤ r) :
    (H s * T s r : Matrix (J → C) (J → C) ℝ) = T s r * H s := by
  have h := G_commute (C := C) s hr
  rw [G, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one] at h
  exact sub_right_inj.mp h

def clock (l : ℝ) : ℝ := if l = 0 then 1/2 else l / (2 * cos l * sin l)

def velocity (l : ℝ) : ℝ := π / (2 * clock l)

@[simp] theorem angle_zero (l : ℝ) : angle l 0 = 0 := by simp [angle]

theorem angle_deriv {l : ℝ} (hl : 0 ≤ l) (h : l < π/2) :
    HasDerivAt (angle l) (clock l) 0 := by
  change HasDerivAt (fun x => angle l x) (clock l) 0
  have hi := hasDerivAt_id' (0 : ℝ)
  rcases hl.eq_or_lt with h0 | h0
  · subst l
    have hh := hi.fun_div ((hi.const_sub 1).const_mul 2) (by norm_num)
    norm_num [angle, clock] at hh ⊢
    exact hh
  · have hc := cos_pos_of_mem_Ioo (show l ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith, h⟩)
    have hs := sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hh := (hi.const_mul l).sin.fun_div
      (((hi.const_sub 1).const_mul l).sin.const_mul (2*cos l))
      (by simp only [sub_zero, mul_one]; positivity)
    simp only [mul_zero, zero_mul, sin_zero, cos_zero, mul_one, one_mul, sub_zero] at hh
    simp only [angle, clock, ite_eq_right h0.ne']
    convert hh using 1
    field_simp

theorem T_angle_deriv (s : Equiv.Perm J) (b a : J → C) {l : ℝ} (hl : 0 ≤ l) (h : l < π/2) :
    HasDerivAt (fun x => T s (angle l x) b a)
      ((2 * ↑(Fintype.card J) * δ b a - H s b a) * clock l) 0 := by
  have hd : HasDerivAt (fun r => T s r b a) (G s b a) (angle l 0) :=
    by rw [angle_zero]; exact T_deriv s b a
  exact hd.comp 0 (angle_deriv hl h)

theorem two_colours :
    q (Fin 2) = (2 * cos (π/4))^2 ∧ velocity (π/4) = 2 := by
  have hp := pi_pos
  have hs : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  simp only [q, Fintype.card_fin, Nat.cast_ofNat, velocity, clock,
    ite_eq_right (show π/4 ≠ 0 by positivity), cos_pi_div_four, sin_pi_div_four]
  constructor
  · linear_combination -hs
  · field_simp
    nlinarith

theorem three_colours :
    q (Fin 3) = (2 * cos (π/6))^2 ∧ velocity (π/6) = 3 * √3 / 2 := by
  have hp := pi_pos
  simp only [q, Fintype.card_fin, Nat.cast_ofNat, velocity, clock,
    ite_eq_right (show π/6 ≠ 0 by positivity), cos_pi_div_six, sin_pi_div_six]
  constructor
  · linear_combination -sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  · field_simp
    ring

theorem four_colours :
    q (Fin 4) = (2 * cos 0)^2 ∧ velocity 0 = π := by
  norm_num [q, velocity, clock]

end Quench.Potts
end
