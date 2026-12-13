module

public import Mbl.Heisenberg.Rotation.Taylor

/-!
# Cancellation of the targeted shifts

The extra order in the diagonal Taylor polynomial cancels the targeted
operator at order zero. All positive orders have the coefficients used in
the finite expansion, with a remainder that decays in the total length.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Mbl.Memory Real
open scoped Matrix.Norms.L2Operator

variable {Λ : Finset ℤ} {S D X L : Op Λ}

lemma iterAd_add (S X L : Op Λ) (n : ℕ) :
    iterAd S (X+L) n = iterAd S X n + iterAd S L n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterAd,ih,bracket_add,← iterAd,← iterAd]

lemma iterAd_cancel (hb : bracket S D = -X) (n : ℕ) :
    iterAd S D (n+1) = -iterAd S X n := by
  induction n with
  | zero => exact hb
  | succ n ih =>
    rw [iterAd,ih,iterAd.eq_2 S X]
    simp only [bracket,mul_neg,neg_mul,neg_sub_neg,neg_sub]

private lemma target_coeff (n : ℕ) :
    Tree.coeff true n = ((n.factorial:ℝ))⁻¹ - (((n+1).factorial:ℝ))⁻¹ := by
  have hn : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  simp only [Tree.coeff,ite_true,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

lemma taylor_cancel (hb : bracket S D = -X) (L : Op Λ) (n : ℕ) :
    taylor S D (n+1) 1 + taylor S (X+L) n 1 = D + polynomial S X L n := by
  induction n with
  | zero =>
    rw [taylor.eq_2,iterAd_cancel hb]
    simp [taylor,iterAd,polynomial,Nat.factorial]
  | succ n ih =>
    rw [taylor.eq_2 S D,taylor.eq_2 S (X+L),iterAd_cancel hb,iterAd_add]
    simp only [one_pow,one_div,smul_neg,smul_add]
    rw [add_add_add_comm,ih]
    unfold polynomial
    rw [Finset.sum_range_succ,target_coeff,sub_smul]
    simp only [Tree.coeff,Bool.false_eq_true,ite_false]
    abel

lemma rotate_error (hS : star S = -S) (hb : bracket S D = -X)
    (L : Op Λ) (n : ℕ) :
    ‖coords (rotate S) (D + (X+L)) - (D + polynomial S X L n)‖ ≤
      (2*‖S‖)^(n+1) * (‖X‖ + (‖X‖ + ‖L‖)) := by
  have hd := taylor_error hS D (n+1)
  rw [iterAd_cancel hb,norm_neg] at hd
  have he : coords (rotate S) (D + (X+L)) =
      coords (rotate S) D + coords (rotate S) (X+L) := by
    rw [coords,mul_add,add_mul]; rfl
  rw [he,← taylor_cancel hb,add_sub_add_comm,mul_add]
  refine (norm_add_le _ _).trans (add_le_add (hd.trans (iterAd_norm _ _ _)) ?_)
  exact (taylor_error hS (X+L) n).trans ((iterAd_norm _ _ _).trans
    (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)))

lemma three_square_exp {u v : ℝ} (hu : 1 ≤ u) (hv : u ≤ v) :
    u^2 + (u^2 + u^2) ≤ exp (4*v) := by
  have h₁ : 3 ≤ exp (2*v) := by linarith [add_one_le_exp (2*v)]
  have h₂ : u ≤ exp v := by linarith [add_one_le_exp v]
  have hu' : 0 ≤ u := by linarith
  calc
    _ = 3 * (u*u) := by ring
    _ ≤ exp (2*v) * (exp v * exp v) :=
      mul_le_mul h₁ (mul_self_le_mul_self hu' h₂) (by positivity) (by positivity)
    _ = exp (4*v) := by rw [←exp_add,←exp_add]; congr 1; ring

theorem rotate_bound (hS : star S = -S) (hb : bracket S D = -X)
    {K : ℝ} {n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hs : ‖S‖ ≤ exp (-49000*K)) (hx : ‖X‖ ≤ (n:ℝ)^2) (hl : ‖L‖ ≤ (n:ℝ)^2) :
    ‖coords (rotate S) (D + (X+L)) - (D + polynomial S X L n)‖ ≤
      exp (-20000*K*n) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hm : (n:ℝ) ≤ K*n := le_mul_of_one_le_left (by positivity) hK
  have he : 2*‖S‖ ≤ exp (-40000*K) := by
    have h : 2 ≤ exp (9000*K) := by linarith [add_one_le_exp (9000*K)]
    refine (mul_le_mul h hs (norm_nonneg _) (by positivity)).trans ?_
    rw [←exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hp : (2*‖S‖)^(n+1) ≤ exp ((n:ℝ)*(-40000*K)) := by
    rw [exp_nat_mul]
    exact (pow_le_pow_left₀ (by positivity) he _).trans
      (pow_le_pow_of_le_one (by positivity) (exp_le_one_iff.mpr (by linarith)) (by omega))
  have hv := (add_le_add hx (add_le_add hx hl)).trans (three_square_exp hn' hm)
  refine (rotate_error hS hb L n).trans
    ((mul_le_mul hp hv (by positivity) (by positivity)).trans ?_)
  rw [←exp_add]
  exact exp_le_exp.mpr (by nlinarith)

end Mbl.Heisenberg.Rotation

