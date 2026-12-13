module

public import Mbl.Heisenberg.Rotation.Dressing
public import Mbl.Heisenberg.Rotation.Probability
public import Mbl.Heisenberg.Disorder

/-!
# Insulating intervals up to logarithmic length

A gap on the middle 2m sites suffices in any surrounding chain. Balancing
its probability against the expansion parameter gives a range of lengths
proportional to log W and an error exponentially small in length times
log W. Longer intervals at fixed disorder need additional estimates.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory Real
open scoped Matrix.Norms.L2Operator

variable {Λ : Finset ℤ} {x : ℤ} {l m : ℕ} {W δ a ε : ℝ} {ω : ℤ → ℝ}

/-- A corrected cumulative charge at a bond m steps to the right.
The exterior Hamiltonian does not enter the gap test. -/
theorem Clean.insulating (hg : Clean (Finset.Ioc x (x+l)) W δ ω)
    (hI : Finset.Ioc x (x+l) ⊆ Λ) (hm : 1 ≤ m) (hl : 2*m ≤ l)
    (hd : 0 < δ) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hsmall : 2 * (2*m+1) ≤ a * δ) (he : 2 * (2*m+1) * a^m ≤ ε) :
    Insulating Λ W ω x l ε := by
  let y := x + (m : ℤ)
  have hxy : x ≤ y := by dsimp [y]; omega
  have hc : collar y m ⊆ Finset.Ioc x (x+l) := by
    intro i hi
    simp only [collar,mem_Ioc,y] at hi ⊢
    omega
  let B := dressing Λ W ω y m
  refine ⟨left Λ y - left Λ x + B,
    ((left_selfAdjoint Λ y).sub (left_selfAdjoint Λ x)).add (dressing_selfAdjoint _ _ _ _ _),
    ((left_sub_supported Λ hxy).mono ?_).add ((dressing_supported _ _ _ _ _).mono hc), ?_, ?_⟩
  · intro i hi
    simp only [mem_Ioc,y] at hi ⊢
    omega
  · have hb : ‖B‖ ≤ 1 := by
      refine (dressing_norm (hg.mono hc) (hc.trans hI) hd ha (by linarith) hsmall).trans ?_
      rw [div_le_iff₀ (by linarith : 0 < 1 - a)]
      linarith
    refine (norm_add_le _ _).trans ((add_le_add (left_sub_norm hxy Λ) hb).trans ?_)
    dsimp [y]
    push_cast
    rw [add_sub_cancel_left]
    exact_mod_cast (show m + 1 ≤ l by omega)
  · rw [show left Λ x + (left Λ y - left Λ x + B) = left Λ y + B by abel]
    exact (dressed_commutator (hg.mono hc) (hc.trans hI) hd ha hsmall hm).trans he

private lemma exp_quarter_small {A : ℝ} (hl : 8 ≤ l) (h : 16 * (l : ℝ) ≤ A) :
    exp (-(A/4)) ≤ 1/2 := by
  have hl' : (8:ℝ) ≤ l := by exact_mod_cast hl
  rw [exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (A/4)])

private lemma short_probability (hW : 0 < W) (hl : 8 ≤ l) (h : 16 * (l : ℝ) ≤ log W) :
    exp (-(exp (-(log W / 4)) * l)) ≤ 1 - 4^l * (exp (log W / 2)/W) := by
  let b := exp (-(log W / 4))
  have hb : 0 < b := exp_pos _
  have hb' : b ≤ 1/2 := exp_quarter_small hl h
  have hl' : (8:ℝ) ≤ l := by exact_mod_cast hl
  have hpow : 4^l * (exp (log W / 2)/W) ≤ b := by
    have hr : (4:ℝ) ≤ exp 3 := by linarith [add_one_le_exp 3]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hr l)
      (by positivity : 0 ≤ exp (log W / 2)/W)).trans ?_
    rw [← exp_nat_mul, ← mul_div_assoc, ← exp_add, div_le_iff₀ hW]
    unfold b
    conv_rhs => rhs; rw [← exp_log hW]
    rw [← exp_add, exp_le_exp]
    linarith
  refine le_trans (b := 1-b) ?_ (sub_le_sub_left hpow _)
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
  change 1 ≤ (1-b) * exp (b*l)
  have hprod : 2*b ≤ b*l := by nlinarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (b*l))
    (show 0 ≤ 1-b by linarith))
  have he := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 1-b by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hb' hb.le]

private lemma short_error {A : ℝ} (hl : 8 ≤ l) (h : 16 * (l : ℝ) ≤ A)
    (hm : 2*m ≤ l) (hm' : l ≤ 2*m+1) :
    2 * (2*(m : ℝ)+1) ≤ exp (-(A/4)) * exp (A/2) ∧
      2 * (2*(m : ℝ)+1) * exp (-(A/4))^m ≤ exp (-(A/16*l)) := by
  have hl' : (8:ℝ) ≤ l := by exact_mod_cast hl
  have hlm : 2*(m : ℝ) ≤ l := by exact_mod_cast hm
  have hml : (l : ℝ) ≤ 2*m+1 := by exact_mod_cast hm'
  have hh : 2 * (2*(m : ℝ)+1) ≤ exp (A/4) := by linarith [add_one_le_exp (A/4)]
  constructor
  · rw [← exp_add, show -(A/4)+A/2 = A/4 by ring]
    exact hh
  · refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ exp (-(A/4))^m)).trans ?_
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    nlinarith [mul_nonneg (show 0 ≤ A by linarith)
      (show 0 ≤ 4*(m:ℝ)-4-l by linarith)]

/-- An explicit success probability and commutator bound in every containing
volume, at each admissible length. The event is local to the tested interval. -/
theorem short_interval (W : ℝ) (x : ℤ) (l : ℕ) (hW : 0 < W)
    (hl : 8 ≤ l) (h : 16 * (l : ℝ) ≤ log W) :
    ∃ G : Set (ℤ → ℝ),
      MeasurableSet[localSpace field (↑(Finset.Ioc x (x+l)) : Set ℤ)] G ∧
      LocalLower field disorder ↑(Finset.Ioc x (x+l)) G
        (exp (-(exp (-(log W / 4)) * l))) ∧
      ∀ ω ∈ G, ∀ Λ : Finset ℤ, Finset.Ioc x (x+l) ⊆ Λ →
        Insulating Λ W ω x l (exp (-(log W / 16 * l))) := by
  let I := Finset.Ioc x (x+l)
  let δ := exp (log W / 2)
  have hd : 0 < δ := exp_pos _
  refine ⟨{ω | Clean I W δ ω},clean_measurable _ _ _,?_,?_⟩
  · refine (clean_lower (I := I) hW hd.le (fun i _ => conditional_field i)).mono ?_
    have hc : I.card = l := by dsimp [I]; rw [Int.card_Ioc]; omega
    rw [hc]
    exact short_probability hW hl h
  · intro ω hg Λ hI
    have hm : 2*(l/2) ≤ l := by omega
    have he := short_error hl h hm (by omega)
    exact Clean.insulating hg hI (by omega : 1 ≤ l/2) hm hd (exp_pos _).le
      (exp_quarter_small hl h) he.1 he.2

end Mbl.Heisenberg.Rotation

