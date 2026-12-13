module

public import Kpz.Profile.WaveReferenceWidth
public import Mathlib.Data.Fin.Rev
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A finite test for negative covariances

A nonnegative sum of all pair covariances prevents all off-diagonal
terms from lying below a prescribed line. Pairing a column with its
reflection bounds the mean separation in each row by half the diameter.
This argument applies to signed correlations.
-/

@[expose] public section

noncomputable section

open Finset

namespace Kpz.Profile.UniformColour.Certificate.Grid

def point (i : Fin 2001) : ℝ := 5 * i.val

lemma bounds (i : Fin 2001) : 0 ≤ point i ∧ point i ≤ 10000 := by
  have hi : (i.val : ℝ) ≤ 2000 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold point
  exact ⟨by positivity, by linarith only [hi]⟩

lemma apart {i j : Fin 2001} (h : i ≠ j) :
    5 ≤ |point i - point j| ∧ |point i - point j| ≤ 10000 := by
  obtain ⟨hi,hi'⟩ := bounds i
  obtain ⟨hj,hj'⟩ := bounds j
  refine ⟨?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  rcases lt_or_gt_of_ne h with hij | hij
  · have hk : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt hij
    apply le_trans _ (neg_le_abs _)
    unfold point
    linarith only [hk]
  have hk : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt hij
  apply le_trans _ (le_abs_self _)
  unfold point
  linarith only [hk]

private lemma paired (i j : Fin 2001) :
    |point i - point j| + |point i - point (Fin.revPerm j)| ≤ 10000 := by
  have h : point (Fin.revPerm j) = 10000 - point j := by
    change point j.rev = _
    have h' : j.rev.val + j.val = 2000 := by rw [Fin.val_rev]; omega
    have he : (j.rev.val : ℝ) + j.val = 2000 := by exact_mod_cast h'
    unfold point
    linarith only [he]
  rw [h]
  obtain ⟨hi,hi'⟩ := bounds i
  obtain ⟨hj,hj'⟩ := bounds j
  rcases abs_cases (point i - point j) with ⟨h₁,_⟩ | ⟨h₁,_⟩ <;>
    rcases abs_cases (point i - (10000-point j)) with ⟨h₂,_⟩ | ⟨h₂,_⟩ <;>
    linarith only [hi,hi',hj,hj',h₁,h₂]

lemma distance_sum (i : Fin 2001) : (∑ j, |point i - point j|) ≤ 2001*5000 := by
  have hs := sum_le_sum (s := univ) (fun j _ => paired i j)
  rw [sum_add_distrib, Equiv.sum_comp Fin.revPerm (fun j => |point i - point j|),
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hs
  linarith only [hs]

/-- Nonnegativity is required only for the sum on this one arithmetic progression. -/
theorem exists_distance {V : ℝ → ℝ} (h₀ : V 0 ≤ 1.25)
    (hs : 0 ≤ ∑ i, ∑ j, (V (point i-point j) - |point i-point j|)) :
    ∃ x : ℝ, 5 ≤ |x| ∧ |x| ≤ 10000 ∧
      |x|/10^7 - 0.0012 < V x - |x| := by
  by_contra! h
  have hu (i j : Fin 2001) :
      V (point i-point j) - |point i-point j| ≤
        |point i-point j|/10^7 - 0.0012 + if i = j then 1.2512 else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, sub_self, abs_zero]
      linarith only [h₀]
    rw [ite_eq_right hij, add_zero]
    exact h _ (apart hij).1 (apart hij).2
  have hr (i : Fin 2001) :
      (∑ j, (V (point i-point j) - |point i-point j|)) ≤ -0.1 := by
    refine (sum_le_sum (s := univ) fun j _ => hu i j).trans ?_
    rw [sum_add_distrib, sum_sub_distrib, ← sum_div, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, sum_ite_eq, ite_eq_left (mem_univ i)]
    linarith only [distance_sum i]
  have hbad := hs.trans (sum_le_sum (s := univ) fun i _ => hr i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hbad
  norm_num at hbad

end Kpz.Profile.UniformColour.Certificate.Grid
