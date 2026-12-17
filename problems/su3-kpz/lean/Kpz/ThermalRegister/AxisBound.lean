import Kpz.ThermalRegister.AxisSlot

/-!
# A uniform polynomial bound for all leading coefficients

Beyond a fixed height, the modulus of a factor is bounded by
1 + C/(n+1). Take C large enough for the finitely many initial
factors and compare to a power of (n+2)/(n+1). This makes the
product telescope without any asymptotic loss in the width.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker

namespace Kpz.ThermalRegister

variable {N : ℕ} {G : LieAlg N}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  (A : Rep G α) (B : Rep G β)

open Filter Topology

variable {A B} {J : Type} [Fintype J]
  {S : PairSpectrum A (contra A) J} {d : ℕ}

namespace Axis

variable {δ q : ℝ} {s m n : ℕ}

private def excess (δ q : ℝ) (n : ℕ) :=
  (|(δ+(n+q)) / base δ q n| - 1) * (n+1)

private lemma excess_tail (hd : 0 < δ) (hq : 0 < q) (hn : 2*δ + 1 ≤ (n:ℝ)) :
    excess δ q n ≤ 4*δ := by
  have ha : δ < n + q := by linarith
  rw [excess, base, ite_eq_right ha.ne', abs_div,
      abs_of_pos (show 0 < δ + (n + q) by positivity),
      abs_of_neg (sub_neg.mpr ha), neg_sub]
  have hb := sub_pos.mpr ha
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hn hd.le, mul_pos hd hq]

private lemma excess_bound (hd : 0 < δ) (hq : 0 < q) :
    ∃ p : ℕ, ∀ n, excess δ q n ≤ p := by
  obtain ⟨b,hb⟩ := exists_nat_gt (2*δ+1)
  obtain ⟨p,hp⟩ := exists_nat_gt (4*δ + ∑ n ∈ range b, |excess δ q n|)
  refine ⟨p,fun n => le_trans ?_ hp.le⟩
  by_cases h : n < b
  · apply le_trans (le_abs_self _)
    exact le_trans (Finset.single_le_sum (f := fun n => |excess δ q n|)
      (fun j _ => abs_nonneg _) (mem_range.mpr h)) (le_add_of_nonneg_left (by positivity))
  apply le_trans (excess_tail hd hq (hb.le.trans (by exact_mod_cast le_of_not_gt h)))
  exact le_add_of_nonneg_right (by positivity)

lemma residue_bound (hd : 0 < δ) (hq : 0 < q) :
    ∃ p : ℕ, ∀ m n, |residue δ q m n 0| ≤ (1 + 1 / (n+1:ℝ))^p := by
  obtain ⟨p,hp⟩ := excess_bound hd hq
  refine ⟨p,fun m n => ?_⟩
  have hn : 0 < 1 / (n+1:ℝ) := by positivity
  apply le_trans _ (one_add_mul_le_pow (show -2 ≤ 1 / (n+1:ℝ) by linarith) p)
  rcases lt_or_ge n m with h | h
  · rw [residue_used h, ← mul_div_assoc, mul_one, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    exact hp n
  rw [residue_unused h, abs_one]
  exact le_add_of_nonneg_right (by positivity)

lemma telescope (s : ℕ) : ∏ n ∈ range s, (1 + 1 / (n+1:ℝ)) = s + 1 := by
  induction s with
  | zero => simp
  | succ n ih =>
    rw [prod_range_succ, ih, Nat.cast_succ]
    field_simp

theorem lead_upper (hd : 0 < δ) (hq : 0 < q) :
    ∃ p : ℕ, ∀ s m, |lead δ q s m 0| ≤ (s+1:ℝ)^p := by
  obtain ⟨p,hp⟩ := residue_bound hd hq
  refine ⟨p,fun s m => ?_⟩
  rw [lead,abs_prod,← telescope s,← Finset.prod_pow]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hp m _

end Axis

end Kpz.ThermalRegister
