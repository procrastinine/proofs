module

public import Mbl.Heisenberg.Selection.Conditional
public import Mbl.Heisenberg.Selection.Choice

/-!
# Probability that a cell has no clean cut

The probability for a single rejected strip is bounded using the
field-gap estimate. The candidate strips within a cell are disjoint,
so the bound is raised to the number of candidates without any cost
for the size of the chain.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Windows

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory

variable {b : Grid} {w : Windows b} {u : ℝ} {r : ℕ} {mesh : Mesh u r}

lemma sites_exponent (w : Windows b) (k : ℤ) (i : Fin w.t) :
    2*(w.cut k i).sites.card ≤ 6*b.B := by
  rw [Cut.sites,Int.card_Ioc,cut_width]
  have := w.size_lower
  omega

lemma candidate_count (w : Windows b) (hB : (2:ℝ)^(6*b.B) ≤ u) :
    (w.t : ℝ) ≤ u := by
  have ht : w.t ≤ b.B := by
    rw [w.cell_size]
    exact Nat.le_mul_of_pos_right _ (by omega)
  refine le_trans ?_ hB
  exact_mod_cast le_trans (show w.t ≤ 6*b.B by omega) (Nat.lt_two_pow_self).le

lemma rejected_upper (w : Windows b) (hu : 2^20 ≤ u) (hB : (2:ℝ)^(6*b.B) ≤ u)
    (k : ℤ) (i : Fin w.t) :
    LocalUpper field disorder (w.cut k i).sites (w.rejected u k i) (u^(-60:ℤ)) := by
  have hu' : 2 ≤ u := le_trans (by norm_num) hu
  have hu₀ : 0 < u := by linarith
  have hp : (4:ℝ)^(w.cut k i).sites.card ≤ u := by
    rw [show (4:ℝ) = 2^2 by norm_num,← pow_mul]
    exact (pow_le_pow_right₀ (by norm_num) (w.sites_exponent k i)).trans hB
  refine (clean_upper (I := (w.cut k i).sites) zero_lt_one
    (show 0 ≤ 2*(u^64)⁻¹ by positivity) (fun j _ => conditional_field j)).mono ?_
  rw [div_one]
  refine (mul_le_mul hp (mul_le_mul_of_nonneg_right hu' (by positivity : 0 ≤ (u^64)⁻¹))
    (by positivity) hu₀.le).trans ?_
  rw [← mul_assoc,← sq]
  have he : u^(2:ℤ) * u^(-64:ℤ) ≤ u^(-60:ℤ) := by
    rw [← zpow_add₀ hu₀.ne']
    exact zpow_le_zpow_right₀ (by linarith) (by decide)
  rwa [_root_.zpow_neg,zpow_ofNat,zpow_ofNat] at he

lemma misses_upper (w : Windows b) (hu : 2^20 ≤ u) (hB : (2:ℝ)^(6*b.B) ≤ u)
    (k : ℤ) :
    LocalUpper field disorder (b.span k k) (w.misses u k) ((u^(-60:ℤ))^w.t) := by
  have hp : 0 ≤ u^(-60:ℤ) := (zpow_pos (lt_of_lt_of_le (by norm_num) hu) _).le
  rw [misses]
  split
  · rename_i hk
    have hd (i j : Fin w.t) (h : i ≠ j) :
        Disjoint ((w.cut k i).sites : Set ℤ) ((w.cut k j).sites : Set ℤ) :=
      disjoint_coe.mpr ((w.cut_strips_disjoint k h).mono
        (w.cut k i).sites_sub (w.cut k j).sites_sub)
    simpa only [Fintype.card_fin] using
      LocalUpper.disjoint_inter (U := (b.span k k : Set ℤ)) hp (w.rejected_local u k)
        (fun i => (w.cut k i).sites_sub.trans (w.cut_strip k hk i)) hd (w.rejected_upper hu hB k)
  · exact LocalUpper.empty (pow_nonneg hp _)

lemma misses_near (w : Windows b) (hu : 2^20 ≤ u) (hB : (2:ℝ)^(6*b.B) ≤ u)
    (ht : w.t = 10*r) {k l : ℤ} (h : k-1 ≤ l) (h' : l ≤ k+1) :
    LocalUpper field disorder (b.around k R) (w.misses u l) (u^(-40*(r:ℤ))) := by
  refine ((w.misses_upper hu hB l).enlarge (cell_around h h')).mono ?_
  rw [ht,← zpow_natCast,← _root_.zpow_mul]
  exact zpow_le_zpow_right₀ (le_trans (by norm_num) hu) (by omega)

end Mbl.Heisenberg.Rotation.Windows
