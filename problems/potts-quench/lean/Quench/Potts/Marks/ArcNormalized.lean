module

public import Quench.Potts.Marks.ArcMarked

/-!
# Finite normalized pair comparison at all spatial separations

Both spin sums and the partition functions are measured in the
same two traces. This permits logarithmically growing aspect ratios
once those traces are compared with the full quantum partition
function.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Real Arc SpinTorus

variable {a b : ℂ} {x y C₀ H : ℝ}

theorem normalized_error (hx : 0 < x) (hy : 0 < y) (hc : 0 ≤ C₀)
    (ha : ‖a‖ ≤ C₀ * x) (hb : ‖a-b‖ ≤ C₀ * H) (hd : |x-y| ≤ H) :
    ‖a/(x:ℂ)-b/(y:ℂ)‖ ≤ 2 * C₀ * H / y := by
  have hx' : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have he : (a/(x:ℂ)-b/(y:ℂ)) * y = a-b + (a/(x:ℂ)) * (↑(y-x:ℝ):ℂ) := by
    rw [Complex.ofReal_sub]
    field_simp
    ring
  have hu : ‖a/(x:ℂ)‖ ≤ C₀ := by
    rw [norm_div,Complex.norm_of_nonneg hx.le,div_le_iff₀ hx]
    exact ha
  rw [le_div_iff₀ hy]
  conv_lhs => rhs;rw [← Complex.norm_of_nonneg hy.le]
  rw [← norm_mul,he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm]
  exact (add_le_add hb (mul_le_mul hu hd (abs_nonneg _) hc)).trans_eq (by ring)

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n M d h : ℕ} [NeZero n] [NeZero M] {l t u A β B : ℝ} {P : Bulk l}
  {S : RowSpectrum C n} {f : C → ℝ}

def rotated (P : Bulk l) (f : C → ℝ) (i : Fin M) (j : Fin n) :=
  correlation P f j i / unmarked C (scale P) (bond l) M n

theorem Orthonormal.rotated_bound (ho : S.Orthonormal) (D : Calibrated C P)
    (hf : ∀ c, (f c)^2 ≤ A) (i : Fin M) (j : Fin n) :
    |rotated P f i j| ≤ 2 * A := by
  rw [rotated,correlation,point_swap,unmarked_swap D (NeZero.pos _) (NeZero.pos _),
    ← Real.norm_eq_abs,← Complex.norm_real]
  have hx := zero_lt_one.trans_le (S.squareSize_ge D M)
  have hb := ho.cold_bound hf j l (M-i.val) i.val
  rw [Nat.sub_add_cancel i.isLt.le] at hb
  rw [show point (scale P) (bond l) f i j = correlation P f i j from rfl,ho.cold_read D,
    norm_div,Complex.norm_of_nonneg hx.le,div_le_iff₀ hx]
  exact hb

theorem Orthonormal.pair_error (ho : S.Orthonormal) (D : Calibrated C P)
    (hA : 0 ≤ A) (hf : ∀ c, (f c)^2 ≤ A) (e : ℝ) (i : Fin M) (j : Fin n)
    (hd : 0 < d) (hm : M ≤ n) (ht : 0 ≤ t) (ht' : |t-i.val| ≤ 3)
    (hu : 0 ≤ u) (hu' : |u-(M-i.val:ℕ)| ≤ 3) (hb : |t+u-M| ≤ 1)
    (hh : ∀ a b : ℕ, a+b=M → h ≤ retained d a + retained d b)
    (hZ : ∑ a, S.both l h a ≤ B * heatSize C l n (t+u)) :
    |Spatial.read e (t/velocity l) (u/velocity l) f f j.val n - rotated P f i j| ≤
      4 * A * pairCost d (M-i.val) i.val * B := by
  have hn := NeZero.pos n
  have hM := NeZero.pos M
  have hx := zero_lt_one.trans_le (S.squareSize_ge D M)
  have hy := heatSize_pos C l n (t+u)
  have ha := ho.cold_bound hf j l (M-i.val) i.val
  rw [Nat.sub_add_cancel i.isLt.le] at ha
  have h₁ := ho.marked_difference hf D j hn hd ((Nat.sub_le _ _).trans hm)
    (i.isLt.le.trans hm) hu hu' ht ht' (hh _ _ (Nat.sub_add_cancel i.isLt.le))
  have h₂ := S.size_difference D hn hd hm (add_nonneg ht hu) (by linarith : |t+u-M| ≤ 3)
    (h := h) (by simpa [retained] using hh M 0 (by simp))
  have h₃ : cost d / (1+M) ≤ pairCost d (M-i.val) i.val := by
    have hp := cost_pos d
    exact (div_le_div_of_nonneg_left hp.le (by positivity)
      (add_le_add_right (Nat.cast_le.mpr i.isLt.le) (1:ℝ))).trans
      (le_add_of_nonneg_left (by positivity))
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right h₃
    (sum_nonneg fun a _ => S.both_nonneg _ _ a))
  rw [mul_assoc (2*A)] at h₁
  have he := normalized_error hx hy (by positivity) ha h₁ h₄
  rw [abs_sub_comm,rotated,correlation,point_swap,unmarked_swap D hM hn,← Real.norm_eq_abs,
    ← Complex.norm_real,Complex.ofReal_sub,ho.hot_read,
    show point (scale P) (bond l) f i j = correlation P f i j from rfl,ho.cold_read D]
  refine he.trans ?_
  rw [div_le_iff₀ hy]
  have hp := pairCost_pos d (M-i.val) i.val
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hZ hp.le) (by positivity)).trans_eq ?_
  ring

end Quench.Potts.RowSpectrum
