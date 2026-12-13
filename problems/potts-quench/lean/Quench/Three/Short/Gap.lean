module

public import Quench.Three.Line.Shrink

/-!
# Positive spatial differences at zero angular frequency

Pair the two orders of the incoming and outgoing levels. Each
difference becomes the product of differences of two powers, with a
common nonnegative spin weight. For an incoming vacuum the longer
arc then pays for a uniform fraction of the projected difference.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open SpinTorus FK Spectral Real
open scoped Classical

variable {f : Colour → ℝ} {N m n j : ℕ} {u a C : ℝ}

open Heat RowSpectrum Period Modular

variable [NeZero n]

local notation "X" => (Fin n → Colour)
local notation "V" => (ringVacuum Colour n)

variable {S : RowSpectrum Colour n}


def pairDifference (S : RowSpectrum Colour n) (f : Colour → ℝ)
    (j : ℕ) (i b : Fin n → Colour) :=
  (S.squareEntry ell f 0 0 n i b - S.squareEntry ell f 0 j (n-j) i b) +
    (S.squareEntry ell f 0 0 n b i - S.squareEntry ell f 0 j (n-j) b i)

omit [NeZero n] in
theorem ratio_one_swap (S : RowSpectrum Colour n) (i b : X) :
    S.ratio b i = 1 ↔ S.ratio i b = 1 := by
  have he : S.ratio b i = star (S.ratio i b) := by
    simp only [RowSpectrum.ratio,star_mul,star_star]
  rw [he,← star_one (R := ℂ),star_inj,star_one]

theorem pairDifference_eq (S : RowSpectrum Colour n) (f : Colour → ℝ) (hj : j ≤ n) (i b : X) :
    pairDifference S f j i b =
      if S.ratio i b = 1 then
        ((S.line i).square V ell ^ j - (S.line b).square V ell ^ j) *
        ((S.line i).square V ell ^ (n-j) - (S.line b).square V ell ^ (n-j)) *
        ‖S.spin f i b‖^2 else 0 := by
  have h : ‖S.spin f b i‖ = ‖S.spin f i b‖ := by
    rw [spin,spin,S.entry_swap,norm_star]
  simp only [pairDifference,squareEntry,harmonic_zero,ratio_one_swap S i b,h,pow_zero,mul_one]
  split_ifs
  · have he (a : ℝ) : a^n = a^j * a^(n-j) := by rw [← pow_add,Nat.add_sub_of_le hj]
    rw [he,he]
    ring
  simp

theorem pairDifference_nonneg (S : RowSpectrum Colour n) (f : Colour → ℝ)
    (hj : j ≤ n) (i b : X) : 0 ≤ pairDifference S f j i b := by
  rw [pairDifference_eq S f hj]
  split_ifs
  · refine mul_nonneg ?_ (sq_nonneg _)
    rcases le_total ((S.line i).square V ell) ((S.line b).square V ell) with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ ((S.line i).square_nonneg _ _) h _))
        (sub_nonpos.mpr (pow_le_pow_left₀ ((S.line i).square_nonneg _ _) h _))
    exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ((S.line b).square_nonneg _ _) h _))
      (sub_nonneg.mpr (pow_le_pow_left₀ ((S.line b).square_nonneg _ _) h _))
  exact le_rfl

def projectionGap := 1 - exp (-(1/8))

theorem projectionGap_pos : 0 < projectionGap :=
  sub_pos.mpr (exp_lt_one_iff.mpr (by norm_num))

theorem IsolatedVacuum.projected_difference (h : IsolatedVacuum S) (f : Colour → ℝ) (hj : 2*j ≤ n)
    (i : X) (hi : i ∈ Modular.window S origin) :
    projectionGap * (outgoing S f 0 0 i - outgoing S f 0 j i) ≤
      ∑ b, pairDifference S f j i b := by
  rw [outgoing,outgoing,← sum_sub_distrib,Finset.mul_sum]
  refine sum_le_sum fun b _ => ?_
  simp only [pairDifference_eq S f (by omega : j ≤ n),harmonic_zero,h.equal i hi,one_pow,
    pow_zero,one_mul]
  split_ifs
  · by_cases hb : b ∈ Modular.window S origin
    · simp [h.equal _ hb]
    have hn := NeZero.pos n
    have hh := TraceBound.power_upper ((S.line b).square_nonneg _ _) (h.drop b hb) (n-j)
    have hs : projectionGap ≤ 1 - (S.line b).square V ell^(n-j) := by
      refine sub_le_sub_left (hh.trans (exp_le_exp.mpr ?_)) _
      have h₁ : 2*(j:ℝ) ≤ n := by exact_mod_cast hj
      rw [Nat.cast_sub (by omega : j ≤ n),div_le_iff₀ (by positivity)]
      linarith
    have h₂ := pow_le_one₀ ((S.line b).square_nonneg _ ell)
      ((S.line b).square_le_one V ell_pos.le ell_upper) (n := j)
    convert mul_le_mul_of_nonneg_right hs
      (mul_nonneg (sub_nonneg.mpr h₂) (sq_nonneg ‖S.spin f i b‖)) using 1 <;> ring
  simp

private theorem sum_swapped {α : Type*} [Fintype α] (g h : α → α → ℝ) :
    (∑ i, ∑ b, ((g i b-h i b)+(g b i-h b i))) =
      2 * ((∑ i, ∑ b, g i b)-(∑ i, ∑ b, h i b)) := by
  simp only [sum_add_distrib,sum_sub_distrib]
  rw [two_mul]
  congr 2 <;> rw [sum_comm]

theorem IsolatedVacuum.square_difference (h : IsolatedVacuum S) (f : Colour → ℝ)
    (hj : 2*j ≤ n) :
    projectionGap * (vacuumMode S f 0 0 - vacuumMode S f 0 j) ≤
      2 * (S.squareMode ell f 0 0 n - S.squareMode ell f 0 j (n-j)) := by
  have hh := sum_le_sum (fun i hi => h.projected_difference f hj i hi)
  rw [← Finset.mul_sum,sum_sub_distrib] at hh
  have hz : (∑ i ∈ Modular.window S origin, ∑ b, pairDifference S f j i b) ≤
      ∑ i, ∑ b, pairDifference S f j i b :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ =>
      sum_nonneg (fun b _ => pairDifference_nonneg S f (by omega : j ≤ n) i b))
  exact (hh.trans hz).trans_eq (sum_swapped (S.squareEntry ell f 0 0 n)
    (S.squareEntry ell f 0 j (n-j)))

end Quench.Potts.Three.Magnetic
end
