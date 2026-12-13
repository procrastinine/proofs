module

public import Quench.Three.Line.Shrink
public import Quench.Three.Line.Period
public import Quench.Potts.Columns.Centred

/-!
# A relative finite-size error for each Matsubara coefficient
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open SpinTorus RowSpectrum Real Spectral
open scoped Classical

variable {M m l : ℕ} {f : Colour → ℝ}
local notation "Ω₀" => (ringVacuum Colour M)
local notation "X" => (Fin M → Colour)

namespace Period

variable [NeZero M] {S : RowSpectrum Colour M} {L d : ℕ} {U : ℝ}

theorem inner (h : IsolatedVacuum S) (hu : S.squareSize ell M ≤ U)
    (f : Colour → ℝ) (k : ℤ) (hj : 2*j ≤ L) (hl : 2*M ≤ L) (hd : d ≤ M) (hd' : d ≤ j) :
    |S.squareMode ell f k j (L-j) / S.squareSize ell L - vacuumMode S f k j| ≤
      (1+U) * factor M L j * S.squareMode ell f k d (M-d) := by
  have hz := S.squareSize_ge calibrated L
  have hp := zero_lt_one.trans_le hz
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp]
  refine (div_le_self (abs_nonneg _) hz).trans ?_
  have hs := sum_le_sum (s := univ) (fun i _ => subtract h f k hj hl hd hd' i)
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.sum_mul,← mode_outgoing,
    ← squareSize] at hs
  refine le_trans ?_ (hs.trans ?_)
  · rw [mode_outgoing,squareSize,Finset.sum_mul,← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hx := vacuum_le_square h f k d (M-d)
  have hy := (zero_le_one.trans (S.squareSize_ge calibrated M)).trans hu
  have hf := mul_le_mul hu hx (vacuumMode_nonneg _ _ _ _) hy
  linarith [mul_le_mul_of_nonneg_left hf (factor_pos M L j).le]

def observed (S : RowSpectrum Colour M) (f : Colour → ℝ) (k : ℤ) (L : ℕ) (i : ℤ) :=
  if Spatial.included L i then
    S.squareMode ell f k i.natAbs (L-i.natAbs) / S.squareSize ell L else 0

theorem at_site (h : IsolatedVacuum S) (hu : S.squareSize ell M ≤ U)
    (ho : S.Orthonormal) (hf : ∑ i, f i = 0)
    (hz : ∀ i ∈ Modular.window S origin, ∀ b ∈ Modular.window S origin, S.spin f i b = 0)
    (hg : 1 ≤ growth Colour normalization M) (k : ℤ) (hl : 2*M ≤ L) (i : ℤ) :
    |observed S f k L i - vacuumMode S f k i.natAbs| ≤
      (1+U) * factor M L i.natAbs * (row f M i.natAbs + meanSpin normalization f M) := by
  have hU := (zero_le_one.trans (S.squareSize_ge calibrated M)).trans hu
  have hF := factor_pos M L i.natAbs
  obtain ⟨t,ht,ht',he⟩ := one_row ho hf hg k i.natAbs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  unfold observed
  split_ifs with hi
  · exact inner h hu f k (Spatial.included_abs hi) hl ht.le ht'
  have hi' : L ≤ 2*i.natAbs := le_of_not_gt (mt Spatial.included_of_abs hi)
  rw [zero_sub,abs_neg,abs_of_nonneg (vacuumMode_nonneg _ _ _ _)]
  have hu' := vacuum_le_square h f k t (M-t)
  have ht'' := vacuumMode_nonneg S f k t
  refine (h.long hz k ht').trans (mul_le_mul ?_ hu' ht'' (by positivity))
  exact (shorten_exp ht.le (by omega) (by omega)).trans
    (le_mul_of_one_le_left hF.le (by linarith))

theorem observed_sum (S : RowSpectrum Colour M) (f : Colour → ℝ) (k : ℤ)
    (L : ℕ) (p : ℝ) : Summable (fun j : ℤ => cos (p*j)*observed S f k L j) := by
  refine summable_of_ne_finset_zero (s := Icc (-(L:ℤ)) (L:ℤ)) fun j hj => ?_
  have hh : ¬Spatial.included L j := by rw [mem_Icc] at hj;unfold Spatial.included;omega
  rw [observed,ite_eq_right hh,mul_zero]

end Period

end Quench.Potts.Three.Magnetic
end
