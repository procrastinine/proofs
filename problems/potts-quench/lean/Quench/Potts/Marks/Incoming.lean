module

public import Quench.Potts.Marks.Compressed

/-!
# Large incoming energies and small thermal circumferences

When the incoming energy is of microscopic order or the longer
chosen time arc vanishes, the number of states suffices. The slit
lower bound is used only to pay for the square of the point spin
after normalization by its mean on the reference square.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.RowSpectrum

open Real SpinTorus

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n N : ℕ} {l u H K δ r B A W Y : ℝ} {P : Bulk l}

theorem large_ceiling (hd : 0 < δ) (hr : 0 < r) (hl : r*N ≤ n)
    (hK : 1 ≤ K) (hg : δ*(slope*n) < 1 ∨ slope*n < K) :
    (N:ℝ) ≤ (2 / (slope*r)) * exp (δ*K/2 + 1/δ) := by
  have hp := slope_pos
  have hk := zero_lt_one.trans_le hK
  have h : δ*(slope*n) ≤ δ*K + 1 := by
    rcases hg with h|h
    · linarith [mul_pos hd hk]
    linarith [mul_lt_mul_of_pos_left h hd]
  have ht := (mul_le_mul_of_nonneg_left hl
    (show 0 ≤ δ*slope by positivity)).trans (show δ*slope*n ≤ δ*K+1 by linarith)
  have h₁ : (N:ℝ) ≤ (δ*K+1) / (δ*slope*r) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine h₁.trans ?_
  have h₂ : δ*K+1 ≤ 2 * exp (δ*K/2) := by linarith [add_one_le_exp (δ*K/2)]
  have h₃ : 1/δ ≤ exp (1/δ) := by linarith [add_one_le_exp (1/δ)]
  calc
    _ = (δ*K+1) * (1/δ) / (slope*r) := by field_simp
    _ ≤ (2 * exp (δ*K/2)) * exp (1/δ) / (slope*r) :=
      div_le_div_of_nonneg_right (mul_le_mul h₂ h₃ (by positivity) (by positivity)) (by positivity)
    _ = _ := by rw [exp_add];ring

variable [NeZero n] {S : RowSpectrum C n} {f : C → ℝ} (h : S.Orthonormal)

theorem inverse_normalization (hN : 0 < N) (hW : 0 < W) (hA : W/N ≤ A) :
    1 ≤ (N:ℝ) / W * A := by
  have ht := mul_le_mul_of_nonneg_left hA
    (show 0 ≤ (N:ℝ) / W by positivity)
  exact le_trans (le_of_eq (by field_simp)) ht

include h in
theorem Orthonormal.large_window
    (hd : 0 < δ) (hr : 0 < r) (hN : 0 < N) (hl : r*N ≤ n)
    (hK : 1 ≤ K) (hH : 1 ≤ H) (hg : δ*(slope*n) < 1 ∨ slope*n < K)
    (hu : 1 < u) (hW : 0 < W) (hA : W/N ≤ A)
    (hY : 0 < Y) (hf : ∀ i, (f i)^2 ≤ Y)
    (hc : (S.below l K).card ≤ exp (B/(δ/2) + (δ/2)*K)) :
    S.MatrixBound f l K H u
      (2*Y/(W*slope*r) * exp ((2*B+1)/δ + δ*K) * A) := by
  have ha : 0 ≤ A := (by positivity : 0 ≤ W/N).trans hA
  have hp := slope_pos
  refine MatrixBound.of_column ?_ hH hu (by positivity)
  have h₁ := inverse_normalization hN hW hA
  have h₂ := (h.column_rank f hf l K H)
  have h₃ := mul_le_mul_of_nonneg_right hc hY.le
  have h₄ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (large_ceiling hd hr hl hK hg) hW.le) ha
  refine (h₂.trans h₃).trans ((le_mul_of_one_le_right (by positivity :
    0 ≤ exp (B/(δ/2)+(δ/2)*K) * Y) (h₁.trans h₄)).trans_eq ?_)
  rw [show (2*B+1)/δ + δ*K =
      (B/(δ/2)+(δ/2)*K) + (δ*K/2 + 1/δ) by ring,exp_add (B/(δ/2)+(δ/2)*K) (δ*K/2 + 1/δ)]
  ring

omit [DecidableEq C] in
theorem unit_spin_bound {g : C → ℝ} (h : FK.spinVariance g = 1) (i : C) :
    (g i)^2 ≤ q C := by
  have hp : 0 < q C := Nat.cast_pos.mpr Fintype.card_pos
  rw [FK.spinVariance,div_eq_iff hp.ne',one_mul] at h
  rw [sq,← h]
  exact single_le_sum (s := univ) (f := fun c => g c * g c) (fun _ _ => mul_self_nonneg _)
    (mem_univ i)

end Quench.Potts.RowSpectrum
