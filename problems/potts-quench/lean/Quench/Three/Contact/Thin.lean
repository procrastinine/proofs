module

public import Quench.Three.Contact.Weights
public import Quench.Potts.Contact.Rectangles

/-!
# Separating the exterior vacuum on a thin torus

Shorten one side of the large square, rotate, and separate the
exterior vacuum. The excited part gains an exponential factor when
the other side is shortened. No estimate on a point spin is used
in this step.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Real SpinTorus FK Spectral RowSpectrum Modular

variable {f : Colour → ℝ} {γ ζ z L d : ℝ}

variable {n m j : ℕ}

theorem pairBlock_extend [NeZero n] (S : RowSpectrum Colour n) (f : Colour → ℝ)
    (hj : j ≤ n) (hm : n ≤ m) (i k : Fin n → Colour) :
    S.pairBlock normalization f j m i k =
      S.base normalization i^(m-n) * S.pairBlock normalization f j n i k := by
  rw [S.pairBlock_factor _ _ (hj.trans hm),S.pairBlock_factor _ _ hj,
    mul_left_comm _ (S.pairBlock _ _ _ _ _ _),← pow_add,show m-n+(n-j) = m-j by omega]

theorem vacuumBlock_le [NeZero n] (S : RowSpectrum Colour n) (hs : S.Orthonormal)
    (f : Colour → ℝ) (hj : j ≤ n) (hm : n ≤ m)
    (hg : ∀ i ∈ Modular.window S origin, 1 ≤ S.base normalization i) :
    vacuumBlock S f j ≤ moment normalization f n m j := by
  rw [hs.moment_pairs calibrated]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (Modular.window S origin)) (fun _ _ _ =>
      sum_nonneg fun _ _ => S.pairBlock_nonneg _ _ _ _ _ _))
  refine sum_le_sum fun i hi => sum_le_sum fun k _ => ?_
  rw [pairBlock_extend S f hj hm]
  exact le_mul_of_one_le_left (S.pairBlock_nonneg _ _ _ _ _ _) (one_le_pow₀ (hg i hi))

theorem penalty_eq : penalty Colour = 1 := by norm_num [penalty,q,Colour]

theorem shrink_square (f : Colour → ℝ) (hj : 0 < j) (hn : j ≤ n) (hm : n ≤ m) :
    moment normalization f m m j ≤ exp 1 * moment normalization f n m j := by
  let : NeZero m := ⟨(hj.trans_le (hn.trans hm)).ne'⟩
  have hp := moment_nonneg calibrated f n m j
  rw [moment_swap _ _ hj hn (hn.trans hm)] at hp ⊢
  have h₁ : moment normalization f m m j ≤ growth Colour normalization m ^ (m-n) *
      moment normalization f m n j := by
    rw [moment_eq,moment_eq]
    exact shorten_time (ringVacuum Colour m) _ (bond_dual calibrated)
      (bond_pos calibrated.ang calibrated.acute) f hn hm
  refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hp)
  refine (growth_upper calibrated (NeZero.pos m) (m-n)).trans (exp_le_exp.mpr ?_)
  rw [penalty_eq,one_mul,div_le_one (by exact_mod_cast NeZero.pos m)]
  exact_mod_cast Nat.sub_le m n

theorem thin_rectangle (f : Colour → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (S : RowSpectrum Colour n), S.Orthonormal →
      ∀ j m : ℕ, j ≤ n → n ≤ m →
      moment normalization f n m j ≤ exp ((m:ℝ)/n) * vacuumBlock S f j +
        exp (-(((m:ℝ)/n)-1)/4) * moment normalization f n n j := by
  filter_upwards [origin_window,Contact.base_bound (d := 1/4) (by linarith [pi_gt_three]),
    eventually_gt_atTop 0] with n ho hb hn
  intro _ S hs j m hj hm
  rw [hs.moment_pairs calibrated,hs.moment_pairs calibrated,vacuumBlock,
    Finset.mul_sum,Finset.mul_sum,show Modular.window S origin =
      univ.filter (fun i => i ∈ Modular.window S origin) by ext; simp,
    sum_filter,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let V := ∑ k, S.pairBlock normalization f j n i k
  have hp : 0 ≤ V := sum_nonneg fun _ _ => S.pairBlock_nonneg _ _ _ _ _ _
  simp only [pairBlock_extend S f hj hm,← Finset.mul_sum]
  split
  · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ hp)
      (mul_nonneg (exp_pos _).le hp)
    refine (calibrated.centre_upper (S.line i) hn (m-n)).trans (exp_le_exp.mpr ?_)
    rw [penalty_eq, one_mul]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
  rename_i hi
  rw [zero_add]
  refine mul_le_mul_of_nonneg_right ?_ hp
  have he : 0 < (S.line i).gap (ringVacuum Colour n) ell :=
    by_contra fun h => hi ((ho S i).mpr h)
  refine (pow_le_pow_left₀ (S.base_nonneg _ _) (hb S i he) (m-n)).trans_eq ?_
  rw [← exp_nat_mul,Nat.cast_sub hm]
  congr 1
  field_simp

def vacuumLoss (r : ℝ) := exp (1+r)
def excitedLoss (r : ℝ) := exp (1-(r-1)/4)

theorem thin_square (f : Colour → ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (S : RowSpectrum Colour n), S.Orthonormal →
      ∀ j m : ℕ, 0 < j → j ≤ n → n ≤ m →
      moment normalization f m m j ≤ vacuumLoss ((m:ℝ)/n) * vacuumBlock S f j +
        excitedLoss ((m:ℝ)/n) * moment normalization f n n j := by
  filter_upwards [thin_rectangle f] with n h
  intro _ S hs j m hp hj hm
  refine (shrink_square f hp hj hm).trans
    ((mul_le_mul_of_nonneg_left (h S hs j m hj hm) (exp_pos _).le).trans_eq ?_)
  rw [mul_add,← mul_assoc,← mul_assoc,← exp_add,← exp_add,vacuumLoss,excitedLoss]
  ring_nf

end Quench.Potts.Three.Magnetic
end
