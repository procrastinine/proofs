import Kpz.Profile.WaveLagCross
import Kpz.Profile.WaveAbelDecay

/-!
# From auxiliary relaxation to binomial moment decay

The crossed cut controls the initial difference independently of
the size of the auxiliary matrices. For late times a contraction on
each of the two initial charges suffices, with a polynomial prefactor.
-/

noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {d : ℕ} [NeZero d]

variable {G : Gate α d} {Q : Matrix α α ℂ} {x : Hs d}


lemma averaged_norm (x : Hs d) (l : ℕ) : ‖averaged x l‖ ≤ ‖x‖ := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    rw [averaged,averageShift,norm_smul,norm_div,norm_one,show ‖(2:ℂ)‖ = 2 by norm_num]
    have ht := norm_add_le (averaged x l) (Sh (-1) (averaged x l))
    rw [(Sh (-1)).norm_map] at ht
    linarith

theorem norm_moment_uniform (x : Hs d) (l : ℕ) :
    ‖⟪x,averaged x l⟫_ℂ‖ ≤ ‖x‖^2 := by
  rw [sq]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (averaged_norm x l) (norm_nonneg _))

theorem norm_moment_channels (G : Gate α d) (H : Gate β d) (Q : Matrix α α ℂ)
    (P : Matrix β β ℂ) (l : ℕ) :
    let z := G.bn Q 0 - H.bn P 0
    ‖⟪z,averaged z l⟫_ℂ‖ ≤ ‖z‖ *
      (normalizedHS ((averageChannel G)^[l] Q) + normalizedHS ((averageChannel H)^[l] P)) := by
  intro z
  refine (norm_moment_le G H Q P l).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (norm_sub_le _ _).trans (add_le_add (G.norm_bn_le 0) (H.norm_bn_le 0))

variable {H : Gate β d} {P : Matrix β β ℂ} {B n U c : ℝ}

theorem moment_rate (hz : ‖G.bn Q 0 - H.bn P 0‖ ≤ B)
    {m : ℕ} (hn : 1 ≤ n) (hU : 0 < U) (hc : 0 < c)
    (h : ∀ l : ℕ, normalizedHS ((averageChannel G)^[l] Q) +
      normalizedHS ((averageChannel H)^[l] P) ≤ B * n ^ m * Real.exp (-(l:ℝ)*c/U^2))
    (l : ℕ) :
    let z := G.bn Q 0 - H.bn P 0
    ‖⟪z,averaged z l⟫_ℂ‖ ≤ B ^ 2 * Real.exp m / (1 + c/(U^2 * (1+Real.log n)))^l := by
  intro z
  have hp : 0 ≤ B := (norm_nonneg _).trans hz
  refine Abel.geometric_of_two_bounds hc hn hU (sq_nonneg _)
    ((norm_moment_uniform z l).trans (pow_le_pow_left₀ (norm_nonneg _) hz 2)) ?_
  refine (norm_moment_channels G H Q P l).trans ?_
  refine (mul_le_mul hz (h l) (add_nonneg (normalizedHS_nonneg _) (normalizedHS_nonneg _)) hp).trans_eq ?_
  ring

end Kpz.Profile.Cut
