import Kpz.ThermalState.Ward

/-!
# Comparing a current with a single ordered pair

The ordered Yangian charge grows with the box. To pass from the free
expectation to the state on the line we first treat one of its terms.
If the two sites are close to the current, the product is far from
both ends. Otherwise the current and the two spins are three centred
insertions of large diameter, even after the box is enlarged.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} [NeZero d] {η : Bond d} {h : Two d} {σ : ℝ}

open Kpz.Rows Kpz.Experiment
variable {t : ℕ} {M β : ℝ} {p q r : One d}

/-- The current at the cut followed by two specified spin insertions. -/
def currentPiece (η : Bond d) (q p r : One d) (n : ℕ) (x y : Fin (edges n+1)) :=
  chainJ η q n * (loc x p * loc y r)

def pieceSize (η : Bond d) (q p r : One d) := 2 * ‖η.h‖ * ‖q‖ * ‖p‖ * ‖r‖

theorem pieceSize_nonneg (η : Bond d) (q p r : One d) : 0 ≤ pieceSize η q p r := by
  unfold pieceSize
  positivity

theorem norm_currentPiece (η : Bond d) (q p r : One d) (n : ℕ) (x y : Fin (edges n+1)) :
    ‖currentPiece η q p r n x y‖ ≤ pieceSize η q p r := by
  rw [currentPiece, pieceSize, mul_assoc _ ‖p‖]
  exact (norm_mul_le _ _).trans (mul_le_mul (chainJ_bound _ _ _)
    ((norm_mul_le _ _).trans (mul_le_mul (norm_loc_op_le _ _) (norm_loc_op_le _ _)
      (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _) (by positivity))

def pushSite (l : ℕ) (x : Fin (edges n+1)) : Fin (edges (n+l)+1) :=
  ⟨l+x.val, by unfold edges at *; omega⟩

theorem push_size (n l : ℕ) : l + (edges n+1) ≤ edges (n+l)+1 := by unfold edges; omega

theorem pad_chainJ (η : Bond d) (q : One d) (n l : ℕ) :
    padL d 0 (edges (n+l)+1) l (edges n+1) (chainJ η q n) = chainJ η q (n+l) := by
  have h : (middle (n+l)).castSucc.val = l+(middle n).castSucc.val := by
    simp only [Fin.val_castSucc, middle]
    omega
  have h' : ((middle (n+l)).val:ℤ) = (l:ℤ)+(middle n).val := by simp only [middle]; omega
  rw [chainJ, chainJ, spinDeriv, spinDeriv, map_neg, map_smul, map_sub,
    padL_mul (push_size n l), padL_mul (push_size n l), chainBond, chainBond,
    pad_bond η (push_size n l), padL_loc (push_size n l) 0 _ _ h, h']

theorem pad_currentPiece (η : Bond d) (q p r : One d) (n l : ℕ) (x y : Fin (edges n+1)) :
    padL d 0 (edges (n+l)+1) l (edges n+1) (currentPiece η q p r n x y) =
      currentPiece η q p r (n+l) (pushSite l x) (pushSite l y) := by
  rw [currentPiece, currentPiece, padL_mul (push_size n l), padL_mul (push_size n l),
    pad_chainJ, padL_loc (push_size n l) 0 x (pushSite l x) rfl,
    padL_loc (push_size n l) 0 y (pushSite l y) rfl]

def wide (n t : ℕ) (x y : Fin (edges n+1)) :=
  t = 0 ∨ min (middle n).val (min x.val y.val) + 8*t + 6 ≤ max (middle n).val (max x.val y.val)

theorem wide_push (l : ℕ) {x y : Fin (edges n+1)} (hg : wide n t x y) :
    wide (n+l) t (pushSite l x) (pushSite l y) := by
  simp only [wide, pushSite, middle] at hg ⊢
  omega

theorem small_piece (η : Bond d) (q p r : One d) (l : ℕ) {x y : Fin (edges n+1)}
    (hg : ¬wide n (n/64) x y) :
    let U := currentPiece η q p r (n+l) (pushSite l x) (pushSite l y)
    After (l+3*(n/64)+2) U ∧ Before (l+edges n-3*(n/64)) U := by
  have hc := around_chainJ η q (n+l) 0
  have hx := around_loc 0 (pushSite l x) p
  have hy := around_loc 0 (pushSite l y) r
  refine ⟨(hc.after.weaken ?_).mul ((hx.after.weaken ?_).mul (hy.after.weaken ?_)),
    (hc.before.weaken ?_).mul ((hx.before.weaken ?_).mul (hy.before.weaken ?_))⟩
  all_goals simp only [wide, pushSite, middle, edges] at hg ⊢; omega

variable (B : Buffer M) (hβ : correctionBound η β ≤ M)
  (hq : ∀ n, gibbs (chainH η n) β (chainJ η q n) = 0)
  (hp : ZeroSpin η β p) (hr : ZeroSpin η β r)
include hβ hq hp hr

theorem wide_piece (n : ℕ) (x y : Fin (edges n+1)) (hg : wide n t x y) :
    ‖gibbs (chainH η n) β (currentPiece η q p r n x y)‖ * B.q^t ≤
      B.coeff * pieceSize η q p r := by
  have hh := B.coeff_pos
  have hx := norm_loc_op_le x p
  have hy := norm_loc_op_le y r
  have hc := chainJ_bound η q n
  refine (triple_decay B hβ (around_chainJ η q n t) (around_loc t x p) (around_loc t y r)
    hg (hq n) (hp _ x) (hr _ y)).trans ?_
  unfold pieceSize
  rw [← mul_assoc B.coeff _ ‖r‖, ← mul_assoc B.coeff _ ‖p‖]
  gcongr

theorem piece_compare (n l : ℕ) (x y : Fin (edges n+1)) :
    ‖gibbs (chainH η n) β (currentPiece η q p r n x y) -
      gibbs (chainH η (n+l)) β (currentPiece η q p r (n+l) (pushSite l x) (pushSite l y))‖ *
      B.q^(n/64) ≤ (2*B.coeff + 2*B.change) * pieceSize η q p r := by
  have hc := B.coeff_pos
  have hd := B.change_pos
  have hs := pieceSize_nonneg η q p r
  by_cases hg : wide n (n/64) x y
  · refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg B.qpos.le _)).trans ?_
    rw [add_mul]
    refine (add_le_add (wide_piece B hβ hq hp hr n x y hg)
      (wide_piece B hβ hq hp hr _ _ _ (wide_push l hg))).trans ?_
    linarith [mul_nonneg hd.le hs]
  obtain ⟨ha,hb⟩ := small_piece η q p r l hg
  refine (compare_intervals η B hβ (push_size n l) _ _ (pad_currentPiece η q p r n l x y)
    ha hb (by unfold edges; omega) (t := n/64) le_rfl (by unfold edges; omega)).trans ?_
  exact mul_le_mul (by linarith) (norm_currentPiece _ _ _ _ _ _ _) (norm_nonneg _) (by positivity)

end Kpz.ThermalState
