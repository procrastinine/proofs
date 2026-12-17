import Kpz.ThermalState.BulkOverlap

/-!
# Pair sums with arbitrary site selections

After grouping sites, a pair of microscopic spins can lie in one
cell or in distinct cells. The finite-interval comparison works with
any such choice of pairs. The only centering assumptions are that
the current and the two separate spins each have zero mean.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalState

open Kpz.Setting Kpz.Yangian

variable {d n : ℕ} [NeZero d] {η : Bond d} {β M : ℝ} {q : One d}
    {ι : Type} [Fintype ι] (p r : ι → One d)
    (S : ι → ∀ n : ℕ, Fin (edges n+1) → Finset (Fin (edges n+1)))

def orderedArray (n : ℕ) : Obs d (edges n+1) :=
  -Complex.I • ∑ a, ∑ j : Fin (edges n+1), ∑ i ∈ S a n j, loc i (p a) * loc j (r a)

lemma array_expand (n : ℕ) :
    chainJ η q n * orderedArray p r S n =
      -Complex.I • ∑ a, ∑ j : Fin (edges n+1), ∑ i ∈ S a n j,
        currentPiece η q (p a) (r a) n i j := by
  simp only [orderedArray,Matrix.mul_smul,Finset.mul_sum,currentPiece]

lemma array_window (n l : ℕ) :
    openWindow η β (chainJ η q n * orderedArray p r S n) l l =
    -Complex.I * ∑ a, ∑ j : Fin (edges n+1), ∑ i ∈ S a n j,
      gibbs (chainH η (n+l)) β (currentPiece η q (p a) (r a)
        (n+l) (pushSite l i) (pushSite l j)) := by
  rw [window_eq η β _ (by unfold edges; omega : l+edges n+l = edges (n+l)),array_expand]
  simp only [map_smul,map_sum,pad_currentPiece,gibbs_smul,gibbs_sum,chainH]

def Buffer.arrayCost (B : Buffer M) (η : Bond d) (q p r : One d) :=
  B.q * ((2 * B.coeff + 2 * B.change) * pieceSize η q p r)

lemma Buffer.arrayCost_nonneg (B : Buffer M) (η : Bond d) (q p r : One d) :
    0 ≤ B.arrayCost η q p r := by
  have hc := B.coeff_pos
  have hd := B.change_pos
  exact mul_nonneg B.qpos.le (mul_nonneg (by positivity) (pieceSize_nonneg ..))

variable (hj : ∀ n, gibbs (chainH η n) β (chainJ η q n) = 0)
    (hp : ∀ a, ZeroSpin η β (p a)) (hr : ∀ a, ZeroSpin η β (r a))

include hj hp hr

lemma array_window_bound (B : Buffer M) (hβ : correctionBound η β ≤ M) (n l : ℕ) :
    ‖gibbs (chainH η n) β (chainJ η q n * orderedArray p r S n) -
      openWindow η β (chainJ η q n * orderedArray p r S n) l l‖ ≤
      ((edges n+1:ℕ):ℝ)^2 * ((∑ a, B.arrayCost η q (p a) (r a)) * B.rho^n) := by
  have hc := B.coeff_pos
  have hd := B.change_pos
  have hv := B.rho_pos
  rw [array_window,array_expand,gibbs_smul]
  simp only [gibbs_sum,← mul_sub,← sum_sub_distrib]
  rw [norm_mul,norm_neg,Complex.norm_I,one_mul,sum_mul,Finset.mul_sum]
  refine norm_sum_le_of_le _ fun a _ => ?_
  have hk := B.arrayCost_nonneg η q (p a) (r a)
  rw [sq,mul_assoc]
  refine norm_box_sum _ (by positivity) fun j _ => norm_box_sum _ (by positivity) fun i _ => ?_
  exact B.unweight (mul_nonneg (by positivity) (pieceSize_nonneg ..))
    (piece_compare B hβ hj (hp a) (hr a) n l i j)

theorem orderedArray_same_limit :
    Tendsto (fun n => gibbs (chainH η n) β (chainJ η q n * orderedArray p r S n) -
      bulkValue η β (chainJ η q n * orderedArray p r S n)) atTop (𝓝 0) := by
  obtain ⟨B⟩ := buffer_exists (one_le_correctionBound η β)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (boxCost_tendsto_zero 2 (sum_nonneg (s:=univ) fun a _ => B.arrayCost_nonneg η q (p a) (r a))
      B.rho_pos.le B.rho_lt)
  exact le_of_tendsto ((tendsto_const_nhds (x:=gibbs (chainH η n) β
      (chainJ η q n * orderedArray p r S n))).sub
    (window_tendsto η β _)).norm (Eventually.of_forall (array_window_bound p r S hj hp hr B le_rfl n))

end Kpz.ThermalState
