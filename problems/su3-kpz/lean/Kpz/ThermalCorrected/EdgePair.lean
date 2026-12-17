import Kpz.ThermalCorrected.OpenInsertion

/-!
# Stability of a pair with one spin fixed at an open end

If the second site stays close to the first, adding one site at the far
end perturbs this expectation only exponentially. If it does not, both
expectations are already small by clustering. No irreducibility assumption
on the spins is used.
-/

noncomputable section

open Matrix Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Experiment
open Kpz.Yangian.Periodic Kpz.Yangian.Thermodynamic
namespace Kpz.ThermalState

variable {d n : ℕ} [NeZero d] {M β : ℝ} {η : Bond d} {q : One d}

def edgePair (q : One d) (i : Fin (n+1)) := loc 0 q * loc i q

theorem edgePair_norm (q : One d) (i : Fin (n+1)) : ‖edgePair q i‖ ≤ ‖q‖^2 := by
  rw [edgePair, sq]
  exact (norm_mul_le _ _).trans (mul_le_mul (norm_loc_op_le _ _) (norm_loc_op_le _ _)
    (norm_nonneg _) (norm_nonneg _))

omit [NeZero d] in
theorem edgePair_herm (hq : qᴴ = q) (i : Fin (n+1)) : (edgePair q i)ᴴ = edgePair q i := by
  rw [edgePair, conjTranspose_mul, conjTranspose_loc, conjTranspose_loc, hq, pair_comm]

theorem edgePair_grow (B : Buffer M) (hm : correctionBound η β ≤ M)
    (hz : ZeroSpin η β q) (i : Fin (n+1)) :
    ‖gibbs (η.HZ 0 (n+1)) β (edgePair q i) -
      gibbs (η.HZ 0 (n+2)) β (edgePair q i.castSucc)‖ ≤
      B.q * B.pairConstant q * B.rho^n := by
  apply B.unweight (B.pairConstant_nonneg q)
  have hc := B.coeff_pos
  have hp := B.change_pos
  let t := n/64
  by_cases h : t = 0 ∨ 2*t+2 ≤ i.val
  · have h₁ := pair_decay_le B hm hz 0 i (Fin.zero_le _) (t := t) (by simpa using h)
    have h₂ := pair_decay_le B hm hz 0 i.castSucc (Fin.zero_le _) (t := t) (by simpa using h)
    refine (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg B.qpos.le _)).trans ?_
    rw [add_mul]
    refine (add_le_add h₁ h₂).trans ?_
    rw [Buffer.pairConstant]
    linarith [show 0 ≤ B.change * ‖q‖^2 by positivity]
  have hh : 0 + (n+1) ≤ (n+1)+1 := by omega
  have hi : Before (i.val+1) (edgePair q i.castSucc) :=
    ((loc_before 0 q).weaken (by simp)).mul (loc_before i.castSucc q)
  have hg : i.val+1 + 3*t+1 ≤ 0+(n+1) := by unfold t at *; omega
  rw [← pad_gibbs hh (η.HZ_conjTranspose _ _) _ β, pad_energy _ hh,
    edgePair, padL_mul hh, padL_loc hh 0 0 0 (by simp),
    padL_loc hh 0 i i.castSucc (by simp), HZ_all]
  have hr := restriction_right η univ B hm hi (by omega : 0 < 0+(n+1)) hh hg
  rw [fromSite_zero] at hr
  refine hr.trans ?_
  unfold Buffer.pairConstant
  exact mul_le_mul (by linarith) (edgePair_norm q i.castSucc) (norm_nonneg _) (by positivity)

def edgeMatrix (q : One d) (n : ℕ) := ∑ i : Fin (n+1), edgePair q i

omit [NeZero d] in
theorem edgeMatrix_value (q : One d) (n : ℕ) :
    edgeMatrix q n = loc (0 : Fin (n+1)) q * ∑ i : Fin (n+1), loc i q := by
  rw [edgeMatrix, Finset.mul_sum]
  rfl

theorem edgeMatrix_norm (q : One d) (n : ℕ) :
    ‖edgeMatrix q n‖ ≤ ‖q‖^2 * (n+1:ℝ)^1 := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => edgePair_norm q i)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one, pow_one, mul_comm]

omit [NeZero d] in
theorem edgeMatrix_herm (hq : qᴴ = q) (n : ℕ) : (edgeMatrix q n)ᴴ = edgeMatrix q n := by
  simp only [edgeMatrix,conjTranspose_sum,edgePair_herm hq]

def edgeProbe (η : Bond d) (β : ℝ) (q : One d) (n : ℕ) :=
  gibbs (η.HZ 0 (n+1)) β (edgeMatrix q n)

theorem edgeProbe_grow (B : Buffer M) (hm : correctionBound η β ≤ M)
    (hz : ZeroSpin η β q) (n : ℕ) :
    ‖edgeProbe η β q (n+1) - edgeProbe η β q n‖ ≤
      B.q * B.pairConstant q * ((n+2:ℝ) * B.rho^n) := by
  have hp : ‖gibbs (η.HZ 0 (n+2)) β (edgePair q (Fin.last (n+1)))‖ ≤
      B.q * B.pairConstant q * B.rho^n := by
    apply B.unweight (B.pairConstant_nonneg q)
    have hc := B.coeff_pos
    have hs := B.change_pos
    refine (pair_decay_le B hm hz 0 (Fin.last (n+1)) (Fin.zero_le _)
      (t := n/64) (by simp only [Fin.val_zero, Fin.val_last]; omega)).trans ?_
    unfold Buffer.pairConstant
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  let K := B.q * B.pairConstant q * B.rho^n
  unfold edgeProbe edgeMatrix
  rw [gibbs_sum, gibbs_sum, Fin.sum_univ_castSucc, add_sub_right_comm, ← sum_sub_distrib]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sum_le _ _).trans (sum_le_sum (fun i _ => show _ ≤ K from ?_))) hp).trans ?_)
  · rw [norm_sub_rev]
    exact edgePair_grow B hm hz i
  · rw [Finset.sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    unfold K
    exact le_of_eq (by ring)


/-- Only zero one-point functions and a common interaction bound are
needed for exponential convergence of the end response. -/
theorem edgeProbe_geometric {ι : Type*} {S : Set ι} {V : ι → Bond d} {b : ι → ℝ}
    (B : Buffer M) (hm : ∀ x ∈ S, correctionBound (V x) (b x) ≤ M)
    (hz : ∀ x ∈ S, ZeroSpin (V x) (b x) q) :
    Geometric S (fun n x => (edgeProbe (V x) (b x) q n).re) := by
  obtain ⟨r,hr,hr'⟩ := exists_between B.rho_lt
  have hp := B.rho_pos.trans hr
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 1
    (div_nonneg B.rho_pos.le hp.le) ((div_lt_one hp).mpr hr)
  have hc := B.pairConstant_nonneg q
  have hb := B.qpos
  refine ⟨B.q * B.pairConstant q * 3,r,by positivity,hp,hr',?_⟩
  filter_upwards [h.eventually_le_const one_pos] with n hn x hx
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ((edgeProbe_grow B (hm x hx) (hz x hx) n).trans ?_)
  rw [mul_assoc (B.q * _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [pow_one, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity), one_mul] at hn
  linarith only [hn, pow_le_pow_left₀ B.rho_pos.le hr.le n]


end Kpz.ThermalState

