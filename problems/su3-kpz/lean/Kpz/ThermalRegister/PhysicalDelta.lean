import Kpz.ThermalRegister.PhysicalScale

/-!
# Expansion at a pair of sites

The first site exchanges spin with the register. At a different
site the change is a commutator of two gates, followed by the
commutator with the physical spin. One extra term accounts for
the inverse of the first gate.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}
    {ι : Type} {L : ι → Mat α} {ε a b c : ℝ} {X Y : Mat α}
    {t C K : ℝ} {A : PairM α (Fin d)} {R : Gate α d} {H : Mat α}

open Kpz.Profile (normalizedHS normalizedHS_nonneg)

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable {W : Obs d n} {q : One d} {j : Fin n}

namespace ResponsePair
variable {U D : PairM α (Fin d)}


def speed (d : ℕ) (C : ℝ) := (d:ℝ)^2 * (2*C)

lemma speed_nonneg (d : ℕ) (hc : 0 ≤ C) : 0 ≤ speed d C := by
  unfold speed
  positivity

def commutatorTerm (U : PairM α (Fin d)) (q : One d) (i j : Fin n) :=
  adM (adM (thA i U) (thA j U)) (siteHom α _ (loc i q))

lemma hit_mixed (W : Obs d n) (q : One d) (h : i ≠ j) (U : PairM α (Fin d)) :
    contract W (commutatorTerm U q i j) = mixed W q i j (entryBracket U U) := by
  rw [commutatorTerm,both_eq U U h,mixed_eq W q h]

lemma delta_ad (R : Gate α d) (i : Fin n) (M : Joint α d n) :
    vertexDelta R i M = (R.Rg i)ᴴ * adM M (R.Rg i) := by
  rw [vertexDelta_apply,ad_apply,Matrix.mul_sub,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,(R.Rg_unitary i).1,Matrix.one_mul]

lemma delta_interchange {M D Y : Joint α d n} (hc : Commute D Y) :
    adM (Mᴴ * adM M D) Y =
      Mᴴ * adM (adM M Y) D + adM Mᴴ Y * adM M D := by
  rw [ad_skew,ad_mul,ad_skew M D, map_neg,ad_comm hc.symm.eq M,ad_skew Y M,
    map_neg,neg_neg,ad_skew Y Mᴴ,ad_skew D (adM M Y)]
  simp only [Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  abel

lemma delta_pair (hr : Commute R.R (auxHom α (Fin d) X + siteHom α (Fin d) q))
    (h : i ≠ j) :
    vertexDelta R j (vertexDelta R i (auxHom α _ X)) =
    (R.Rg j)ᴴ * ((R.Rg i)ᴴ * commutatorTerm R.R q i j +
      adM (R.Rg i)ᴴ (R.Rg j) * adM (R.Rg i) (siteHom α _ (loc i q))) := by
  rw [delta_charge hr,delta_ad,delta_ad,ad_skew (siteHom α _ _),Matrix.mul_neg,neg_neg,
    delta_interchange (R.commute_siteHom_Rg (loc_comm_eu h q)).1]
  rfl

lemma ad_shift (X Y : Joint α d n) : adM (X-1) (Y-1) = adM X Y := by
  simp only [ad_apply,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
  abel

end ResponsePair

open ResponsePair

namespace Expansion

variable [NeZero d] (hex : Expansion L ε t C R A)
include hex

omit [NeZero d] in
lemma gate_size (i : Fin n) : ‖R.Rg i - 1‖ ≤ speed d C * t := by
  rw [Gate.Rg,← map_one (thA i),← map_sub]
  exact (norm_vertex ..).trans (hex.op_norm.trans_eq (by unfold speed; ring))

omit [NeZero d] in
lemma gate_star_size (i : Fin n) : ‖(R.Rg i)ᴴ - 1‖ ≤ speed d C * t := by
  simpa only [conjTranspose_sub,conjTranspose_one,l2_opNorm_conjTranspose] using
    (show ‖(R.Rg i-1)ᴴ‖ ≤ speed d C * t by
      rw [l2_opNorm_conjTranspose]
      exact hex.gate_size i)

lemma pair_size (h : i ≠ j) :
    ‖adM (thA i ((t:ℂ) • A)) (thA j ((t:ℂ) • A))‖ ≤ interaction d C * ε * t^2 := by
  rw [both_eq _ _ h]
  exact (both_norm i j hex.main_pair).trans_eq (by unfold interaction; ring)

lemma pair_star_size (h : i ≠ j) :
    ‖adM (R.Rg i)ᴴ (R.Rg j)‖ ≤ 4 * interaction d C * ε * t^2 := by
  rw [← ResponsePair.ad_shift,Gate.Rg,Gate.Rg,← thA_conjTranspose,← map_one (thA i)]
  have hz : thA i (1 : PairM α (Fin d)) = thA j 1 := by rw [map_one,map_one]
  rw [← map_sub,hz,← map_sub,both_eq _ _ h]
  exact (both_norm i j hex.inverse_pair).trans_eq (by unfold interaction; ring)

lemma pair_difference (h : i ≠ j) :
    ‖adM (R.Rg i) (R.Rg j) - adM (thA i ((t:ℂ) • A)) (thA j ((t:ℂ) • A))‖ ≤
      3 * interaction d C * ε * t^3 := by
  rw [Gate.Rg,Gate.Rg,both_eq _ _ h,both_eq _ _ h,← comm_shift R.R R.R,both_sub]
  exact (both_norm i j hex.shift_error).trans_eq (by unfold interaction; ring)

lemma hit_norm (h : i ≠ j) (q : One d) :
    ‖commutatorTerm ((t:ℂ) • A) q i j‖ ≤ 2 * (interaction d C * ε * t^2) * ‖q‖ := by
  have := interaction_nonneg d C
  have := hex.width
  exact (Turn.ad_bound ..).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hex.pair_size h) (by norm_num))
    ((norm_siteHom _ _).trans (Kpz.Experiment.norm_loc_op_le i q)) (norm_nonneg _) (by positivity))

lemma hit_error (h : i ≠ j) (q : One d) :
    ‖commutatorTerm R.R q i j - commutatorTerm ((t:ℂ) • A) q i j‖ ≤
      2 * (3 * interaction d C * ε * t^3) * ‖q‖ := by
  have := interaction_nonneg d C
  have := hex.width
  have := hex.small
  have hs (X Y Z : Joint α d n) :
      adM X Z - adM Y Z = adM (X-Y) Z := by
    rw [ad_apply,ad_apply,ad_apply,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [commutatorTerm,commutatorTerm,hs]
  exact (Turn.ad_bound ..).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hex.pair_difference h) (by norm_num))
    ((norm_siteHom _ _).trans (Kpz.Experiment.norm_loc_op_le i q)) (norm_nonneg _) (by positivity))

end Expansion
end Kpz.ThermalRegister.Response

