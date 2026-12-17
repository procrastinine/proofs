import Kpz.ThermalRegister.PhysicalDelta

/-!
# Remainders at one and two sites

At a single site, traciality is used only for the averaged
remainder. The mixed remainder is estimated in operator norm
on the joint space, before the thermal expectation.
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


lemma left_error (U X Y : Joint α d n) (hu : ‖U‖ = 1) (hd : ‖U-1‖ ≤ a) :
    ‖U*X-Y‖ ≤ ‖X-Y‖ + a * ‖Y‖ := by
  rw [show U*X-Y = U*(X-Y)+(U-1)*Y by
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.one_mul]; abel]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_mul_le ..).trans_eq (by rw [hu,one_mul]))
    ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))))

lemma pair_remainder (U V X Y Z D : Joint α d n) {e f : ℝ}
    (hu : ‖U‖ = 1) (hv : ‖V‖ = 1) (ha : ‖U-1‖ ≤ a) (ha' : ‖V-1‖ ≤ a)
    (hb : ‖X-Y‖ ≤ b) (hc : ‖Y‖ ≤ c) (he : ‖Z‖ ≤ e) (hf : ‖D‖ ≤ f) :
    ‖V*(U*X+Z*D)-Y‖ ≤ b + 2*a*c + e*f := by
  refine (left_error _ _ _ hv ha').trans ?_
  rw [add_sub_right_comm]
  have hl := left_error U X Y hu ha
  have h₀ := (norm_nonneg (U-1)).trans ha
  have hd := mul_le_mul_of_nonneg_left hc h₀
  refine (add_le_add ((norm_add_le ..).trans
    (add_le_add (hl.trans (add_le_add hb hd)) ((norm_mul_le ..).trans
      (mul_le_mul he hf (norm_nonneg _) ((norm_nonneg _).trans he))))) hd).trans_eq ?_
  ring

lemma shifted_ad (X Y : Joint α d n) : adM X Y = adM (X-1) Y := by
  rw [ad_apply,ad_apply,Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
  abel

variable [NeZero d] [Nonempty α]

lemma gate_norm (R : Gate α d) (i : Fin n) : ‖(R.Rg i)ᴴ‖ = 1 := by
  rw [l2_opNorm_conjTranspose,norm_unitary (R.Rg_unitary i).1]

end ResponsePair

open ResponsePair

namespace Expansion

variable [NeZero d] (hex : Expansion L ε t C R A)
include hex

lemma charge_norm (i : Fin n) (q : One d) :
    ‖adM (R.Rg i) (siteHom α _ (loc i q))‖ ≤ 2 * (speed d C * t) * ‖q‖ := by
  have := speed_nonneg d hex.nonneg
  have := hex.small
  rw [shifted_ad]
  exact (Turn.ad_bound ..).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hex.gate_size i) (by norm_num))
    ((norm_siteHom _ _).trans (Kpz.Experiment.norm_loc_op_le i q)) (norm_nonneg _) (by positivity))

lemma diagonal_error (hp : 0 ≤ W) (hn : ntr W = 1) (hw : SpinInvariant V W)
    (hr : Commute R.R (auxHom α (Fin d) X + siteHom α (Fin d) q)) (i : Fin n) :
    ‖contract W (vertexDelta R i (auxHom α _ X)) -
       diagonal W q i (entryBracket ((t:ℂ) • A) ((t:ℂ) • A))‖ ≤
      3 * interaction d C * ε * t^3 * ‖q‖ := by
  rw [delta_average hw hr,neg_sub_left,norm_neg,add_comm,diagonal_add]
  exact (diagonal_norm hp hn q i hex.inverse_error).trans_eq (by unfold interaction; ring)

variable [Nonempty α]

lemma delta_norm (i : Fin n) (M : Joint α d n) :
    ‖vertexDelta R i M‖ ≤ 2 * (speed d C * t) * ‖M‖ := by
  rw [delta_ad]
  refine (norm_mul_le ..).trans ?_
  rw [gate_norm,one_mul,ad_skew,norm_neg,shifted_ad]
  exact (Turn.ad_bound ..).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hex.gate_size i) (by norm_num)) (norm_nonneg _))

lemma mixed_error (hr : Commute R.R (auxHom α (Fin d) X + siteHom α (Fin d) q))
    (h : i ≠ j) :
    ‖vertexDelta R j (vertexDelta R i (auxHom α _ X)) -
      commutatorTerm ((t:ℂ) • A) q i j‖ ≤
      (6+12*speed d C) * interaction d C * ε * t^3 * ‖q‖ := by
  rw [delta_pair hr h]
  exact (pair_remainder _ _ _ _ _ _ (gate_norm R i) (gate_norm R j)
    (hex.gate_star_size i) (hex.gate_star_size j) (hex.hit_error h q) (hex.hit_norm h q)
    (hex.pair_star_size h) (hex.charge_norm i q)).trans_eq (by ring)

end Expansion
end Kpz.ThermalRegister.Response

