import Kpz.ThermalRegister.RelativeBias

/-!
# Changing one end of an open chain in a Gibbs pairing

A perturbation of norm b at either end changes the pairing by at most
a constant times b times the two unperturbed Gibbs norms. The
constant is uniform in the volume and both register dimensions.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} {ε β : ℝ}

lemma exp_loss {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    Real.exp x - 1 ≤ Real.exp y * x := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h
  exact le_trans (show Real.exp x - 1 ≤ Real.exp x * x by linarith)
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hy) hx)

lemma imaginary_transfer {ι : Type} [Fintype ι] [DecidableEq ι]
    (F H X : Matrix ι ι ℂ) (t : ℝ) :
    imaginary H t X = relative H F t * imaginary F t X * relative F H t := by
  unfold relative imaginary
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (weight F t),weight_mul_neg,Matrix.one_mul,
    ← Matrix.mul_assoc (weight F t),weight_mul_neg,Matrix.one_mul]

variable [NeZero d] {B D : ℝ} (η : Bond d) (θ : ℝ)

/-- Cost per unit norm of the added endpoint under imaginary time. -/
def edgeRate (B : ℝ) :=
  (2 * price η θ B)^2 * (2 * localityFactor η θ)

lemma edgeRate_nonneg (B : ℝ) : 0 ≤ edgeRate η θ B :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (localityFactor_pos _ _).le)

lemma price_time {t : ℝ} (hb : 0 ≤ B) (ht : |t| ≤ |θ|) :
    price η (-t) B ≤ price η θ B := by
  unfold price
  rw [abs_neg]
  gcongr

variable [Nonempty α]

theorem Perturbation.shift_bound {i j : Fin (n+1)} {X Z : Joint α d (n+1)}
    (hx : Perturbation i X D) (hz : Perturbation j Z B) {t : ℝ} (ht : |t| ≤ |θ|) :
    let H := free η α n + Z
    let K := free η α n + X + Z
    ‖imaginary H t (H-K)‖ ≤ edgeRate η θ B * D := by
  dsimp only
  rw [show free η α n + Z - (free η α n + X + Z) = -X by abel,
    imaginary_transfer (free η α n)]
  have he : ‖imaginary (free η α n) t (-X)‖ ≤ 2 * (D * localityFactor η θ) := by
    rw [imaginary,Matrix.mul_neg,Matrix.neg_mul,norm_neg]
    exact hx.imaginary_bound η θ t ht
  have hp := mul_le_mul_of_nonneg_left (price_time η θ hz.nonneg ht)
    (show (0:ℝ) ≤ 2 by norm_num)
  have hb := price_pos η θ B
  have hl := localityFactor_pos η θ
  have hd := hx.nonneg
  refine (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul ((hz.relative_inv η t).trans hp) he
      (norm_nonneg _) (by positivity))) ((hz.relative_norm η t).trans hp) (norm_nonneg _)
    (by positivity)).trans_eq ?_)
  unfold edgeRate
  ring

def biasCost (β B : ℝ) :=
  2 * (2 * remoteCost η (-β) B B) *
    (Real.exp (|β| * edgeRate η (β/2) B * B) * (|β| * edgeRate η (β/2) B))

lemma biasCost_nonneg (β B : ℝ) : 0 ≤ biasCost η β B := by
  have hu := edgeRate_nonneg η (β/2) B
  have hr := remoteCost_pos η (-β) B B
  unfold biasCost
  positivity

end Kpz.ThermalTransport.Auxiliary

namespace Kpz.ThermalTransport.Train

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} {ε β : ℝ}

variable [NeZero d] [Nonempty α] [Nonempty γ] {η : Bond d} (T : Train η R) (W : Train η S)
    (β : ℝ) {B : ℝ}

theorem boundary_bias (hT : T.B ≤ B) (hW : W.B ≤ B) (b : Bool)
    (X Y : Joint (α × γ) d (edges n+1)) :
    let H := sideState α W b (edges n)
    ‖gibbs (T.ends W b (edges n)) β (Yᴴ * X) - gibbs H β (Yᴴ * X)‖ ≤
      biasCost η β B * T.B * (thermalNorm H β Y * thermalNorm H β X) := by
  dsimp only
  have ht := T.local_term (edges n) b
  have hw := W.local_term (edges n) (!b)
  have hx : Perturbation _ _ B := ⟨ht.site,ht.herm,ht.bound.trans hT⟩
  have hy : Perturbation _ _ B := ⟨hw.site,hw.herm,hw.bound.trans hW⟩
  have hn : ‖T.normal W β b (edges n)‖ ≤ 2 * remoteCost η (-β) B B :=
    (norm_gibbs_le _ _ _ (T.ends_herm W b _)).trans
      (remote_ratio η β (hx.left γ) (hy.right α) (endpoint_distance b _)
        (endpoint_comm ht.site hw.site) (Nat.zero_le _)).1
  have he := edgeRate_nonneg η (β/2) B
  have hd := ht.nonneg
  have hb := remoteCost_pos η (-β) B B
  have h := gibbs_pair_change _ _ X Y β (W.sideState_herm b _) (T.ends_herm W b _)
    (mul_nonneg he hd) (fun _ h => (ht.left γ).shift_bound η _ (hy.right α) h)
  refine h.trans (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (thermalNorm_nonneg _ _ _) (thermalNorm_nonneg _ _ _)))
  rw [← mul_assoc |β|]
  have hr := exp_loss (mul_nonneg (mul_nonneg (abs_nonneg β) he) hd)
    (mul_le_mul_of_nonneg_left hT (mul_nonneg (abs_nonneg β) he))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num)) hr
    (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)).trans_eq ?_
  unfold biasCost
  ring

end Kpz.ThermalTransport.Train
