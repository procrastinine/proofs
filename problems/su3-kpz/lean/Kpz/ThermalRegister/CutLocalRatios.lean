import Kpz.ThermalRegister.CutCentre

/-!
# Ratios for two defects at the central bond

Starting with radius one permits a general two-site interaction. All
new layers outside that interval agree in the two Hamiltonians.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d}

namespace Auxiliary

open Kpz.ThermalState.Amplification

variable [NeZero d] (η : Bond d) (t : ℝ) {r : ℕ}
  {X Y : Joint α d (edges n+1)}

lemma Middle.patch (hx : Middle n r X) :
    Middle n r (Auxiliary.patch η (centreSite n) X r) := by
  refine Middle.add ?_ hx
  apply Middle.of_offset
  intro j hj u v
  rw [SU_E,← map_mul,← map_mul]
  exact congrArg (siteHom α _) (nearH_away η (centreSite n) hj u v)

omit [NeZero d] in
lemma Middle.boltzmann (hx : Middle n r X) : Middle n r (weight X t) := by
  intro b j hj a c
  exact (commute_weight _ _ (hx b j hj a c)).eq

lemma Middle.ratio (hx : Middle n r X) (hy : Middle n r Y) :
    Middle n r (Auxiliary.ratio η (centreSite n) X Y t r) :=
  ((hx.patch η).boltzmann t).mul ((hy.patch η).boltzmann (-t))

lemma Middle.patch_commute (hx : Middle n r X) (k : ℕ) :
    Commute (Auxiliary.patch η (centreSite n) X (r+k))
      (Auxiliary.patch η (centreSite n) X (r+k+1) -
        Auxiliary.patch η (centreSite n) X (r+k+2)) := by
  rw [patch_sub,Auxiliary.patch]
  refine Commute.add_left
    ((shell_commutes η (centreSite n) _ fun _ hj => nearH_away η _ hj).symm.map _) ?_
  rw [commutes_site_blocks]
  exact fun i j => (shell_commutes η _ (r+k) (fun _ hj =>
    site_block (hx.offset_comm (lt_of_le_of_lt (Nat.le_add_right _ _) hj)) i j)).symm

lemma Middle.pair_layers (hx : Middle n r X) (hy : Middle n r Y) :
    Layers (fun k => direct (pair η (centreSite n) X Y t (r+k)))
      (corner (1 : Joint α d (edges n+1))) (4 * |t| * ‖η.h‖) where
  step k := by
    rw [← map_sub,← add_assoc]
    have hs (b : Bool) : ‖(pair η (centreSite n) X Y t (r+k) -
        pair η (centreSite n) X Y t (r+k+1)) b‖ ≤ |t| * (2 * ‖η.h‖) := by
      rw [Pi.sub_apply,pair,pair,← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg]
      exact mul_le_mul_of_nonneg_left (patch_step _ _ _ _) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left (direct_norm _ (by positivity) hs)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  outer k := by
    rw [← map_sub,← add_assoc,← add_assoc]
    unfold Commute SemiconjBy
    rw [direct_corner,corner_direct,Matrix.mul_one,Matrix.one_mul]
    simp only [Pi.sub_apply,pair,← smul_sub,patch_sub]
  inner k := by
    rw [← map_sub,← add_assoc,← add_assoc]
    apply Commute.map
    unfold Commute SemiconjBy
    funext b
    simp only [Pi.mul_apply,Pi.sub_apply,pair,← smul_sub]
    have h : Middle n r (if b then Y else X) := by split <;> assumption
    exact (((h.patch_commute η k).smul_left (-t)).smul_right (-t)).eq

lemma centre_patch_size (X : Joint α d (edges n+1)) {B : ℝ} (hx : ‖X‖ ≤ B) :
    ‖patch η (centreSite n) X 1‖ ≤ 2 * ‖η.h‖ + B := by
  refine (norm_add_le _ _).trans (add_le_add ((norm_siteHom _ _).trans ?_) hx)
  have h := norm_nearH_step η (centreSite n) 0
  rwa [nearH_zero,sub_zero] at h

def centrePrice (B q : ℝ) :=
  let k := 4 * |t| * ‖η.h‖
  Real.exp (2 * (|t| * (2 * ‖η.h‖ + B)) + q * k * Real.exp k)

set_option maxHeartbeats 450000 in
lemma Middle.ratio_step [Nonempty α] {B q : ℝ} (hx : Middle n 1 X) (hy : Middle n 1 Y)
    (hX : ‖X‖ ≤ B) (hY : ‖Y‖ ≤ B) (hq : 0 < q) (k : ℕ) :
    ‖Auxiliary.ratio η (centreSite n) X Y t (1+(k+1)) -
      Auxiliary.ratio η (centreSite n) X Y t (1+k)‖ ≤
      centrePrice η t B q * (1/q)^(k+1) := by
  have hu := (hx.pair_layers η t hy).scaled_layer hq (k+1)
  rw [previous,pair_corner,pair_corner,corner_sub,corner_norm,corner_norm,
    norm_one,one_mul] at hu
  have hb : 0 ≤ B := (norm_nonneg _).trans hX
  have hc : ‖direct (pair η (centreSite n) X Y t (1+0))‖ ≤ |t| * (2 * ‖η.h‖ + B) := by
    refine direct_norm _ (by positivity) (fun b => ?_)
    rw [pair,norm_smul,Real.norm_eq_abs,abs_neg]
    exact mul_le_mul_of_nonneg_left (centre_patch_size η (if b then Y else X)
      (B:=B) (by cases b <;> first | exact hX | exact hY))
      (abs_nonneg _)
  refine hu.trans ?_
  dsimp only [centrePrice]
  gcongr

end Auxiliary
end Kpz.ThermalTransport
