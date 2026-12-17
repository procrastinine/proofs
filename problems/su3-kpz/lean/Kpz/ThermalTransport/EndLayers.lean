import Kpz.ThermalTransport.Auxiliary
import Kpz.ThermalState.Amplification
import Kpz.ThermalState.Support

/-!
# Locality of a perturbation on the register and one site

A boundary coupling can involve a register of arbitrary finite
dimension. We realize the ratio of two Gibbs weights as an
off-diagonal block in a doubled space. The increments when adding
outer bonds coincide in both components, so the same layer estimate
as for one physical spin controls the ratio.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.Auxiliary

variable {α : Type} [Fintype α] [DecidableEq α]
variable {d n : ℕ} [NeZero d]

abbrev Joint (α : Type) (d m : ℕ) := Matrix (α × Cfg d m) (α × Cfg d m) ℂ

/-- The perturbation couples the register to site i alone. -/
def OnSite (i : Fin (n+1)) (X : Joint α d (n+1)) : Prop :=
  ∀ A, (siteMU i).Comm A → Commute X (siteHom α (Cfg d (n+1)) A)

variable (η : Bond d) (i : Fin (n+1)) (X Y : Joint α d (n+1)) (t : ℝ)

omit [NeZero d] in
theorem zero_onSite : OnSite i (0 : Joint α d (n+1)) := fun _ _ => Commute.zero_left _

/-- Hamiltonian truncated at distance r, including the register
coupling. -/
def patch (r : ℕ) := siteHom α (Cfg d (n+1)) (nearH η i r) + X

theorem patch_zero : patch η i X 0 = X := by
  rw [patch,nearH_zero,map_zero,zero_add]

theorem patch_full :
    patch η i X n = siteHom α (Cfg d (n+1)) (η.HZ 0 (n+1)) + X := by
  rw [patch,nearH_full]

theorem patch_sub (r : ℕ) :
    patch η i X r - patch η i X (r+1) =
      siteHom α (Cfg d (n+1)) (nearH η i r - nearH η i (r+1)) := by
  rw [patch,patch,add_sub_add_right_eq_sub,map_sub]

theorem patch_step (r : ℕ) :
    ‖patch η i X r - patch η i X (r+1)‖ ≤ 2 * ‖η.h‖ := by
  rw [patch_sub]
  exact (norm_siteHom _ _).trans (by rw [norm_sub_rev]; exact norm_nearH_step _ _ _)

theorem patch_commute (hX : OnSite i X) (r : ℕ) :
    Commute (patch η i X r) (patch η i X (r+1) - patch η i X (r+2)) := by
  rw [patch_sub,patch]
  refine Commute.add_left ((shell_commutes η i r fun _ hj => nearH_away η i hj).symm.map _) ?_
  apply hX
  intro a b
  rw [siteMU_E]
  refine (shell_commutes η i r fun j hj => comm_loc_of_ne ?_ (eu a b)).eq
  intro he
  subst j
  simp [offset] at hj

open Kpz.ThermalState.Amplification

def pair (r : ℕ) (b : Bool) := (-t) • patch η i (if b then Y else X) r

theorem pair_layers (hX : OnSite i X) (hY : OnSite i Y) :
    Layers (fun r => direct (pair η i X Y t r)) (corner (1 : Joint α d (n+1)))
      (4 * |t| * ‖η.h‖) where
  step r := by
    rw [← map_sub]
    have hs (b : Bool) : ‖(pair η i X Y t r - pair η i X Y t (r+1)) b‖ ≤
        |t| * (2 * ‖η.h‖) := by
      rw [Pi.sub_apply,pair,pair,← smul_sub,norm_smul,Real.norm_eq_abs,abs_neg]
      exact mul_le_mul_of_nonneg_left (patch_step _ _ _ _) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left (direct_norm _ (by positivity) hs)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  outer r := by
    rw [← map_sub]
    unfold Commute SemiconjBy
    rw [direct_corner,corner_direct,Matrix.mul_one,Matrix.one_mul]
    simp only [Pi.sub_apply,pair,← smul_sub,patch_sub]
  inner r := by
    rw [← map_sub]
    apply Commute.map
    unfold Commute SemiconjBy
    funext b
    simp only [Pi.mul_apply,Pi.sub_apply,pair,← smul_sub]
    have h : OnSite i (if b then Y else X) := by split <;> assumption
    exact (((patch_commute η i _ h r).smul_left (-t)).smul_right (-t)).eq

/-- Weight ratio on a truncated interval. -/
def ratio (r : ℕ) := weight (patch η i X r) t * weight (patch η i Y r) (-t)

theorem pair_corner (r : ℕ) :
    imaginary (direct (pair η i X Y t r)) 1 (corner (1 : Joint α d (n+1))) =
      corner (ratio η i X Y t r) := by
  rw [imaginary_corner,Matrix.mul_one]
  simp only [pair,Bool.false_eq_true,ite_false,ite_true,ratio,weight,← smul_neg,
    neg_smul,one_smul,neg_neg]

variable {B : ℝ}

theorem pair_zero (hB : 0 ≤ B) (hx : ‖X‖ ≤ B) (hy : ‖Y‖ ≤ B) :
    ‖direct (pair η i X Y t 0)‖ ≤ |t| * B := by
  refine direct_norm _ (by positivity) fun b => ?_
  rw [pair,patch_zero,norm_smul,Real.norm_eq_abs,abs_neg]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  split <;> assumption

def price (η : Bond d) (t B : ℝ) := Real.exp (2*(|t| * B) +
    2*(4*|t| * ‖η.h‖)*Real.exp (4*|t| * ‖η.h‖))

theorem price_pos (B : ℝ) : 0 < price η t B := Real.exp_pos _

variable [Nonempty α]

theorem ratio_norm (hX : OnSite i X) (hY : OnSite i Y)
    (hB : 0 ≤ B) (hx : ‖X‖ ≤ B) (hy : ‖Y‖ ≤ B) (r : ℕ) :
    ‖ratio η i X Y t r‖ ≤ 2 * price η t B := by
  have h := (pair_layers η i X Y t hX hY).bounded r
  rw [pair_corner,corner_norm,corner_norm,norm_one,one_mul] at h
  exact h.trans (by unfold price; gcongr; exact pair_zero η i X Y t hB hx hy)

theorem ratio_tail (hX : OnSite i X) (hY : OnSite i Y)
    (hB : 0 ≤ B) (hx : ‖X‖ ≤ B) (hy : ‖Y‖ ≤ B) {r : ℕ} (hr : r ≤ n) :
    ‖ratio η i X Y t n - ratio η i X Y t r‖ ≤ price η t B * (1/2)^r := by
  have h := (pair_layers η i X Y t hX hY).truncation hr
  rw [pair_corner,pair_corner,corner_sub,corner_norm,corner_norm,norm_one,one_mul] at h
  exact h.trans (by unfold price; gcongr; exact pair_zero η i X Y t hB hx hy)

end Kpz.ThermalTransport.Auxiliary
