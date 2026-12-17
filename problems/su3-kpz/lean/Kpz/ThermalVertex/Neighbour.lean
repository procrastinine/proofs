import Kpz.ThermalVertex.Expansion

/-!
# A commutator at two physical sites

Applying the commutator with a second gate preserves multiplication
on both sides by physical matrices at the first site. This lets the
same reconstruction estimate act on the commutator. Covariance of
the second gate converts a large auxiliary generator into a small
physical commutator.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {A : Rep G α} {V : Rep G (Fin d)} {u t : ℝ}
    {R : Gate α d} {i j : Fin n}

def off (R : Gate α d) (i j : Fin n) : PairM α (Fin d) →ₗ[ℂ] Joint α d n :=
  (adM (R.Rg j)).comp (thA i).toLinearMap

theorem off_apply (R : Gate α d) (i j : Fin n) (X : PairM α (Fin d)) :
    off R i j X = adM (R.Rg j) (thA i X) := rfl

theorem off_one (R : Gate α d) (i j : Fin n) : off R i j 1 = 0 := by
  rw [off_apply,map_one,ad_one]

theorem off_mul (R : Gate α d) (i j : Fin n) (X Y : PairM α (Fin d)) :
    off R i j (X * Y) = off R i j X * thA i Y + thA i X * off R i j Y := by
  rw [off_apply,map_mul,ad_mul,off_apply,off_apply]

theorem off_jordan (R : Gate α d) (i j : Fin n) (X Y : PairM α (Fin d)) :
    off R i j (jordan X Y) =
      jordan (off R i j X) (thA i Y) + jordan (thA i X) (off R i j Y) := by
  simp only [jordan,map_smul,map_add,off_mul]
  module

theorem off_site (R : Gate α d) (hij : i ≠ j) (X : One d) :
    off R i j (siteHom α (Fin d) X) = 0 := by
  rw [off_apply,thA_site]
  exact ad_eq_zero (R.commute_siteHom_Rg (loc_comm_eu hij X)).1.symm.eq

theorem off_sandwich (R : Gate α d) (hij : i ≠ j)
    (X Y : One d) (M : PairM α (Fin d)) :
    ‖off R i j (siteHom α (Fin d) X * M * siteHom α (Fin d) Y)‖ ≤
      ‖X‖ * ‖Y‖ * ‖off R i j M‖ := by
  rw [off_mul,off_mul,off_site R hij,off_site R hij,Matrix.zero_mul,Matrix.mul_zero,
    zero_add,add_zero,mul_right_comm ‖X‖]
  have h (Z : One d) : ‖thA i (siteHom α (Fin d) Z)‖ ≤ ‖Z‖ :=
    (norm_vertex _ _).trans (norm_siteHom _ _)
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (h X) (norm_nonneg _))) (h Y) (norm_nonneg _) (by positivity))

theorem off_generator (h : GateAt A V u R.R) (i j : Fin n) (a : Fin N) :
    off R i j (siteL A a) = thA j (adM (siteR V a) R.R) := by
  have he : adM R.R (siteL A a) = adM (siteR V a) R.R := by
    have hx := (h.total a).eq
    rw [Matrix.mul_add,Matrix.add_mul] at hx
    rw [ad_apply,ad_apply,sub_eq_sub_iff_add_eq_add,add_comm (siteR V a * R.R)]
    exact hx
  rw [← he,off_apply,ad_apply,ad_apply,map_sub,map_mul,map_mul]
  change R.Rg j * thA i (auxHom α _ _) - thA i (auxHom α _ _) * R.Rg j =
    thA j R.R * thA j (auxHom α _ _) - thA j (auxHom α _ _) * thA j R.R
  rw [thA_aux,thA_aux]
  rfl

theorem off_tensor (R : Gate α d) (hij : i ≠ j) (X : Mat α) (Y : One d) :
    ‖off R i j (X ⊗ₖ Y)‖ ≤ ‖off R i j (auxHom α (Fin d) X)‖ * ‖Y‖ := by
  rw [tensor_product,off_mul,off_site R hij,Matrix.mul_zero,add_zero]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
    ((norm_vertex _ _).trans (norm_siteHom _ _)) (norm_nonneg _))

variable [NeZero d] [Nonempty α]

theorem off_derivative (h : GateAt A V u R.R) (hu : u ≠ 0)
    (ht : 0 ≤ t) (hA : ∀ b, ‖A.T b‖ ≤ t) (hij : i ≠ j) (a : Fin N) :
    ‖off R i j (adM (siteR V a) (pairX A V))‖ ≤ scale V * (scale V * t / |u|) := by
  have hV := scale_nonneg V
  refine scale_estimate A V a (off R i j) (by positivity) ?_
  intro b c
  refine (off_tensor R hij _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  change ‖off R i j (siteL A c)‖ ≤ _
  rw [off_generator h]
  exact (norm_vertex _ _).trans (derivative_bound h hu ht hA c)

theorem off_estimate (h : GateAt A V u R.R) (hu : u ≠ 0)
    (ht : 0 ≤ t) (hA : ∀ b, ‖A.T b‖ ≤ t) (hij : i ≠ j) (a : Fin N) :
    ‖off R i j (adM (siteR V a) R.R)‖ ≤
      (scale V * (scale V * t / |u|) + scale V * t * ‖off R i j R.R‖) / |u| := by
  have he := congrArg (off R i j) (equation h a)
  rw [map_smul,off_jordan] at he
  rw [le_div_iff₀ (abs_pos.mpr hu),mul_comm]
  have hx : |u| = ‖(u:ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]
  conv_lhs => rw [hx,← norm_smul,he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_jordan _ _).trans ?_)
    ((norm_jordan _ _).trans ?_))
  · change _ * ‖R.Rg i‖ ≤ _
    rw [norm_unitary (R.Rg_unitary i).1,mul_one]
    exact off_derivative h hu ht hA hij a
  exact mul_le_mul_of_nonneg_right ((norm_vertex _ _).trans (scale_bound _ _ _ ht hA))
    (norm_nonneg _)

end Kpz.ThermalVertex
