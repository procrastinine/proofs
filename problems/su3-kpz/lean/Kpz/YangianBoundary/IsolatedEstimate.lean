import Kpz.YangianBoundary.LocalInsertion

/-!
# A uniform estimate for the isolated log partition ratio

Only the radius forced by the chosen Taylor coefficients enters the
remainder. The volume can therefore tend to infinity before the
large-rapidity limit is taken.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.BoundaryRow

open Periodic Kpz.Experiment

variable {N d L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) (μ : ℝ) {x : Flows}

def reference (L : ℕ) [NeZero L] (x : Flows) :=
  field v μ V (L+1) + interaction Q (raised L) x

lemma reference_star (L : ℕ) [NeZero L] (x : Flows) :
    (reference Q v μ L x)ᴴ = reference Q v μ L x := by
  rw [reference,conjTranspose_add,field_herm,interaction_star]

lemma isolated_eq (u : ℝ) (L : ℕ) [NeZero L] (x : Flows) :
    isolated Q v μ u (L-1) x =
      Real.log (partition (reference Q v μ L x + defect Q L x u) 1).re -
        Real.log (partition (reference Q v μ L x) 1).re := by
  let a := added (raised_ne L) u
  have hd : (nodes (a::raised L)).Nodup :=
    List.nodup_cons.mpr ⟨raised_fresh L,raised_sites L⟩
  have he : (a::raised L).map Letter.shift = u::List.replicate (L-1) 0 := by
    rw [List.map_cons,raised_shifts]
    rfl
  rw [isolated,extra,← value Q v μ hd (List.Perm.of_eq he),
    ← value Q v μ (raised_sites L) (List.Perm.of_eq (raised_shifts L)),
    system_value,system_value,sub_sub_sub_cancel_right]
  exact congrArg (fun z : ℂ => Real.log z.re - Real.log (partition (reference Q v μ L x) 1).re)
    (inserted_partition Q (raised_ne L) v μ (raised L) x u)

lemma isolated_error (h : width x < L) (u : ℝ) :
    |u^2 * isolated Q v μ u (L-1) x +
      (gibbs (reference Q v μ L x) 1 (leading Q L x)).re| ≤ localError Q x u := by
  let H := reference Q v μ L x
  let D := defect Q L x u
  let R := leading Q L x
  have hh : Hᴴ = H := reference_star ..
  have hd : Dᴴ = D := perturbation_star Q (raised_ne L) (raised L) x u
  have he : |isolated Q v μ u (L-1) x + (gibbs H 1 D).re| ≤ 2 * ‖D‖^2 := by
    rw [isolated_eq]
    exact pressure_error hh hd
  have h₁ : |u^2*(gibbs H 1 D).re - (gibbs H 1 R).re| ≤ ‖u^2 • D-R‖ := by
    refine le_trans ?_ (norm_gibbs_le _ _ 1 hh)
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [gibbs_sub,← Complex.coe_smul,gibbs_smul,Complex.sub_re,Complex.re_ofReal_mul]
  refine le_trans ?_ (localError_bound Q h u)
  have eq : u^2 * isolated Q v μ u (L-1) x + (gibbs H 1 R).re =
      -(u^2*(gibbs H 1 D).re - (gibbs H 1 R).re) +
      u^2 * (isolated Q v μ u (L-1) x + (gibbs H 1 D).re) := by ring
  rw [eq]
  apply le_trans (abs_add_le ..)
  rw [abs_neg,abs_mul,abs_of_nonneg (sq_nonneg u)]
  exact add_le_add h₁ ((mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by ring))

end Kpz.Yangian.BoundaryRow
