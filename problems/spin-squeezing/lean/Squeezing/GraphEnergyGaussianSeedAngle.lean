module

public import Squeezing.GraphEnergyGaussianSeedAlignment

@[expose] public section

/-!
# Finite spin alignment with exact twirl

A bound for both the raising and lowering errors also controls the
imaginary part of the spin and the difference between the oriented spin
and its positive absolute value. The bounds require only positivity of
the density and charge covariance of the spin.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

variable {N : ℕ} {A R Q H X Y S : Op N}


variable {ι : Type*} [Fintype ι] {K : ι → Op N} {z : ι → ℂ} {L : ℝ}

theorem alignment (hq : Q.toLinearMap.IsSymmetric) (ha : Charged Q A 1)
    (hR : star R = R) (hn : hs R = 1) (hk : ∑ i, star (K i)*K i = 1)
    (he : ∀ v : Space N, ∑ i, ‖K i (A v) - z i • K i v‖^2 ≤ L*‖v‖^2)
    (hf : ∀ v : Space N, ∑ i, ‖K i (star A v) - star (z i) • K i v‖^2 ≤ L*‖v‖^2)
    (hw : Absolute A S) :
    Ward.prepared (density R Q K z) (A-star A)^2 ≤ 8*(L + hs (comm A R)^2) ∧
    Ward.prepared (density R Q K z) (A-S)^2 ≤ 12*(L + hs (comm A R)^2) := by
  let b := EuclideanSpace.basisFun (Exchange.Config N) ℂ
  have h₁ := oriented_error hq ha hR hn hk (fun i => gain_pos (z i)) hf b
  have h₂ := oriented_error hq (ha.adjoint hq) hR hn hk (fun i => gain_neg (z i))
    (L:=L) (by simpa only [star_star] using he) b
  rw [hs_flip,comm_star_hs hR] at h₂
  rw [columns _ _ _ _ _ b,columns _ _ _ _ _ b]
  constructor
  · have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 2)
    simp only [←Finset.sum_add_distrib,Finset.mul_sum] at h
    refine le_trans ?_ (h.trans_eq (by ring))
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [sub_apply,←sub_sub_sub_cancel_right _ _ ((‖z i‖:ℂ) • branch R Q K z i (b j))]
    exact norm_diff _ _
  have h := add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 4))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))
  simp only [←Finset.sum_add_distrib,Finset.mul_sum] at h
  refine le_trans ?_ (h.trans_eq (by ring))
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    absolute_error hw (norm_nonneg (z i)) (branch R Q K z i (b j))

def sample (H Q : Op N) (p : Meter X) (s : Meter Y) (w : ℕ) (β : ℝ) :=
  density (gibbsRoot H β) Q (joint (w:=w) p s) (mark p s)

theorem accuracy (h : H.toLinearMap.IsSymmetric) (hq : Q.toLinearMap.IsSymmetric)
    (p : Meter X) (s : Meter Y) (ha : Charged Q (X+Complex.I • Y) 1)
    (hx : star X = X) (hy : star Y = Y) (hw : Absolute (X+Complex.I • Y) S)
    (w : ℕ) [NeZero w] (β : ℝ) :
    let B := X+Complex.I • Y
    let σ := sample H Q p s w β
    let E := loss X Y w + hs (comm B (gibbsRoot H β))^2
    Ward.prepared σ (B-star B)^2 ≤ 8*E ∧ Ward.prepared σ (B-S)^2 ≤ 12*E :=
  alignment hq ha (root_star h) (root_unit h) (complete p s w)
    (before_raising p s w) (before_lowering p s hx hy w) hw


end Squeezing.Velocity.Pointer.Seed
