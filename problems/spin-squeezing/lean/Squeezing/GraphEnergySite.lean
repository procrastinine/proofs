module

public import Squeezing.GraphEnergy
public import Squeezing.FieldGroundPlanarBonds
public import Squeezing.GibbsSymmetry

@[expose] public section

/-!
# Half-spin algebra for the quadratic form

The off-diagonal part of each row defines a local field which
commutes with any matrix at the omitted site. Different components
of the field need not commute with each other.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

open FieldGround.Layers CollectiveTraces

variable {N : ℕ} {A B : Single}

/-- An axis in the common Pauli frame. -/
def Axis (A : Single) := A = X ∨ A = Y ∨ A = Z

theorem x_axis : Axis X := Or.inl rfl
theorem y_axis : Axis Y := Or.inr (Or.inl rfl)
theorem z_axis : Axis Z := Or.inr (Or.inr rfl)

theorem Axis.pauli (h : Axis A) : Pauli A := by
  rcases h with rfl | rfl | rfl
  · exact x_pauli
  · exact y_pauli
  · exact z_pauli

theorem Axis.pauli_star (h : Axis A) (i : Fin N) : star (localOp A i) = localOp A i :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (h.pauli i).1

theorem Axis.norm (h : Axis A) (i : Fin N) : ‖localOp A i‖ ≤ 1 := (h.pauli i).2

theorem Axis.square (h : Axis A) (i : Fin N) : localOp A i * localOp A i = 1 := by
  have hh : (fun a b => ∑ c : Bool, A a c * A c b) =
      fun a b => if a = b then (1:ℂ) else 0 := by
    funext a b
    rcases h with rfl | rfl | rfl <;> cases a <;> cases b <;>
      norm_num [Fintype.sum_bool,X,Y,Z,sign,Complex.I_mul_I]
  apply ContinuousLinearMap.ext
  intro v
  change localOp A i (localOp A i v) = v
  rw [same_site,hh]
  apply PiLp.ext
  intro x
  simp [localOp_apply]

theorem Axis.site_star (h : Axis A) (i : Fin N) : star (site A i) = site A i := by
  rw [site,star_smul (1/2:ℂ) (localOp A i),h.pauli_star]
  norm_num

theorem Axis.site_norm (h : Axis A) (i : Fin N) : ‖site A i‖ ≤ 1/2 := by
  rw [site,norm_smul]
  norm_num
  linarith only [h.norm i]

theorem Axis.site_square (h : Axis A) (i : Fin N) :
    site A i * site A i = (1/4:ℂ) • (1:Op N) := by
  rw [site,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,h.square,smul_smul]
  norm_num

theorem commute_scale {C D : Op N} (h : Commute C D) (c : ℂ) : Commute C (c • D) := by
  change C * (c • D) = (c • D) * C
  rw [GibbsSymmetry.mul_scalar,GibbsSymmetry.scalar_mul,h.eq]

theorem commute_scales {C D : Op N} (h : Commute C D) (c d : ℂ) : Commute (c • C) (d • D) :=
  (commute_scale (commute_scale h d).symm c).symm

theorem sites_commute {i j : Fin N} (A B : Single) (h : i ≠ j) :
    Commute (site A i) (site B j) :=
  commute_scales (site_commute A B i j h) (1/2:ℂ) (1/2:ℂ)

theorem parallel (A : Single) (i j : Fin N) : Commute (site A i) (site A j) := by
  by_cases he : i = j
  · rw [he]
  exact sites_commute A A he

def Anticommute (A B : Single) :=
  ∀ {n : ℕ} (i : Fin n), localOp B i * localOp A i = -(localOp A i * localOp B i)

theorem anticommute_of_matrix
    (h : ∀ a b, (∑ c : Bool, B a c * A c b) = -(∑ c : Bool, A a c * B c b)) :
    Anticommute A B := by
  intro n i
  apply ContinuousLinearMap.ext
  intro v
  change localOp B i (localOp A i v) = -(localOp A i (localOp B i v))
  rw [same_site,same_site]
  apply PiLp.ext
  intro x
  simp only [PiLp.neg_apply,localOp_apply,h,neg_mul,Finset.sum_neg_distrib]

theorem xy_anti : Anticommute X Y := by
  apply anticommute_of_matrix
  intro a b
  cases a <;> cases b <;> norm_num [Fintype.sum_bool,X,Y,sign]

theorem yz_anti : Anticommute Y Z := by
  apply anticommute_of_matrix
  intro a b
  cases a <;> cases b <;> norm_num [Fintype.sum_bool,Y,Z,sign]

theorem zx_anti : Anticommute Z X := by
  apply anticommute_of_matrix
  intro a b
  cases a <;> cases b <;> norm_num [Fintype.sum_bool,Z,X,sign]

end Squeezing.GraphEnergy
