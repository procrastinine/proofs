import Kpz.YangianEnergy.Contact

/-!
# Differentiating the interchange relation in one cell

The derivative of the auxiliary scattering matrix contributes exactly
one transported term. The argument uses unitarity and the interchange
relation, without a decomposition into irreducible representations.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

namespace Displacement

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S K M X Y : Mat ι}

def Ad (S X : Mat ι) := S * X * Sᴴ

omit [DecidableEq ι] in
lemma Ad_add (S X Y : Mat ι) : Ad S (X+Y) = Ad S X + Ad S Y := by
  rw [Ad,Matrix.mul_add,Matrix.add_mul]; rfl

omit [DecidableEq ι] in
lemma Ad_mul (S M X : Mat ι) : Ad (S*M) X = Ad S (Ad M X) := by
  simp only [Ad,conjTranspose_mul,Matrix.mul_assoc]

omit [DecidableEq ι] in
lemma Ad_comm (h : Commute S M) (X : Mat ι) : Ad S (Ad M X) = Ad M (Ad S X) := by
  rw [← Ad_mul,← Ad_mul,h.eq]

lemma Ad_fixed (h : S*Sᴴ = 1) (hc : Commute S X) : Ad S X = X := by
  rw [Ad,hc.eq,Matrix.mul_assoc,h,Matrix.mul_one]

lemma Ad_cancel (h : Sᴴ*S = 1) (X : Mat ι) : Ad Sᴴ (Ad S X) = X := by
  rw [← Ad_mul,h,Ad,conjTranspose_one,one_mul,mul_one]

lemma pass_right (hk : Kᴴ*K = 1) (e : K*S*M = M*S*K) :
    Kᴴ*M*S = S*M*Kᴴ := by
  have h := congrArg (fun X => Kᴴ * X * Kᴴ) e
  simpa only [← Matrix.mul_assoc,hk,Matrix.one_mul,Matrix.mul_assoc (Kᴴ*M*S),
    mul_eq_one_comm.mp hk, Matrix.mul_one] using h.symm

lemma pass_left (hs : S*Sᴴ = 1) (hm : Mᴴ*M = 1) (e : K*S*M = M*S*K) :
    S*K*Mᴴ*Sᴴ = Mᴴ*K := by
  have h := congrArg (fun X => Mᴴ * X * Mᴴ * Sᴴ) e
  simp only [← Matrix.mul_assoc,hm,Matrix.one_mul] at h
  rw [Matrix.mul_assoc _ M Mᴴ, mul_eq_one_comm.mp hm, Matrix.mul_one,
    Matrix.mul_assoc _ S Sᴴ,hs,Matrix.mul_one] at h
  exact h.symm

theorem tangent (hs : S*Sᴴ = 1) (hk : Kᴴ*K = 1) (hm : Mᴴ*M = 1)
    (e : K*S*M = M*S*K) (he : X*S*M + K*S*Y = Y*S*K + M*S*X) :
    Ad S (Y*Mᴴ + Ad M (-(Kᴴ*X))) = -(Kᴴ*X) + Ad Kᴴ (Y*Mᴴ) := by
  have h := congrArg (fun Z => Kᴴ * Z * Mᴴ * Sᴴ) he
  simp only [Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,hk,Matrix.one_mul] at h
  rw [Matrix.mul_assoc _ M Mᴴ, mul_eq_one_comm.mp hm,Matrix.mul_one,
    Matrix.mul_assoc _ S Sᴴ,hs,Matrix.mul_one,pass_right hk e] at h
  have h' : Kᴴ * Y * S * K * Mᴴ * Sᴴ = Ad Kᴴ (Y*Mᴴ) := by
    calc
      _ = Kᴴ * Y * (S*K*Mᴴ*Sᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [pass_left hs hm e,Ad,conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
  rw [h'] at h
  rw [Ad_add,Ad,Ad,Ad,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_neg,Matrix.neg_mul]
  simp only [← Matrix.mul_assoc]
  rw [← sub_eq_add_neg, add_comm (-(Kᴴ*X)), ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add]
  exact (add_comm ..).trans h

variable {M₁ M₂ S₁ S₂ D T : Mat ι}

/-- Apply the one-cell identity, then move the auxiliary gate across
the second cell. Only the insertion from the first cell is differentiated. -/
lemma two_cells (hk : Kᴴ*K = 1) (hs : S₂*S₂ᴴ = 1)
    (e : K*S₂*M₂ = M₂*S₂*K) (h₁ : Commute S₁ M₂) (h₂ : Commute S₂ D)
    (h : Ad S₁ (D + Ad M₁ T) = T + Ad Kᴴ D) :
    Ad (S₂*S₁) (Ad M₂ D + Ad M₂ (Ad M₁ T)) =
      Ad S₂ (Ad M₂ T) + Ad Kᴴ (Ad M₂ D) := by
  rw [← Ad_add,Ad_mul,Ad_comm h₁,h,Ad_add,Ad_add]
  refine congrArg (Ad S₂ (Ad M₂ T) + ·) ?_
  rw [← Ad_mul,← Ad_mul,← pass_right hk e,
    Ad_mul,Ad_mul,Ad_fixed hs h₂]

/-- Right logarithmic derivative of a unitary family. -/
def velocity (M : ℝ → Mat ι) (z : ℝ) := deriv M z * (M z)ᴴ

/-- Minus the left logarithmic derivative of the auxiliary family. -/
def source (K : ℝ → Mat ι) (z : ℝ) := -((K z)ᴴ * deriv K z)

theorem differentiated {K M : ℝ → Mat ι} (hs : S*Sᴴ = 1)
    (hk : ∀ z, (K z)ᴴ*K z = 1) (hm : ∀ z, (M z)ᴴ*M z = 1)
    (hK : Smooth K) (hM : Smooth M)
    (he : ∀ z, K z*S*M z = M z*S*K z) (z : ℝ) :
    Ad S (velocity M z + Ad (M z) (source K z)) =
      source K z + Ad (K z)ᴴ (velocity M z) := by
  apply tangent hs (hk z) (hm z) (he z)
  have h₁ := smooth_diff hK z
  have h₂ := smooth_diff hM z
  have h' := (h₁.mul_const S).mul h₂
  have h'' := (h₂.mul_const S).mul h₁
  rw [show (fun t => K t * S) * M = (fun t => M t * S) * K from funext he] at h'
  exact h'.unique h''

end Displacement
end Kpz.Yangian.Cells
