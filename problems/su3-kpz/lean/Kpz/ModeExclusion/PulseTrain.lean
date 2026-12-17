import Kpz.ModeExclusion.PulseProduct

/-!
# The exact scalar increment at an interchange

Multiply the differential exchange by the two physical gates. Because
the first spectral parameter vanishes, the logarithmic derivative of that
gate is just its interaction divided by the squared radius. Its difference
across the second row is a discrete gradient with the centred mixed
derivative as the spatial cut.
-/
noncomputable section

open Matrix Finset Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Braid
open Kpz.LaxFamily Kpz.Lax Kpz.Profile.Cut.Contact
open scoped Kronecker

namespace Kpz.ModeExclusion.Quantum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a b s t : ℕ} [NeZero d]
  {S : Kpz.LaxFamily.Setting n d} {R : RectangleModule ι d a s}
  {W : RectangleModule κ d b t} {D : Mat (ι × κ)} {v : ℝ}

open RectangleModule Kpz.Setting Kpz.Fibre Kpz.Profile.Cut
open scoped InnerProductSpace

section

variable {X Y U Z H G : Mat ι} {r : ℝ}

omit [Nonempty ι] in
lemma Tangent.spin_change (h : Tangent X Y v U Z) :
    X - Uᴴ*X*U = Uᴴ * phase Y v * U - phase Y v := by
  have he : Uᴴ*(X+Y)*U = X+Y := by
    rw [Matrix.mul_assoc,←h.exchange.total,←Matrix.mul_assoc,h.unit,Matrix.one_mul]
  rw [Matrix.mul_add,Matrix.add_mul] at he
  rw [phase,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,h.unit,
    sub_sub_sub_cancel_right,sub_eq_sub_iff_add_eq_add,add_comm _ (Uᴴ*X*U),he]

omit [Nonempty ι] in
lemma Tangent.one_site (h : Tangent X Y v U Z) (hx : Radius X r)
    {g c : ℂ} (hg : G = g • (X*H)) (hc : H = c • phase Y v)
    (hg' : Gᴴ*G = 1) (hc' : H*Hᴴ = 1) :
    ((r:ℂ)^2) • (Z - Gᴴ*Z*G) = Hᴴ*X*H - Uᴴ*X*U := by
  have he : U * G = (g • (H*X)) * U := by
    rw [hg,hc,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,exchange_zero h.exchange]
  have hu : G * Uᴴ = Uᴴ * (g • (H*X)) := by
    calc
      _ = Uᴴ * (U * G) * Uᴴ := by rw [←Matrix.mul_assoc,h.unit,Matrix.one_mul]
      _ = _ := by rw [he, Matrix.mul_assoc, Matrix.mul_assoc,
        mul_eq_one_comm.mp h.unit, Matrix.mul_one]
  have h1 : G * (Hᴴ * X * H) = ((r:ℂ)^2) • (g • H) := by
    rw [hg,Matrix.smul_mul,Matrix.mul_assoc,← Matrix.mul_assoc H, ← Matrix.mul_assoc H,
      hc',Matrix.one_mul,←Matrix.mul_assoc X X,hx.square,
      Matrix.smul_mul,Matrix.one_mul,smul_comm]
  have h2 : G * (Uᴴ * X * U) = ((r:ℂ)^2) • (g • (Uᴴ*H*U)) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,hu,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_assoc Uᴴ, Matrix.mul_assoc H,hx.square,
      Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,smul_comm]
  have h3 : Z*G-G*Z = g • (Uᴴ*H*U-H) := by
    rw [hg,hc,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.smul_mul, ←smul_sub, ←smul_sub,h.deriv,h.spin_change,
      Matrix.mul_smul,Matrix.smul_mul,←smul_sub]
  apply (IsUnit.of_mul_eq_one Gᴴ (mul_eq_one_comm.mp hg')).mul_left_cancel
  rw [Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    mul_eq_one_comm.mp hg', Matrix.one_mul, ← neg_sub (Z*G) (G*Z), h3,
    Matrix.mul_sub, h1, h2, ← smul_sub, ← smul_sub,← smul_neg,neg_sub]

end

end Kpz.ModeExclusion.Quantum
