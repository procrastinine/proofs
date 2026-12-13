import Kpz.Profile.LimitProjection

/-!
# Invariance of the crossed trace

The matrices U and V are row products on the same physical interval
and W interchanges the rows. Each auxiliary charge commutes with the
other row. Moving W through the product therefore removes every
physical gate from the crossed pairing.
-/
noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] {d : ℕ} [NeZero d]


lemma trace_conjugate {U : Matrix α α ℂ} (h : Uᴴ * U = 1) (A : Matrix α α ℂ) :
    tauA (Uᴴ * A * U) = tauA A := by
  rw [tauA,tauA,trace_mul_cycle,mul_eq_one_comm.mp h,Matrix.one_mul]

lemma conjugate_pair {U : Matrix α α ℂ} (h : Uᴴ * U = 1) (A B : Matrix α α ℂ) :
    tauA ((Uᴴ * A * U)ᴴ * (Uᴴ * B * U)) = tauA (Aᴴ * B) := by
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    Matrix.mul_assoc,Matrix.mul_assoc Aᴴ,← Matrix.mul_assoc U,← Matrix.mul_assoc U,mul_eq_one_comm.mp h,
    Matrix.one_mul]
  convert trace_conjugate h (Aᴴ * B) using 2
  simp only [Matrix.mul_assoc]

private lemma mixed_swap {U V W : Matrix α α ℂ} (hv : Vᴴ * V = 1)
    (h : W * (U*V) = (V*U) * W) : U * W * Vᴴ = Vᴴ * W * U := by
  calc
    _ = Vᴴ * ((V*U) * W) * Vᴴ := by
      rw [← Matrix.mul_assoc Vᴴ,← Matrix.mul_assoc Vᴴ,hv,Matrix.one_mul]
    _ = Vᴴ * (W * (U*V)) * Vᴴ := by rw [h]
    _ = _ := by
      simp only [Matrix.mul_assoc,mul_eq_one_comm.mp hv,Matrix.mul_one]

theorem crossed_trace {U V W A B : Matrix α α ℂ} (hu : Uᴴ * U = 1)
    (hv : Vᴴ * V = 1) (h : W * (U*V) = (V*U) * W)
    (ha : Aᴴ = A) (hva : Commute V A) (hub : Commute U B) :
    tauA ((Wᴴ * (Uᴴ * A * U) * W)ᴴ * (Vᴴ * B * V)) = tauA (Wᴴ * A * W * B) := by
  have hs := mixed_swap hv h
  have ha' : A * Vᴴ = Vᴴ * A := by
    have e := congrArg Matrix.conjTranspose hva.eq
    simpa only [conjTranspose_mul,ha] using e
  have hx : Wᴴ * (Uᴴ * Vᴴ) = (U*V)ᴴ * Wᴴ := by
    have e := congrArg Matrix.conjTranspose h
    simp only [conjTranspose_mul] at e
    rw [conjTranspose_mul,e]
  have hu' : (U*V)ᴴ * (U*V) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.one_mul,hv]
  have he : (Wᴴ * (Uᴴ * A * U) * W)ᴴ * (Vᴴ * B * V) =
      (U*V)ᴴ * (Wᴴ * A * W * B) * (U*V) := by
    simp only [conjTranspose_mul,conjTranspose_conjTranspose,ha]
    calc
      _ = Wᴴ * Uᴴ * A * (U * W * Vᴴ) * B * V := by simp only [Matrix.mul_assoc]
      _ = Wᴴ * Uᴴ * (A * Vᴴ) * W * (U * B) * V := by
        rw [hs]
        simp only [Matrix.mul_assoc]
      _ = (Wᴴ * (Uᴴ * Vᴴ)) * A * W * B * U * V := by
        rw [ha',hub.eq]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hx,conjTranspose_mul]
        simp only [Matrix.mul_assoc]
  rw [he,trace_conjugate hu']

end Kpz.Profile.Cut
