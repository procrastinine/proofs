import Kpz.Profile.ScatterPartialCharge

/-!
# Cancellation of the unmoved charge

After conjugation by the middle exchange, the remaining two moves
commute with the original charge. Cyclicity removes that part from
the quadratic trace. The remaining expression is a product of
commutators, without taking an adjoint of the transported charge.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Rows.Gate

namespace Kpz.Profile.Scatter

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {P S G F H J B D : Mat ι}

lemma tau_conjugate_square (h : F*G = 1) (B : Mat ι) :
    tauA (F * B * G * (F * B * G)) = tauA (B*B) := by
  rw [Matrix.mul_assoc (F*B),← Matrix.mul_assoc G,← Matrix.mul_assoc G,
    mul_eq_one_comm.mp h,Matrix.one_mul,← Matrix.mul_assoc,tau_cyclic,
    ← Matrix.mul_assoc,← Matrix.mul_assoc G,mul_eq_one_comm.mp h,Matrix.one_mul]

lemma tau_conjugate_mixed (G H J F B : Mat ι) :
    tauA (G*J*F*B*(G*H*F)*B) = tauA (J*(F*B*G)*H*(F*B*G)) := by
  simp only [Matrix.mul_assoc]
  rw [tau_cyclic G]
  simp only [Matrix.mul_assoc]

lemma tau_commuting_cancel (h : J*H = 1) (hc : Commute H B) (D : Mat ι) :
    tauA ((B+D)*(B+D)) - tauA (J*(B+D)*H*(B+D)) =
      tauA (D*D) - tauA (J*D*H*D) := by
  have h₀ : J*B*H = B := by
    rw [Matrix.mul_assoc,← hc.eq,← Matrix.mul_assoc,h,Matrix.one_mul]
  have h₁ : tauA (J*D*H*B) = tauA (D*B) := by
    rw [Matrix.mul_assoc _ H,hc.eq,Matrix.mul_assoc J,tau_cyclic J]
    simp only [Matrix.mul_assoc,mul_eq_one_comm.mp h,Matrix.mul_one]
  simp only [Matrix.add_mul,Matrix.mul_add,h₀,tauA_add,h₁]
  ring

lemma tau_commutators (h : J*H = 1) (D : Mat ι) :
    tauA ((J*D-D*J)*(D*H-H*D)) = 2 * (tauA (D*D) - tauA (J*D*H*D)) := by
  have h₁ : tauA (J*D*(D*H)) = tauA (D*D) := by
    rw [Matrix.mul_assoc J,tau_cyclic J]
    simp only [Matrix.mul_assoc,mul_eq_one_comm.mp h,Matrix.mul_one]
  have h₂ : D*J*(H*D) = D*D := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc J,h,Matrix.one_mul]
  have h₃ : tauA (D*J*(D*H)) = tauA (J*D*H*D) := by
    rw [Matrix.mul_assoc D,tau_cyclic D,← Matrix.mul_assoc]
  rw [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,tauA_sub,tauA_sub,tauA_sub,h₁,h₂,h₃,
    ← Matrix.mul_assoc (J*D) H D]
  ring

theorem crossing_cancellation (hp : P = G*H*F) (hs : S*P = 1)
    (hg : F*G = 1) (hh : J*H = 1) (hc : Commute H B) (hd : F*B*G = B+D) :
    2 * (tauA (B*B)-tauA (S*B*P*B)) = tauA ((J*D-D*J)*(D*H-H*D)) := by
  have he : S = G*J*F := by
    apply (IsUnit.of_mul_eq_one S (mul_eq_one_comm.mp hs)).mul_right_cancel
    rw [hs,hp,Matrix.mul_assoc (G*J),← Matrix.mul_assoc F,← Matrix.mul_assoc F,hg,
      Matrix.one_mul,Matrix.mul_assoc G J,← Matrix.mul_assoc J,hh,Matrix.one_mul,
      mul_eq_one_comm.mp hg]
  rw [he,hp,tau_conjugate_mixed,← tau_conjugate_square hg B,hd,tau_commuting_cancel hh hc,
    tau_commutators hh]

end Kpz.Profile.Scatter
