module

public import Kpz.Profile.WaveSquarePairing

/-!
# Uniform directions in a flag interval

Fix a past frame and exclude an initial piece of a randomly rotated flag.
The intersection rotates within the past frame, giving both projection
laws against any fixed subspace of that frame.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {d n k p : ℕ}
  {P : Matrix (Fin d) (Fin n) ℂ} {V : Matrix (Fin d) (Fin k) ℂ}
  {X : Matrix (Fin d) (Fin p) ℂ}

def interval (P : Matrix (Fin d) (Fin n) ℂ) (V : Matrix (Fin d) (Fin k) ℂ)
    (G : Group d) := window P (G.val * V)

lemma interval_measurable (P : Matrix (Fin d) (Fin n) ℂ) (V : Matrix (Fin d) (Fin k) ℂ) :
    Coefficients (interval P V) :=
  (Coefficients.const P).window ((Coefficients.continuous continuous_subtype_val).mul
    (Coefficients.const V))

lemma interval_inside (hp : Pᴴ * P = 1) (hv : Vᴴ * V = 1) (hk : k ≤ n) :
    ∀ᵐ G ∂haar d, ∃ Y : Matrix (Fin d) (Fin (n-k)) ℂ, Inside P (G.val * V) Y := by
  filter_upwards [positive_overlap P V hp hv hk (width hp)] with G hg
  exact inside hp hg hk

lemma interval_turn {U : Group d} (h : U.val * plane P = plane P * U.val)
    (V : Matrix (Fin d) (Fin k) ℂ) (G : Group d) :
    interval P V (U * G) = U.val * interval P V G * U.valᴴ := by
  unfold interval
  rw [Submonoid.coe_mul,Matrix.mul_assoc,window_turn h]

lemma quotient_rotation (hp : Pᴴ * P = 1) (hv : Vᴴ * V = 1) (hk : k ≤ n)
    (hx : Xᴴ * X = 1) (hs : plane P * X = X) :
    Rotates (fun _ => plane X) (interval P V) p (n-k) n := by
  refine ⟨rotateIn hp,rotateIn_continuous hp,?_⟩
  filter_upwards [interval_inside hp hv hk] with G hG
  obtain ⟨Y,hY⟩ := hG
  refine ⟨P,X,Y,hp,hx,hY.unit,hs,hY.past,fun L => ⟨rfl,?_⟩⟩
  rw [interval_turn (rotateIn_preserves (plane_self hp) hp L),plane_rotate]
  exact congrArg (fun A => (rotateIn hp L).val * A * (rotateIn hp L).valᴴ) hY.image

theorem quotient_direct (hp : Pᴴ * P = 1) (hv : Vᴴ * V = 1) (hk : k ≤ n)
    (hx : Xᴴ * X = 1) (hs : plane P * X = X) (hn : p ≤ n) :
    IdentDistrib (fun G => ‖plane X * interval P V G‖)
      (angle hn (Nat.sub_le n k) (fun A => ‖A‖)) (haar d) (haar n) :=
  (quotient_rotation hp hv hk hx hs).forward hn _
    (((Coefficients.const (plane X)).mul (interval_measurable P V)).norm)

theorem quotient_inverse (hp : Pᴴ * P = 1) (hv : Vᴴ * V = 1) (hk : k ≤ n)
    (hx : Xᴴ * X = 1) (hs : plane P * X = X) (hn : p ≤ n) :
    IdentDistrib (fun G => ‖inverseOn (plane X) (interval P V G)‖)
      (angle hn (Nat.sub_le n k) (fun A => ‖dual A‖)) (haar d) (haar n) :=
  (quotient_rotation hp hv hk hx hs).inverse hn _
    (((Coefficients.const (plane X)).inverseOn (interval_measurable P V)).norm)

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
