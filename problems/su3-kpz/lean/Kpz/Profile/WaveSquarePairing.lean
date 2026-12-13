module

public import Kpz.Profile.WaveSquareEntries

/-!
# Rotating one of two planes inside their common ambient subspace

The two planes can depend on a random configuration. To recover the
distribution of an overlap norm, it is enough to find an action that
fixes the first plane and rotates the second. The ambient frame and
the coordinates of the planes may be chosen separately at each point.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {d n p r m : ℕ}
  {T : Matrix (Fin m) (Fin d) ℂ} {X : Matrix (Fin m) (Fin n) ℂ}
  {Y : Matrix (Fin m) (Fin p) ℂ}

lemma coordinates (ht : Tᴴ * T = 1) (hy : plane T * Y = Y) (L : Group d) :
    Xᴴ * ((rotateIn ht L).val * Y) = overlap (Tᴴ * X) (Tᴴ * Y) L := by
  have he : (rotateIn ht L).val * Y = T * (L.val * (Tᴴ * Y)) := by
    rw [← Matrix.mul_assoc T L.val,← rotateIn_on ht L,
      Matrix.mul_assoc,← Matrix.mul_assoc T Tᴴ Y,show T*Tᴴ*Y=Y from hy]
  rw [he,overlap,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma plane_rotate (U : Group m) (Y : Matrix (Fin m) (Fin p) ℂ) :
    plane (U.val * Y) = U.val * plane Y * U.valᴴ := by
  rw [plane,plane,conjTranspose_mul]
  simp only [Matrix.mul_assoc]

variable {P Q : Group r → Angular.SquareMatrix m}

def Rotates (P Q : Group r → Angular.SquareMatrix m) (n p d : ℕ) : Prop :=
  ∃ J : Group d → Group r, Continuous J ∧
    ∀ᵐ K ∂haar r, ∃ (T : Matrix (Fin m) (Fin d) ℂ)
      (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin m) (Fin p) ℂ)
      (ht : Tᴴ * T = 1),
      Xᴴ*X = 1 ∧ Yᴴ*Y = 1 ∧ plane T * X = X ∧ plane T * Y = Y ∧
      ∀ L, P (J L * K) = plane X ∧ Q (J L * K) = plane ((rotateIn ht L).val * Y)

theorem Rotates.read (h : Rotates P Q n p d) (hn : n ≤ d) (hp : p ≤ d)
    (φ : Angular.SquareMatrix m → Angular.SquareMatrix m → ℝ)
    (f : Matrix (Fin n) (Fin p) ℂ → ℝ)
    (hm : Measurable (fun K => φ (P K) (Q K)))
    (hf : Measurable (fun t : Fin n → Fin p → ℂ => f (Matrix.of t)))
    (he : ∀ (X : Matrix (Fin m) (Fin n) ℂ) (Y : Matrix (Fin m) (Fin p) ℂ),
      Xᴴ * X = 1 → Yᴴ * Y = 1 → φ (plane X) (plane Y) = f (Xᴴ * Y)) :
    IdentDistrib (fun K => φ (P K) (Q K)) (angle hn hp f) (haar r) (haar d) := by
  obtain ⟨J,hj,hr⟩ := h
  apply random_on hn hp hf hm J hj
  filter_upwards [hr] with K hK
  obtain ⟨T,X,Y,ht,hx,hy,hs,hs',heq⟩ := hK
  refine ⟨Tᴴ*X,Tᴴ*Y,subframe hx hs,subframe hy hs',fun L => ?_⟩
  obtain ⟨h₁,h₂⟩ := heq L
  rw [h₁,h₂,he _ _ hx (product (unit _) hy),coordinates ht hs']

theorem Rotates.forward (h : Rotates P Q n p d) (hn : n ≤ d) (hp : p ≤ d)
    (hm : Measurable (fun K => ‖P K * Q K‖)) :
    IdentDistrib (fun K => ‖P K * Q K‖) (angle hn hp (fun A => ‖A‖))
      (haar r) (haar d) :=
  h.read hn hp (fun B C => ‖B*C‖) _ hm measurable_norm_entry
    (fun _ _ => overlap_norm)

theorem Rotates.inverse (h : Rotates P Q n p d) (hn : n ≤ d) (hp : p ≤ d)
    (hm : Measurable (fun K => ‖inverseOn (P K) (Q K)‖)) :
    IdentDistrib (fun K => ‖inverseOn (P K) (Q K)‖)
      (angle hn hp (fun A => ‖dual A‖)) (haar r) (haar d) :=
  h.read hn hp (fun B C => ‖inverseOn B C‖) _ hm measurable_dual_entry
    (fun _ _ => inverse_norm)

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
