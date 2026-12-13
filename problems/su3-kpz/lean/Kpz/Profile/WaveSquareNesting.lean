module

public import Kpz.Profile.WaveSquareInterval

/-!
# Nested past and future frames

For a pair of intervals the common space is the larger past plane
minus the earlier exclusions. Rotations of that space can be made
by a right multiplication fixing the earlier future frame.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

variable {d a b j k r s t : ℕ}
  {P : Matrix (Fin d) (Fin a) ℂ} {Q : Matrix (Fin d) (Fin b) ℂ}
  {V : Matrix (Fin d) (Fin j) ℂ} {W : Matrix (Fin d) (Fin k) ℂ}
  {F : Matrix (Fin d) (Fin r) ℂ}
  {T : Matrix (Fin d) (Fin t) ℂ} {X : Matrix (Fin d) (Fin s) ℂ}

theorem conditional_inside (hp : Pᴴ * P = 1) (hv : Vᴴ * V = 1) (hk : j ≤ a)
    (J : Group r → Group d) (hj : Continuous J) :
    ∀ᵐ G ∂haar d, ∀ᵐ K ∂haar r,
      ∃ Y : Matrix (Fin d) (Fin (a-j)) ℂ, Inside P ((G*J K).val * V) Y := by
  let D := fun G => ((overlap P V G)ᴴ * overlap P V G).det
  have hm : Continuous D := ((continuous_overlap P V).matrix_conjTranspose.matrix_mul
    (continuous_overlap P V)).matrix_det
  have h₀ : ∀ᵐ G ∂haar d, D G ≠ 0 := by
    filter_upwards [positive_overlap P V hp hv hk (width hp)] with G hG
    exact (posSemidef_conjTranspose_mul_self _).posDef_iff_det_ne_zero.mp hG
  have he : MeasurableSet {G | D G ≠ 0} := (measurableSet_eq_fun hm.measurable measurable_const).compl
  filter_upwards [ae_right J hj he h₀] with G hg
  filter_upwards [hg] with K hK
  exact inside hp ((posSemidef_conjTranspose_mul_self _).posDef_iff_det_ne_zero.mpr hK) hk

lemma contained {G : Group d} (ht : Inside Q (G.val * V) T)
    (hx : Inside P (G.val * V) X) (hs : plane Q * P = P) :
    plane T * X = X := by
  have he : plane Q * X = X := by
    have hh : plane Q * plane P = plane P := by
      rw [plane,plane,← Matrix.mul_assoc]
      exact congrArg (· * Pᴴ) hs
    rw [← hx.past,← Matrix.mul_assoc,hh]
  rw [← ht.image,window_fixed he hx.future]

lemma contained_exclusion {G : Group d} (ht : Inside Q (G.val * V) T)
    (hx : Inside Q (G.val * W) X) (hs : plane W * V = V) :
    plane T * X = X := by
  have he : (G.val * V)ᴴ * X = 0 := by
    rw [← hs,plane,Matrix.mul_assoc W Wᴴ V,← Matrix.mul_assoc G.val W,
      conjTranspose_mul,Matrix.mul_assoc,hx.future,Matrix.mul_zero]
  rw [← ht.image,window_fixed hx.past he]

lemma room (h : Complementary V F) {G : Group d} (ht : Inside Q (G.val * V) T) :
    plane (G.val * F) * T = T := by
  have hs : plane (G.val * V) + plane (G.val * F) = 1 := by
    rw [plane_rotate,plane_rotate,← Matrix.add_mul,← Matrix.mul_add,plane,plane,h.complete,
      Matrix.mul_one]
    exact G.property.2
  have he := congrArg (· * T) hs
  rw [Matrix.add_mul,plane,Matrix.mul_assoc,ht.future,Matrix.mul_zero,zero_add,
    Matrix.one_mul] at he
  exact he

lemma twist (hf : Fᴴ * F = 1) (G : Group d) (ht : Tᴴ * T = 1)
    (he : plane (G.val * F) * T = T) (L : Group t) (K : Group r) :
    G * rotateIn hf (rotateIn (subframe ht he) L * K) =
      rotateIn ht L * (G * rotateIn hf K) := by
  rw [rotateIn_mul,← mul_assoc,rotateIn_push hf G (rotateIn (subframe ht he) L),
    rotateIn_inside _ ht he,mul_assoc]

lemma unchanged (h : Complementary V F) (P : Matrix (Fin d) (Fin a) ℂ)
    (G : Group d) (K : Group r) :
    interval P V (G * rotateIn h.extra K) = interval P V G := by
  rw [interval,interval,Submonoid.coe_mul,Matrix.mul_assoc,rotateIn_off _ _ h.ortho]

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
