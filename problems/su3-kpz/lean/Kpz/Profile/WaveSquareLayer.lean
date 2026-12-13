import Kpz.Profile.WaveSquareAdvance

/-!
# Composition through an intermediate quotient
-/

noncomputable section

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular Angular.RankOne

variable {n l r : ℕ} {A B : Operator n} {U V : Group n}

lemma nested_screen (U : Group n) (hl : l ≤ n) (hr : r ≤ n) (h : l ≤ r) :
    screen U.val hr * screen U.val hl = screen U.val hl := by
  have he : screen U.val hr * columns U.val hr = columns U.val hr := by
    rw [screen,Matrix.mul_assoc,columns_iso (unit U),Matrix.mul_one]
  have he' : screen U.val hr * columns U.val hl = columns U.val hl := by
    have hx := congrArg (fun M : Matrix (Fin n) (Fin r) ℂ =>
      M.submatrix id (Fin.castLE h)) he
    rwa [Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id] at hx
  rw [show screen U.val hl = columns U.val hl * (columns U.val hl)ᴴ from rfl,← Matrix.mul_assoc,he']

lemma screen_adjoint (U : Group n) (hr : r ≤ n) :
    (screen U.val hr)ᴴ = screen U.val hr := (screen_star (unit U) hr).isSelfAdjoint

lemma screen_square (U : Group n) (hr : r ≤ n) :
    (screen U.val hr) * screen U.val hr = screen U.val hr :=
  nested_screen U hr hr le_rfl

lemma layer_annihilate (U : Group n) (hl : l ≤ n) (hr : r ≤ n) (h : l ≤ r) :
    layer U hl hr * screen U.val hl = 0 := by
  rw [layer,sub_mul,nested_screen _ _ _ h,screen_square,sub_self]

lemma layer_square (U : Group n) (hl : l ≤ n) (hr : r ≤ n) (h : l ≤ r) :
    layer U hl hr * layer U hl hr = layer U hl hr := by
  have he := congrArg Matrix.conjTranspose (nested_screen U hl hr h)
  rw [conjTranspose_mul,screen_adjoint,screen_adjoint] at he
  rw [show layer U hl hr * layer U hl hr =
      layer U hl hr * screen U.val hr - layer U hl hr * screen U.val hl by
    exact mul_sub _ _ _,layer_annihilate _ _ _ h,sub_zero,layer,sub_mul,screen_square,he]

lemma move_supported {X : Operator n} {hr : r ≤ n}
    (ht : (V.valᴴ * A * U.val).BlockTriangular id) (hx : screen U.val hr * X = X) :
    screen V.val hr * (A * X) = A * X := by
  have he := congrArg (· * X) (screen_move (unit V) ht hr)
  simpa only [Matrix.mul_assoc,hx] using he

lemma layer_quotient {X : Operator n} (hl : l ≤ n) {hr : r ≤ n} (h : l ≤ r)
    (ht : (V.valᴴ * A * U.val).BlockTriangular id) (hx : screen U.val hr * X = X) :
    layer V hl hr * (A * X) = (layer V hl hr * A * layer U hl hr) * (layer U hl hr * X) := by
  have he : layer V hl hr * (A * screen U.val hl) = 0 := by
    have hu := screen_move (unit V) ht hl
    calc
      _ = layer V hl hr * (screen V.val hl * (A * screen U.val hl)) := by rw [hu]
      _ = 0 := by rw [← Matrix.mul_assoc,layer_annihilate _ _ _ h,zero_mul]
  rw [Matrix.mul_assoc _ (layer U hl hr),← Matrix.mul_assoc (layer U hl hr),
    layer_square _ _ _ h,Matrix.mul_assoc,
    show layer U hl hr = screen U.val hr - screen U.val hl from rfl,sub_mul,hx,mul_sub,mul_sub,
    ← Matrix.mul_assoc A (screen U.val hl),← Matrix.mul_assoc (layer V hl hr) (A * screen U.val hl) X,
    he,zero_mul,sub_zero]

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
