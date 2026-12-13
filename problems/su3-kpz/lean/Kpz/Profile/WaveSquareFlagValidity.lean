import Kpz.Profile.WaveSquareFlagImages

/-!
# Lifting from a quotient of the past flag

The earlier exclusion has rank at least the dimension of the past
removed in forming the quotient. A left inverse on this removed
space vanishes on the intersection, and therefore supplies a left
inverse of the quotient on the intersection.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open Angular Angular.RankOne

variable {n m a b j l r : ℕ} {w : ℝ}

namespace Lattice

variable (P : Lattice n m w) {U V U' V' : Group n}

lemma lift (h : Regular U V) (i : Fin m) :
    (P.L U V i * P.X U i) * P.E U V i = P.E U V i := by
  obtain ⟨X,hX⟩ := P.E_frame h i
  obtain ⟨Y,hY,hY',_⟩ := layer_frame U (P.lower i) (P.upper i) (P.lt i).le
  have he : P.E U V i = plane X := hX.image
  have hy : P.X U i = plane Y := hY'.symm
  let B := (inverseOn (screen V.val (P.exclude i)) (screen U.val (P.lower i)))ᴴ
  have hu : B * screen U.val (P.lower i) = screen U.val (P.lower i) :=
    inverse_lifts (columns_iso (unit U) _) (h.reverse _ _ (P.grid_mono (by omega)))
  have hv : B * screen V.val (P.exclude i) = B :=
    inverse_adjoint_support (columns_iso (unit V) _) (columns_iso (unit U) _)
  have hz : screen V.val (P.exclude i) * X = 0 := by
    rw [screen,Matrix.mul_assoc,hX.future,Matrix.mul_zero]
  have hb : B * X = 0 := by rw [← hv,Matrix.mul_assoc,hz,Matrix.mul_zero]
  have hp : (1-B) * (plane Y * X) = X := by
    have hw : screen U.val (P.upper i) * X = X := hX.past
    rw [hY',layer,Matrix.sub_mul _ _ X,hw,Matrix.sub_mul,Matrix.one_mul,
      Matrix.mul_sub,hb,← Matrix.mul_assoc,hu]
    abel
  have hl : (Xᴴ * (1-B) * Y) * (Yᴴ * X) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Y,show Y * Yᴴ = plane Y from rfl,
      Matrix.mul_assoc,hp,hX.unit]
  have hf : ((Yᴴ * X)ᴴ * (Yᴴ * X)).PosDef := by
    apply Matrix.PosDef.conjTranspose_mul_self
    intro v w hvw
    have hn := congrArg (Matrix.mulVec (Xᴴ * (1-B) * Y)) hvw
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hl,one_mulVec,one_mulVec] at hn
  rw [L,he,hy,inverse_adjoint_support hY hX.unit,inverse_lifts hX.unit hf]

lemma valid {W : Operator n} {A : ℝ}
    {M N : Fin m → Operator n} {factor : Fin m → ℂ}
    (h : Regular U V) (h' : Regular U' V')
    (htransport : ∀ i, P.E U' V' i * (W * P.E U V i) = W * P.E U V i)
    (hquotient : ∀ i, P.X U' i * (W * P.E U V i) =
      (factor i • (M i * N i)) * (P.X U i * P.E U V i))
    (hdrift : ∀ i, ‖factor i‖ ≤ exp A) :
    (P.split U V U' V' M N factor).Valid W A :=
  ⟨P.J_planes h,P.E_planes h',P.E_planes h.flip,P.first h,P.last _ _ _ _ _ _ _,
    P.image h,P.support h,htransport,P.lift h',hquotient,hdrift⟩


end Lattice

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
