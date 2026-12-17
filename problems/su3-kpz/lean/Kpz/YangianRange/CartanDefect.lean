import Kpz.YangianRange.CrossCancellation

/-!
# The Cartan obstruction is an on-site symmetry

Commute the density with the interval identity. The polynomial in
the total Lie generators is invariant. The ordered terms have
known endpoint differences, and their mixed terms cancel by the
root weights. Thus the bracket of the one-site root operators
generates a symmetry modulo a difference of translates.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A : Obs d (m+1)} {I J : Type*} [Fintype I] [Fintype J]

def SiteSymmetry (A : Obs d (m+1)) (M : One d) : Prop :=
  Difference (adM A (sumSpin M (m+1)))

namespace Coproduct

variable {R : RootBasis V I J} {a b : I}

lemma shifted_back {X Y : Obs d m}
    (he : SameWeight (R.w a) (R.w b) X Y R.E)
    (hf : SameWeight (R.w a) (R.w b) X Y R.F) (hl : L = 1+m) :
    adM (padL d 0 L 1 m X) (ordered V (R.H b) L) -
      adM (padL d 0 L 1 m Y) (ordered V (R.H a) L) =
    padL d 0 L 1 m (adM X (ordered V (R.H b) m) - adM Y (ordered V (R.H a) m)) := by
  subst L
  exact back_boundary X Y he hf 1

omit [NeZero d] in
lemma ad_sub (X Y Z : Obs d L) : adM (X-Y) Z = adM X Z - adM Y Z := by
  rw [ad_apply,ad_apply,ad_apply,Matrix.sub_mul,Matrix.mul_sub]
  abel

theorem bracket_witness (hi : SpinInvariant V A) {X Y : Obs d m}
    (hx : adM A (ordered V (R.H a) (m+1)) = coboundary d m X)
    (hy : adM A (ordered V (R.H b) (m+1)) = coboundary d m Y) :
    adM A (adM (ordered V (R.H a) (m+1)) (ordered V (R.H b) (m+1))) =
      coboundary d m (adM X (ordered V (R.H b) m) - adM Y (ordered V (R.H a) m)) := by
  obtain ⟨he,hf⟩ := weights hi hx hy
  have hl := front_boundary X Y he hf 1
  have hr := shifted_back he hf (by omega : m+1 = 1+m)
  rw [ad_derivation,hx,hy,ad_skew _ (coboundary d m Y),← sub_eq_add_neg,coboundary_apply,
    coboundary_apply,coboundary_apply,ad_sub,ad_sub,sub_sub_sub_comm]
  exact congrArg₂ (· - ·) hr hl

omit [NeZero d] in
lemma commutes_rootSum (R : RootBasis V I J) {X : Obs d L} (hi : SpinInvariant V X)
    (u : J → ℝ) : Commute X (rootSum R.toRootBrackets u L) := by
  exact Commute.sum_right _ _ _ fun i _ =>
    ((spin_image hi (lieImage_star (R.root i))).mul_right
      (spin_image hi (R.root i))).smul_right _

theorem cartan_symmetry (R : RootBasis V I J) (hi : SpinInvariant V A)
    (ht : LocalTest V A) (a b : I) :
    SiteSymmetry A (adM (R.K (R.w a)) (R.K (R.w b))) := by
  obtain ⟨X,_,hx⟩ := ht _ (R.cartan a)
  obtain ⟨Y,_,hy⟩ := ht _ (R.cartan b)
  have hm := commutes_rootSum R hi (R.w a)
  have hn := commutes_rootSum R hi (R.w b)
  have hc : Commute A (adM (rootSum R.toRootBrackets (R.w a) (m+1))
      (rootSum R.toRootBrackets (R.w b) (m+1))) :=
    (hm.mul_right hn).sub_right (hn.mul_right hm)
  refine ⟨adM Y (ordered V (R.H a) m) - adM X (ordered V (R.H b) m),
    by rw [ntr_sub,ad_trace,ad_trace,sub_zero],?_⟩
  rw [← cartan_identity R a b (m+1),map_sub,ad_eq_zero hc.eq,zero_sub,
    bracket_witness hi hx hy,← map_neg,neg_sub]

end Coproduct
end Kpz.Yangian.Range
