import Kpz.Profile.ScatterCrossRLL
import Kpz.Profile.ScatterPairCharge

/-!
# Removing the metric from the paired charge trace

The total charge on a pair commutes with the pair's internal
exchange and its positive square root. Cyclicity of the trace
therefore eliminates the four square roots. The resulting expression
only involves elementary exchanges.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.LaxFamily Kpz.Rows.Gate
open scoped MatrixOrder ComplexOrder ComplexConjugate

namespace Kpz.Profile.Scatter

open Braid

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]

lemma stripped_trace {D W P S : Mat (ι × ι)} {Q : Mat ι}
    (hd : IsUnit D) (hw : Wᴴ * W = 1) (he : W * D = D * (swapM * P)) (hs : S * P = 1)
    (ha : Commute D (auxHom ι ι Q)) (hb : Commute D (siteHom ι ι Q)) :
    tauA (Wᴴ * auxHom ι ι Q * W * siteHom ι ι Q) =
      tauA (S * siteHom ι ι Q * P * siteHom ι ι Q) := by
  have hi : Wᴴ * D * swapM = D * S := by
    have hp : IsUnit P := IsUnit.of_mul_eq_one S (mul_eq_one_comm.mp hs)
    apply hp.mul_right_cancel
    rw [Matrix.mul_assoc D, hs, Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc,
      ← he, ← Matrix.mul_assoc, hw, Matrix.one_mul]
  rw [tauA, tauA]
  apply congrArg ((Fintype.card (ι × ι) : ℂ)⁻¹ * ·)
  symm
  apply trace_of_intertwine hd
  have hs' : auxHom ι ι Q * (D * (swapM * P)) = D * (swapM * (siteHom ι ι Q * P)) := by
    rw [← Matrix.mul_assoc, ← ha.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (auxHom _ _ _), ← register_swap_right, Matrix.mul_assoc swapM]
  simp only [Matrix.mul_assoc]
  rw [← hb.eq, ← Matrix.mul_assoc W, he, ← Matrix.mul_assoc (auxHom _ _ _), hs']
  simp only [← Matrix.mul_assoc, hi]

namespace RectangleModule

variable {a s : ℕ} (R : RectangleModule ι d a s)
  (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1)

lemma strip_charge {z : ℂ} (hz : |z.re| < 1) (q : Mat (Fin d)) :
    Commute (R.stripMatrix ha₀ ha z) (R.pairCharge q) := by
  have he := (R.strip_spec ha₀ ha hz).total
  change Intertwines _ R.pairZ R.pairZ at he
  rw [R.pairZ_eq] at he
  have hf := he.add ((Intertwines.one _).smul ((s:ℂ)-a))
  rw [sub_add_cancel] at hf
  unfold pairCharge
  induction q using Matrix.induction_on' with
  | h_zero => simp
  | h_add M N hm hn =>
    rw [map_add R.action, map_add (auxHom ι ι), map_add (siteHom ι ι), add_add_add_comm]
    exact hm.add_right hn
  | h_std_basis i j c =>
    rw [R.action_single, map_smul, map_smul, ← smul_add]
    exact (show Commute _ (R.pairAction j i) from hf j i).smul_right _

include hx in
lemma root_charge (q : Mat (Fin d)) : Commute (R.pairRoot ha₀ ha x) (R.pairCharge q) :=
  (R.strip_charge ha₀ ha (z := x) hx q).cfcₙ_nnreal NNReal.sqrt

def crossingReverse (u v x y : ℝ) :=
  (Braid.cross (R.move₁ ha₀ ha) (R.move₂ ha₀ ha) (R.move₃ ha₀ ha)
    (Braid.lower u x) (Braid.upper u x) (Braid.lower v y) (Braid.upper v y))ᴴ

def crossingTrace (u v x y : ℝ) (q : Mat (Fin d)) :=
  tauA (R.crossingReverse ha₀ ha u v x y * back ι (R.pairCharge q) *
    R.crossing ha₀ ha u v x y * back ι (R.pairCharge q))

include hx hy

lemma crossing_inverse (u v : ℝ) :
    R.crossingReverse ha₀ ha u v x y * R.crossing ha₀ ha u v x y = 1 := by
  have hr : Respect (R.stripMatrix ha₀ ha) := R.strip_respect ha₀ ha
  exact Braid.inverse_adjoint (hr.extend (front ι) conjTranspose_auxHom)
    (hr.extend (middle ι) middle_adj) (hr.extend (back ι) conjTranspose_siteHom)
    (near hx hy u v).first.last
    (by rw [← neg_star_upper, star_neg, star_star, neg_neg])
    (by rw [← neg_star_upper, star_neg, star_star, neg_neg])

include hs in
theorem crossing_trace (u v : ℝ) (q : Mat (Fin d)) :
    let W := R.crossingUnitary ha₀ ha u v x y
    tauA (Wᴴ * front ι (R.pairCharge q) * W * back ι (R.pairCharge q)) =
      R.crossingTrace ha₀ ha u v x y q := by
  apply stripped_trace (R.crossRoot_unit ha₀ ha hx hy)
    (R.crossing_unitary ha₀ ha hs hx hy u v) (R.crossingUnitary_mul ha₀ ha hx hy u v)
    (R.crossing_inverse ha₀ ha hx hy u v)
  · exact ((R.root_charge ha₀ ha hx q).map (front ι)).mul_left (aux_site_comm _ _).symm
  exact (show Commute (front ι (R.pairRoot ha₀ ha x)) (back ι (R.pairCharge q)) from
    aux_site_comm _ _).mul_left
    ((R.root_charge ha₀ ha hy q).map (back ι))

end RectangleModule

end Kpz.Profile.Scatter
