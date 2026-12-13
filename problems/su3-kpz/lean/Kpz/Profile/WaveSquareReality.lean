import Kpz.Profile.WaveSquareCluster
import Kpz.Profile.WaveSquareCoordinates

/-!
# Reflection of a finite rail and its two coordinate systems

For real rapidities the continuation across the real axis is the inverse
adjoint. At the common origin, changing the rapidity shifts the pole of
the local coordinate by a real translation in reciprocal coordinates.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory Kpz.Profile.Scatter
open scoped Topology ComplexConjugate Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate

namespace Angular.RankOne.Rail

open Square

variable {ι : Type} {n : ℕ} {s : ι → RowLabel} {b R : ℝ} {L : List ι}

lemma translated (hs : ∀ i, Small R (s i)) (p : ι → Plane (Fin n)) {z : ℂ}
    (h : 1+(b:ℂ)*(R*z) ≠ 0) :
    path s b L p (Disk.localize b (R*z)) = rail hs L p z := by
  rw [← centered hs p]
  simp only [path,Disk.localize_angle h]

lemma patch_star (P : Plane (Fin n)) (z : ℂ) :
    (patch P.val z)ᴴ = patch P.val (conj z) := by
  have hp : P.valᴴ = P.val := P.property.isSelfAdjoint
  simp only [patch,conjTranspose_smul,conjTranspose_add,conjTranspose_one,hp,
    Complex.star_def,← Complex.exp_conj,map_div₀,map_neg,map_natCast,map_sub,map_one]

lemma reflect (h : radius s b R L) {p : ι → Plane (Fin n)} (hp : ∀ i, IsLine (p i))
    {z : ℂ} (hz : ‖z‖ ≤ R) : (path s b L p (conj z))ᴴ * path s b L p z = 1 := by
  induction L with
  | nil => simp [path]
  | cons i L ih =>
    have ht := (h i (by simp)).conjugate hz
    have hh : radius s b R L := fun k hk => h k (List.mem_cons_of_mem i hk)
    change (patch _ _ * path s b L p (conj z))ᴴ * (patch _ _ * path s b L p z) = _
    rw [conjTranspose_mul,patch_star,ht,Matrix.mul_assoc,← Matrix.mul_assoc (patch _ _),
      (hp i).patch_add,neg_add_cancel,show patch (p i).val 0 = 1 by simp [patch],
      Matrix.one_mul,ih hh]

lemma determinant [NeZero n] {p : ι → Plane (Fin n)} (hp : ∀ i, IsLine (p i))
    (s : ι → RowLabel) (b : ℝ) (L : List ι) (z : ℂ) :
    (path s b L p z).det = 1 := by
  induction L with
  | nil => simp [path]
  | cons i L ih =>
    change (patch (p i).val _ * path s b L p z).det = 1
    obtain ⟨v,hv,hp⟩ := hp i
    rw [Matrix.det_mul,hp,ih,mul_one]
    exact site_det (NeZero.pos n) hv _

end Angular.RankOne.Rail

end Kpz.Profile.UniformColour.Certificate
