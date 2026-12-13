import Kpz.Profile.WaveSegmentInput
import Kpz.Profile.WaveSquareRailChange
import Kpz.Profile.WaveSegmentContour

/-!
# The two orientations of a normalized matrix rectangle
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {n : ℕ} {e : Bool} {A B : Table n} {w z : ℂ}


def atEdge (e : Bool) (z : ℂ) := if e then z⁻¹ else z

def wave (e : Bool) (A : Table n) (z : ℂ) := Table.loop 1 (atEdge e z) A

def onEdge (A : Table n) (e b : Bool) := rail e (Table.edge e b A)

lemma rail_append (e : Bool) (C D : Edge n) (z : ℂ) :
    rail e (appendEdge e C D) z = rail e C z * rail e D z := by
  cases e <;> simp [rail,appendEdge,productEdge_value,conjTranspose_mul]

lemma atEdge_twice (e : Bool) (z : ℂ) : atEdge e (atEdge e z) = z := by
  cases e <;> simp [atEdge]

lemma atEdge_ne (e : Bool) (hz : z ≠ 0) : atEdge e z ≠ 0 := by
  cases e <;> simp [atEdge,hz]

lemma wave_in (ha : A.Factorization) (e : Bool) (hz : z ≠ 0) :
    wave e A z = onEdge A e true z * onEdge A (!e) false z⁻¹ := by
  cases e
  · rw [wave,ha.other (by norm_num) (atEdge_ne _ hz)]
    simp [atEdge,near,far,onEdge,rail,S,Q,edge_value]
  simp [wave,atEdge,Table.loop,Table.ratio,near,far,onEdge,rail,R,P,edge_value]

lemma wave_out (ha : A.Factorization) (e : Bool) (hz : z ≠ 0) :
    wave e A z = onEdge A (!e) true z⁻¹ * onEdge A e false z := by
  cases e
  · simp [wave,atEdge,Table.loop,Table.ratio,near,far,onEdge,rail,R,P,edge_value]
  rw [wave,ha.other (by norm_num) (atEdge_ne _ hz)]
  simp [atEdge,near,far,onEdge,rail,S,Q,edge_value]

lemma onEdge_inv (ha : A.Factorization) (e b : Bool) (z : ℂ) :
    (onEdge A e b z)⁻¹ = if e then A.read e b (1+z)
      else (A.read e b (conj (-1-z)))ᴴ := by
  cases e
  · exact Matrix.inv_eq_left_inv (ha.reflect false b _)
  exact Matrix.inv_eq_right_inv (ha.reflect true b _)

lemma onEdge_hol (ha : A.Factorization) (e b : Bool) (z : ℂ) :
    Hol (onEdge A e b) z ∧ Hol (fun t => (onEdge A e b t)⁻¹) z := by
  have h₁ : DifferentiableAt ℂ (fun t : ℂ => 1+t) z := by fun_prop
  have h₂ : DifferentiableAt ℂ (fun t : ℂ => -1-t) z := by fun_prop
  simp only [onEdge_inv ha]
  cases e
  · exact ⟨ha.direct false b h₂,ha.dual false b h₂⟩
  exact ⟨ha.dual true b h₁,ha.direct true b h₁⟩

lemma rail_det {X : Edge n} (hx : Special (value X)) (e : Bool) (z : ℂ) :
    (rail e X z).det = 1 := by
  cases e <;> simp [rail,det_conjTranspose,hx.det]

lemma onEdge_unit (ha : A.Factorization) (e b : Bool) (z : ℂ) :
    IsUnit (onEdge A e b z).det := by
  have he : Special (value (Table.edge e b A)) := ha.special e b
  rw [onEdge,rail_det he]
  exact isUnit_one

lemma wave_unit (ha : A.Factorization) (e : Bool) (z : ℂ) :
    IsUnit (wave e A z).det := by
  have he := ha.unit 1 (atEdge e z)
  have h := congrArg Matrix.det he
  rw [det_mul,det_one] at h
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (h.trans_ne one_ne_zero))

lemma onEdge_start (ha : A.Factorization) (e b : Bool) :
    onEdge A e b (-1) = 1 := by
  cases e <;> simp [onEdge,rail,edge_value,ha.origin]

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
