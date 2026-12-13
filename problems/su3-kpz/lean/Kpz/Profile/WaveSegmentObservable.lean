import Kpz.Profile.WaveSegmentJump

/-!
# An exact contour representation of the change in the observed trace
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {n : ℕ} {e : Bool} {A B : Table n} {w z : ℂ}


variable {C H : Edge n} {p : Span n}

def bridge (e : Bool) (A B : Table n) (u v : ℂ) :=
  wave e B v * (wave e A u)⁻¹

def wrap (e : Bool) (A B : Table n) (X : Operator n) (z : ℂ) :=
  normalized (X * quotient e A B z)

def density (e : Bool) (p : Span n) (C H : Edge n) (A B : Table n)
    (X : Operator n) (z : ℂ) :=
  normalized (X * remainder e p C A z * jump e C H z * (remainder e p H B z)⁻¹)

lemma norm_sub_trace (U V : Operator n) :
    normalized U - normalized V = normalized (U-V) := by
  rw [normalized,normalized,normalized,trace_sub,mul_sub]

lemma wrap_hol (ha : A.Factorization) (hb : B.Factorization) (e : Bool) (X : Operator n) :
    Differentiable ℂ (wrap e A B X) := by
  intro z
  have hc : Hol (fun _ : ℂ => X) z := fun _ _ => differentiableAt_const _
  exact (hc.mul (quotient_hol ha hb e z)).normalized

lemma Fits.wrap_sub (h : Fits e p C A) (h' : Fits e p H B)
    (X : Operator n) (hz : z ≠ 0) :
    wrap e A B X z - wrap (!e) A B X z⁻¹ = density e p C H A B X z := by
  rw [wrap,wrap,norm_sub_trace,← mul_sub,h.jump_identity h' hz,density]
  simp only [Matrix.mul_assoc]

lemma Fits.project (h : Fits e p C A) (h' : Fits e p H B)
    (X : Operator n) {R : ℝ} (hR : 1 < R) (hu : ‖w‖ < R) :
    wrap e A B X w - wrap e A B X (-1) =
      circleAverage (fun z => Contour.subtraction w z * density e p C H A B X z) 0 R := by
  exact Contour.project (wrap_hol h.factor h'.factor _ _) (wrap_hol h.factor h'.factor (!e) _)
    hR hu fun z hz => h.wrap_sub h' X (norm_ne_zero_iff.mp (hz.trans_ne (by linarith)))

lemma trace_exchange (X Y : Operator n) : normalized (X*Y) = normalized (Y*X) := by
  rw [normalized,normalized,trace_mul_comm]

lemma Fits.observe_eq (h : Fits e p C A) (a b : ℂ) :
    observe a b A = normalized
      ((wave e A (atEdge e (spectral 1 a)))⁻¹ * wave e A (atEdge e (spectral 1 b))) := by
  rw [observe,Table.observation,wave,wave,atEdge_twice,atEdge_twice,h.factor.back]

lemma Fits.comparison (h : Fits e p C A) (h' : Fits e p H B) (a b : ℂ) :
    let u := atEdge e (spectral 1 a)
    let v := atEdge e (spectral 1 b)
    let X := bridge e A B u v
    observe a b A - observe a b B = wrap e A B X v - wrap e A B X u := by
  intro u v X
  have hu : u ≠ 0 := atEdge_ne _ (spectral_ne _ _)
  have hv : v ≠ 0 := atEdge_ne _ (spectral_ne _ _)
  rw [h.observe_eq,h'.observe_eq,wrap,wrap,← h.whole h' hv,← h.whole h' hu]
  dsimp only [X,bridge]
  rw [Matrix.mul_assoc, Matrix.mul_assoc _ ((wave e A u)⁻¹),
    Matrix.nonsing_inv_mul_cancel_left _ _ (wave_unit h.factor _ _),
    trace_exchange (wave e B v) _,Matrix.mul_assoc,Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (wave_unit h'.factor _ _),Matrix.mul_one,
    trace_exchange (wave e B v) _]

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
