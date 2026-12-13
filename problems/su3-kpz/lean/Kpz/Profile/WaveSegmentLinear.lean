import Kpz.Profile.WaveSegmentDeformation

/-!
# The linear response to replacing an interval
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {n : ℕ} {e : Bool} {A B : Table n} {w z : ℂ}


variable {C H I X Y Z : Edge n} {A₀ : Table n} {p : Span n} {M r L : ℝ}

def impulse (X Y : Edge n) (r : ℝ) (z : ℂ) : Operator n :=
  ((r:ℂ)*(1+z)) • jet X - ((r:ℂ)*(1+z)) • jet Y

lemma Small.impulse_error (h : Small e p C X A r L M) (g : Small e p H Y B r L M)
    (hz : ‖z‖ ≤ 400*L) :
    ‖rail e C z - rail e H z - impulse X Y r z‖ ≤ r^2*M^2 := by
  let a := (r:ℂ)*(1+z)
  rw [show rail e C z - rail e H z - impulse X Y r z =
      (rail e C z - 1 - a • jet X) - (rail e H z - 1 - a • jet Y) by
      unfold impulse a; abel]
  refine (norm_sub_le _ _).trans ((add_le_add (h.error z hz) (g.error z hz)).trans ?_)
  simpa using combine (a:=1) (b:=1) (d:=2) (sq_nonneg r) h.enough (by decide) (by decide)

lemma Small.impulse_le (h : Small e p C X A r L M) (g : Small e p H Y B r L M)
    (hz : ‖z‖ ≤ 400*L) : ‖impulse X Y r z‖ ≤ r*M^3 :=
  (norm_sub_le _ _).trans ((add_le_add (h.steering hz) (g.steering hz)).trans
    (combine h.coeff h.enough (by decide) (by decide)))

lemma Small.jump_error (h : Small e p C X A r L M) (g : Small e p H Y B r L M)
    (hz : ‖z‖ ≤ 400*L) :
    ‖Replacement.jump e C H z - impulse X Y r z‖ ≤ r^2*M^9 := by
  have hi := norm_pair (h.inverse z hz) (h.increment hz)
  rw [mul_sub,mul_one,Matrix.nonsing_inv_mul _ (rail_unit h.middle _ _),norm_sub_rev] at hi
  have hs := norm_pair hi (h.diff g hz)
  rw [sub_mul,one_mul,← jump_eq h.toFits] at hs
  apply (norm_sub_le_norm_sub_add_norm_sub _ (rail e C z - rail e H z) _).trans
  have hh := hs.trans_eq (show M*(r*M^3)*(r*M^4) = r^2*M^8 by ring)
  exact (add_le_add hh (h.impulse_error g hz)).trans
    (combine (sq_nonneg _) h.enough (by decide) (by decide))

lemma Small.density_error [NeZero n] (h : Small e p C X A r L M) (g : Small e p H Y B r L M)
    (i : Small e p I Z A₀ r L M) {U U₀ : Operator n}
    (hU : ‖U-U₀‖ ≤ r*M^12) (hU₀ : ‖U₀‖ ≤ M^2)
    (hw : Annulus L w) (hw' : ‖w‖ ≤ 100*L) :
    let V := remainder e p I A₀ w
    ‖density e p C H A B U w - normalized (U₀ * V * impulse X Y r w * V⁻¹)‖ ≤
      r^2*M^22 := by
  intro V
  rw [density,norm_sub_trace]
  apply (normalized_le _ (NeZero.pos n)).trans
  have hu := diff_pair hU (h.part_diff i hw hw').1 hU₀ (h.part_left hw)
  have hu' := hu.trans ((show r*M^12*M+M^2*(r*M^10) = r*M^13+r*M^12 by ring).trans_le
    (combine (d:=14) h.coeff h.enough (by decide) (by decide)))
  have hv := norm_pair hU₀ (i.part_left hw)
  have ht := diff_pair hu' (h.jump_error g hw.2.1) hv (h.jump g hw.2.1)
  have ht' := ht.trans ((show r*M^14*(r*M^5)+(M^2*M)*(r^2*M^9)=r^2*M^19+r^2*M^12
    by ring).trans_le (combine (d:=20) (sq_nonneg _) h.enough (by decide) (by decide)))
  have hd := diff_pair ht' (g.part_diff i hw hw').2
    (norm_pair hv (h.impulse_le g hw.2.1)) (g.part_right hw)
  exact hd.trans ((show r^2*M^20*M+M^2*M*(r*M^3)*(r*M^10) = r^2*M^21+r^2*M^16
    by ring).trans_le (combine (sq_nonneg _) h.enough (by decide) (by decide)))

def insertion (U V : Operator n) (X : Edge n) :=
  normalized (U * V * jet X * V⁻¹)

lemma scale_impulse (U V : Operator n) (X Y : Edge n) (r : ℝ) (z : ℂ) :
    normalized (U * V * impulse X Y r z * V⁻¹) =
      (1+z) * ((r:ℂ) * (insertion U V X - insertion U V Y)) := by
  simp only [insertion,impulse,mul_sub,Matrix.mul_smul,sub_mul,Matrix.smul_mul,
    normalized,trace_sub,Matrix.trace_smul,smul_eq_mul]
  ring

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
