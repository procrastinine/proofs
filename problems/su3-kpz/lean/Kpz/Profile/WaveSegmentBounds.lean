import Kpz.Profile.WaveSegmentMoment
import Kpz.Profile.WaveSquareReverseFlag

/-!
# The inverse quotient under reflection of a physical edge
-/

noncomputable section

open Matrix MeasureTheory Real
open scoped Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Square.Rotation

open _root_.Kpz.Profile.UniformColour.Certificate.Angular _root_.Kpz.Profile.UniformColour.Certificate.Angular.RankOne

namespace Portion

variable {n k r l a : ℕ} {U V : Group n} {A : Operator n} {W : Matrix (Fin n) (Fin k) ℂ}


open Square.Disk Square.Disk.Table Angular.RankOne.Rail

variable {m q : ℕ} {t w c : ℝ} {z : ℂ}

lemma reflection {B : Edge n} (hb : Special (value B)) (U : Group n)
    (hl : l ≤ n) (hr : r ≤ n) (z : ℂ) :
    forward (value B (conj z)) (revFlag U) (Nat.sub_le n r) (Nat.sub_le n l) =
      (backward (value B z) U hl hr)ᴴ := by
  have ha : (value B z).det ≠ 0 := by rw [hb.det]; simp
  have hm : value B (conj z) = (value B z)⁻¹ᴴ := by
    rw [Matrix.inv_eq_left_inv (hb.reflect z),conjTranspose_conjTranspose]
  have hu : layer (revFlag U) (Nat.sub_le n r) (Nat.sub_le n l) = layer U hl hr := by
    rw [revFlag_layer]
    have he {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) (h : a = b) :
        screen U.val ha = screen U.val hb := by subst b; rfl
    exact congrArg₂ (· - ·) (he _ hr (Nat.sub_sub_self hr)) (he _ hl (Nat.sub_sub_self hl))
  have hh (V : Group n) : (layer V hl hr)ᴴ = layer V hl hr := by
    rw [layer,conjTranspose_sub,screen_adjoint,screen_adjoint]
  rw [hm,forward,hu,revFlag_advance ha U hl hr,backward,conjTranspose_mul,
    conjTranspose_mul,hh,hh,Matrix.mul_assoc]

end Portion

open Square.Disk Square.Disk.Table

variable {n m k l r : ℕ} [NeZero n] {t w : ℝ}

theorem segment (s : RankScale m k w) (hn : 1 < n) (ht : 0 ≤ t) (z : ℂ)
    (hz : 16*w*t*z.im^2 ≤ n) (U : Group n) (hlr : l < r) (hr : r ≤ n)
    (hw : (r:ℝ)-l ≤ 3.01*w) :
    Control (axisLaw n t) (16*k) (fun B =>
      ‖(exp (-drift n l t z):ℂ) • forward (value B z) U (hlr.le.trans hr) hr‖)
      (exp 2.3) ∧
    Control (axisLaw n t) (16*k) (fun B =>
      ‖(exp (drift n l t z):ℂ) • backward (value B z) U (hlr.le.trans hr) hr‖)
      (exp 2.3) := by
  refine ⟨Portion.control s hn ht z hz U hlr hr hw (by linarith),?_⟩
  have htime : 16*w*t*(conj z).im^2 ≤ n := by
    rwa [Complex.conj_im,neg_sq]
  have hl := hlr.le.trans hr
  have hsize : ((n-l:ℕ):ℝ) - ((n-r:ℕ):ℝ) ≤ 3.01*w := by
    rw [Nat.cast_sub hl,Nat.cast_sub hr]
    linarith
  have h := Portion.control s hn ht (conj z) htime (revFlag U)
    (show n-r < n-l by omega) (Nat.sub_le _ _) hsize (Portion.bias ht hz hr hw)
  rw [neg_neg] at h
  have he : (fun B : Edge n =>
      ‖(exp (drift n l t z):ℂ) • forward (value B (conj z)) (revFlag U)
        (Nat.sub_le n r) (Nat.sub_le n l)‖) =ᵐ[axisLaw n t]
      (fun B => ‖(exp (drift n l t z):ℂ) • backward (value B z) U hl hr‖) := by
    filter_upwards [(axis_rowLaw n ht).special] with B hB
    rw [Portion.reflection hB U hl hr z,norm_smul,norm_smul,l2_opNorm_conjTranspose]
  exact h.mono (h.finite.aestronglyMeasurable.congr he) (he.mono fun _ h => (congrArg norm h).ge)

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
