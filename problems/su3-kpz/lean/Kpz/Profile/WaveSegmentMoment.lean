import Kpz.Profile.WaveSegmentScale

/-!
# A norm bound from the physical diagonal test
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

variable [NeZero n]

lemma direction_moment (hn : 1 < n) (ht : 0 ≤ t) (hq : (q:ℝ) ≤ 2*w)
    (hz : 16*w*t*z.im^2 ≤ n) (U : Group n) (j : Fin n) (hr : r ≤ n)
    (hc : drift n j.val t z - c ≤ 0.4)
    (hp : screen U.val j.isLt.le = screen V.val j.isLt.le)
    (hx : layer U j.isLt.le hr *ᵥ V.val.col j = V.val.col j) :
    let f := fun B : Edge n => intensity U j.isLt.le hr c (value B z) (V.val.col j)^q
    Integrable f (axisLaw n t) ∧ (∫ B, f B ∂axisLaw n t) ≤ exp 2 ^ q := by
  intro f
  let g := fun B : Edge n => exp (2*q*growth V j (value B z))
  obtain ⟨hi,hb⟩ := axis_moment hn ht V j z q
  have he : f =ᵐ[axisLaw n t] (fun B => exp (-2*q*c) * g B) := by
    filter_upwards [(axis_rowLaw n ht).special] with B hB
    exact intensity_pow (show (value B z).det ≠ 0 by rw [hB.det]; simp) j hr c q hp hx
  refine ⟨(hi.const_mul _).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans (fluctuation_cost j ht hq hz hc)

theorem control (s : RankScale m k w) (hn : 1 < n) (ht : 0 ≤ t)
    (z : ℂ) (hz : 16*w*t*z.im^2 ≤ n) (U : Group n) (hlr : l < r) (hr : r ≤ n)
    (hw : (r:ℝ)-l ≤ 3.01*w) {c : ℝ} (hc : drift n l t z - c ≤ 0.4) :
    Control (axisLaw n t) (16*k) (fun B =>
      ‖(exp (-c):ℂ) • forward (value B z) U (hlr.le.trans hr) hr‖) (exp 2.3) := by
  let j : Fin n := ⟨l,hlr.trans_le hr⟩
  obtain ⟨W,hW,he,-⟩ := layer_frame U j.isLt.le hr hlr.le
  obtain ⟨X,hX,hV⟩ := rotation U j hr hlr hW he
  let q := ⌊2*w⌋₊
  have hq : 16*k ≤ q := s.test_length
  have hp : 0 < q := by have := s.pos; omega
  have hm := probe U j.isLt.le hr hlr.le z c t he hX
  have hs : ((r-j.val:ℕ):ℝ) ≤ 3.01*w := by
    rw [Nat.cast_sub (show j.val ≤ r from hlr.le)]; exact hw
  refine (hm.estimate hp (C:=exp 2) ?_ (exp_pos _).le (direction_cost s hs)
    (exp_pos _).le).restrict (by omega)
  filter_upwards with G
  obtain ⟨V,hv,hg⟩ := hV G
  have hx : layer U j.isLt.le hr *ᵥ V.val.col j = V.val.col j := by
    rw [← hg,← he,supported_plane hW]
  simp only [hg]
  exact direction_moment hn ht s.test_floor.2 hz U j hr hc hv hx

end Portion

end Kpz.Profile.UniformColour.Certificate.Square.Rotation
