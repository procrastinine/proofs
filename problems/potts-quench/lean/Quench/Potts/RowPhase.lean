module

public import Quench.Potts.RowScale

/-!
# A logarithm for the normalized transfer with a uniform cubic error
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Interpolation Cubic

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l m B : ℝ}
  {L : RowLine C (finRotate n)} {Ω : Vacuum (finRotate n) C} {P : Bulk l}

/-- The linearized dispersion uses the physical momentum, with the sign
set by the shift removed from two successive rows. -/
def RowLine.leading (L : RowLine C (finRotate n)) (Ω : Vacuum (finRotate n) C)
    (l : ℝ) (z : ℂ) :=
  -(L.gap Ω l : ℂ) * stripSin z - ((L.momentum:ℂ)*Complex.I) * stripCos z

omit [Nonempty C] in
theorem RowLine.leading_centre :
    L.leading Ω l (1/2) = -(L.gap Ω l : ℂ) := by
  rw [RowLine.leading,stripSin,stripCos,show (π:ℂ)*(1/2) = π/2 by ring,
    Complex.sin_pi_div_two,Complex.cos_pi_div_two]
  ring

omit [Nonempty C] in
theorem RowLine.leading_analytic (z : ℂ) : AnalyticAt ℂ (L.leading Ω l) z := by
  apply Differentiable.analyticAt
  unfold RowLine.leading stripSin stripCos
  fun_prop

/-- The logarithm is real at the centre. Its exponential is a ratio of
microscopic eigenvalues on the specified neighbourhood of the closed band. -/
structure Phase (L : RowLine C (finRotate n)) (Ω : Vacuum (finRotate n) C)
    (l m B : ℝ) where
  g : ℂ → ℂ
  range : 0 ≤ B
  analytic : AnalyticOnNhd ℂ g (compact (B+1))
  value : ∀ z ∈ compact (B+1), Complex.exp (g z) = L.pairRow Ω l z
  centre : (g (1/2)).im = 0
  cubic : ∀ z ∈ compact (B+1), ‖g z - L.leading Ω l z‖ ≤ 2 * bound B * m^3

namespace RowLine.LogRow

theorem real_at_centre (R : L.LogRow P (height m)) : (R.g (1/2)).im = 0 := by
  have he := congrArg Complex.im R.real_centre
  simp only [Complex.star_def,Complex.conj_im] at he
  linarith

theorem difference (R : L.LogRow P (height m)) (V : Ω.line.LogRow P (height m))
    (hb : 0 ≤ B) (hm : 0 < m) (hr : m ≤ radius B) {z : ℂ} (hz : z ∈ compact (B+1)) :
    ‖R.g z - V.g z - L.leading Ω l z‖ ≤ 2 * bound B * m^3 := by
  have h₁ := R.cubic hb hm hr hz
  have h₂ := V.cubic hb hm hr hz
  rw [vacuum_momentum] at h₂
  let r := -(L.rate P : ℂ) * stripSin z - (L.momentum*Complex.I) * stripCos z
  let v := -(Ω.line.rate P : ℂ) * stripSin z - (((0:ℝ):ℂ)*Complex.I)*stripCos z
  have he : L.leading Ω l z = r-v := by
    rw [leading,L.gap_eq Ω P]
    unfold r v
    push_cast
    ring
  rw [he,show R.g z - V.g z - (r-v) = (R.g z-r) - (V.g z-v) by ring]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

def relative (R : L.LogRow P (height m)) (V : Ω.line.LogRow P (height m))
    (hb : 0 ≤ B) (hm : 0 < m) (hr : m ≤ radius B) : Phase L Ω l m B where
  g z := R.g z - V.g z
  range := hb
  analytic := by
    intro z hz
    have he := compact_tube (show B+1 < height m by linarith [height_ge hm hr]) hz
    exact (R.analytic _ he).sub (V.analytic _ he)
  value := by
    intro z hz
    have he := compact_tube (show B+1 < height m by linarith [height_ge hm hr]) hz
    rw [Complex.exp_sub,R.value _ he,V.value _ he,L.pairRow_twice Ω P]
  centre := by rw [Complex.sub_im,R.real_at_centre,V.real_at_centre,sub_zero]
  cubic := fun z hz => R.difference V hb hm hr hz

end RowLine.LogRow

/-- Either a small Hamiltonian gap or a row pair close to one suffices.
No lower bound on the other quantity, or on a spectral gap, is assumed. -/
theorem Calibrated.phase (D : Calibrated C P) (L : RowLine C (finRotate n))
    (Ω : Vacuum (finRotate n) C) (hn : 0 < n) (hb : 0 ≤ B) (hm : 1/(n:ℝ) ≤ m)
    (hr : m ≤ radius B) (he : L.gap Ω l ≤ m ∨ 1-L.square Ω l ≤ m) :
    Nonempty (Phase L Ω l m B) := by
  have hp : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hy : 0 < height m := by linarith [height_ge hp hr]
  obtain ⟨R⟩ := (D.window L Ω hn hm he hy (Cubic.scale hp)).log_row
  obtain ⟨V⟩ := (D.window Ω.line Ω hn hm (.inl (by rw [RowLine.gap_self]; exact hp.le))
    hy (Cubic.scale hp)).log_row
  exact ⟨R.relative V hb hp hr⟩

end Quench.Potts
end
