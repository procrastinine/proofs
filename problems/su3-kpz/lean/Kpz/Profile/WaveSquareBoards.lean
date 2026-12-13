import Kpz.Profile.WaveSquareRails
import Kpz.Profile.WaveUniformClockLimit

/-!
# Curvature of a limit of finite rectangles

All labels of the two incoming lists approach the prescribed pair
of rapidities. At a fixed angular radius this gives analytic trace
tests on a common disk. For the identification of the curvature it
suffices that these tests converge along a single subsequence.
-/

noncomputable section

open Filter Set Metric Matrix MeasureTheory Kpz.Profile.Scatter
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square Square.Circle

variable {n : ℕ} [NeZero n] {u x : ℝ} {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}

structure Mesh (n : ℕ) [NeZero n] (u x : ℝ) where
  P : ℕ → Board n
  fits : ∀ j, (P j).Fits 0 1 (Clock.left u x) (Clock.right u x) (1/((j:ℝ)+1))

namespace Mesh

variable (m : Mesh n u x)

lemma small (j : ℕ) (i : Fin (m.P j).count) :
    Small (1/4) ((m.P j).s i) := by
  have hd : 1/((j:ℝ)+1) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  obtain ⟨-,-,-,hL,hM⟩ := m.fits j
  refine ⟨abs_le.mpr ?_,?_⟩
  · rcases List.mem_append.mp ((m.P j).covers i) with hl | hm
    · have hh := abs_le.mp ((hL i hl).trans hd)
      constructor <;> linarith only [hh.1,hh.2]
    have hh := abs_le.mp ((hM i hm).trans hd)
    constructor <;> linarith only [hh.1,hh.2]
  · rw [abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    linarith only [(m.P j).widths i]

def test (j : ℕ) := (m.P j).rect.observation (m.small j)

def covariances (j : ℕ) := (m.P j).rect.covariance

lemma analytic (j : ℕ) : DifferentiableOn ℂ (m.test j) (ball 0 1) :=
  ((m.P j).rect.observation_analytic (m.small j)).differentiableOn

lemma curvature (hn : 1 < n) (j : ℕ) :
    (iteratedDeriv 2 (m.test j) 0).re =
      -((1/4:ℝ)^2 * ((1-((n:ℝ)^2)⁻¹) *
        (Clock.left u x + Clock.right u x - 2 * m.covariances j))) := by
  have he := (m.P j).rect.observation_curvature (m.small j) hn (by norm_num)
  rw [(m.fits j).1,(m.fits j).2.1] at he
  exact he

lemma readout {φ : ℕ → ℕ} {g : ℂ × ℂ → ℂ} (hn : 1 < n) (hu : Square.Geometry u x)
    (hg : DifferentiableOn ℂ g nonzero)
    (hd : Tendsto m.covariances atTop
      (𝓝 (Clock.covariance D (Clock.left u x) (Clock.right u x))))
    (hp : Tendsto φ atTop atTop)
    (hc : TendstoLocallyUniformlyOn (m.test ∘ φ) (anchor (Square.scale u x) (1/4) g)
      atTop (ball 0 1)) :
    (1-((n:ℝ)^2)⁻¹) * Clock.rectangle D u x = Square.Circle.value u x g := by
  let E j := (1-((n:ℝ)^2)⁻¹) *
    (Clock.left u x + Clock.right u x - 2 * m.covariances (φ j))
  have hs : Tendsto E atTop (𝓝 ((1-((n:ℝ)^2)⁻¹) * (Clock.left u x + Clock.right u x -
      2 * Clock.covariance D (Clock.left u x) (Clock.right u x)))) :=
    (tendsto_const_nhds.sub ((hd.comp hp).const_mul 2)).const_mul _
  have hh := anchor_limit hu hg (by norm_num : (0:ℝ)<1/4)
    (.of_forall (fun j => m.analytic (φ j))) hc (.of_forall fun j => m.curvature hn (φ j)) hs
  rw [← hh,Clock.rectangle]
  ring

end Mesh

def Available (D : Cut Ω) (n : ℕ) [NeZero n] : Prop :=
  ∀ {u x : ℝ}, Square.Geometry u x →
    ∃ m : Mesh n u x, Tendsto m.covariances atTop
      (𝓝 (Clock.covariance D (Clock.left u x) (Clock.right u x)))

theorem Classical.available {F : Ω → ℝ × ℝ → ℂ} {Q : SquareMatrix n}
    (h : Classical D.ν F Q) (hn : 1 < n) (hf : Regular D.ν F)
    (hq : Q.IsHermitian) (hz : trace Q = 0) (hm : trace (Q*Q) = n)
    (ho : Origin D F n) (hr : Stationary D F) (hp : ∀ b, Measurable (D.p b))
    (hs : ScaleLaw D) (hc : Clock.UnitCost D) : Available D n := by
  intro u x hu
  obtain ⟨P,hP,hc⟩ := h.clock hn hf hq hz hm ho hr hp hs hc
    (hu.lengths.1.trans_le hu.lengths.2).le hu.lengths.1.le
  exact ⟨⟨P,hP⟩,hc⟩

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
