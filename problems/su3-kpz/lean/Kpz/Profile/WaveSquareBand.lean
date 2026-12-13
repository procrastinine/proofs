module

public import Kpz.Profile.WaveSquareRegularPart
public import Mathlib.Analysis.Complex.Schwarz

/-!
# A uniform estimate on the regular part

The Schwarz lemma bounds a divided difference near the diagonal using
the same annulus that controls the quotient away from the diagonal.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace Kpz.Profile.UniformColour.Certificate.Square.Circle

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

def band : Set (ℂ × ℂ) := {p | ‖p.1‖ = 1 ∧ 1/2 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 3/2}

lemma band_subset : band ⊆ nonzero := by
  intro p hp
  obtain ⟨ha,hb,_⟩ := hp
  exact ⟨norm_pos_iff.mp (by rw [ha]; norm_num),norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hb)⟩

lemma dslope_near {f : ℂ → ℂ} {C : ℝ} {a b : ℂ}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hd : ∀ z, z ≠ 0 → DifferentiableAt ℂ f z)
    (hc : ∀ z, 1/2 ≤ ‖z‖ → ‖z‖ ≤ 3/2 → ‖f z‖ ≤ C) :
    ‖dslope f a b‖ ≤ 4*C := by
  have h₁ := hc a (by rw [ha]; norm_num) (by rw [ha]; norm_num)
  have h₂ := hc b (by rw [hb]; norm_num) (by rw [hb]; norm_num)
  have h₀ := (norm_nonneg _).trans h₁
  by_cases hp : b ∈ ball a (1/2)
  · have hy (z : ℂ) (hz : z ∈ ball a (1/2)) :
        1/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 3/2 ∧ z ≠ 0 := by
      have ht := mem_ball.mp hz
      have hle : 1/2 ≤ ‖z‖ := by linarith [norm_sub_norm_le a z,dist_eq_norm a z,dist_comm a z]
      exact ⟨hle,by linarith [norm_sub_norm_le z a,dist_eq_norm z a],
        norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hle)⟩
    have hh : DifferentiableOn ℂ f (ball a (1/2)) :=
      fun z hz => (hd z (hy z hz).2.2).differentiableWithinAt
    have hu : MapsTo f (ball a (1/2)) (closedBall (f a) (2*C)) := by
      intro z hz
      rw [mem_closedBall,dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [hc z (hy z hz).1 (hy z hz).2.1])
    exact (Complex.norm_dslope_le_div_of_mapsTo_ball hh hu hp).trans_eq (by ring)
  rw [mem_ball,dist_eq_norm,not_lt] at hp
  apply le_of_mul_le_mul_left _ (show 0 < ‖b-a‖ by linarith)
  rw [← norm_mul,← smul_eq_mul,sub_smul_dslope]
  exact (norm_sub_le _ _).trans (by nlinarith)

lemma correction_bound {g : ℂ × ℂ → ℂ} {C : ℝ} (h : DifferentiableOn ℂ g nonzero)
    (hb : ∀ p ∈ band, ‖g p‖ ≤ C) : ‖correction h‖ ≤ 8*C := by
  rw [ContinuousMap.norm_le_of_nonempty]
  rintro ⟨x,y⟩
  simp only [correction,ContinuousMap.coe_mk,norm_mul,Complex.norm_ofNat,active_norm,mul_one]
  have hd (z : ℂ) (hz : z ≠ 0) :
      DifferentiableAt ℂ (fun w => g (mode 1 x,w)) z :=
    (h.differentiableAt (punctured.mem_nhds
      (show (mode 1 x,z) ∈ nonzero from ⟨active _ _,hz⟩))).comp z
        ((differentiableAt_const _).prodMk differentiableAt_id)
  have he := dslope_near (active_norm 1 x) (active_norm 1 y) hd
    (fun z h₁ h₂ => hb _ ⟨active_norm 1 x,h₁,h₂⟩)
  linarith

end Kpz.Profile.UniformColour.Certificate.Square.Circle
