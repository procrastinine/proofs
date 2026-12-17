import Kpz.ThermalState.FusionExtent

/-!
# Forward width control with the physical mass factor
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


def massCost (a : Jet.Plane d) : ℝ := 4 + 2*d + amplitude a

lemma massCost_pos (a : Jet.Plane d) : 0 < massCost a :=
  by unfold massCost;linarith [amplitude_one a,Nat.cast_nonneg (α := ℝ) d]

lemma mass_cost (a : Jet.Plane d) (n : ℕ) :
    |massFactor a n| ≤ massCost a * ((n:ℝ)+1)^2 ∧
    |massFactor a (n+1)| ≤ massCost a * ((n:ℝ)+1)^2 ∧
    |massFactor a (n+1) - massFactor a n| ≤ massCost a * ((n:ℝ)+1) := by
  have ha : 0 ≤ amplitude a := zero_le_one.trans (amplitude_one _)
  have hn : (0:ℝ) ≤ n := by positivity
  have hd : (0:ℝ) ≤ d := by positivity
  have hf : (0:ℝ) ≤ n*d := by positivity
  have hg : 0 ≤ (n:ℝ)*amplitude a := by positivity
  have hh : (0:ℝ) ≤ n^2*d := by positivity
  have ht : 0 ≤ (n:ℝ)^2*amplitude a := by positivity
  unfold massFactor massCost size
  push_cast
  constructor
  · rw [abs_of_nonneg (by positivity)]
    nlinarith
  constructor
  · rw [abs_of_nonneg (by positivity)]
    nlinarith
  · exact abs_le.mpr ⟨by linarith,by linarith⟩

def TailBound (k : ℕ) (f : ScalarField) : Prop :=
  ∃ C L : ℝ, 0 ≤ C ∧ ∀ n z, cone n z → L ≤ extent n z →
    ‖f n z‖ ≤ C * ((n:ℝ)+1)^2 / extent n z ^ k ∧
    ‖f (n+1) z - f n z‖ ≤ C * ((n:ℝ)+1) / extent n z ^ k

lemma TailBound.congr {k : ℕ} {f g : ScalarField} (h : TailBound k f)
    (he : Large fun n z => f n z = g n z) : TailBound k g := by
  obtain ⟨C,L,hC,hL⟩ := h
  obtain ⟨R,hR⟩ := (he.and (he.move 1 0)).on_cone
  refine ⟨C,max L R,hC,fun n z hc hl => ?_⟩
  obtain ⟨he,hf⟩ := hR n z hc (le_trans (le_max_right _ _) hl)
  rw [add_zero] at hf
  rw [←he,←hf]
  exact hL n z hc (le_trans (le_max_left _ _) hl)

lemma Fraction.mass {k : ℕ} {f : ScalarField} (h : Fraction k f) (a : Jet.Plane d) :
    TailBound k (fun n z => (massFactor a n:ℂ)*f n z) := by
  obtain ⟨C,L,hC,hL⟩ := h.uniform
  obtain ⟨D,R,hD,hR⟩ := (h.diff 1 0).uniform
  have hM := massCost_pos a
  refine ⟨massCost a * (C+D),max L R,by positivity,fun n z hc hl => ?_⟩
  have hp := extent_pos n z
  have hf := hL n z hc (le_trans (le_max_left _ _) hl)
  have hg := hR n z hc (le_trans (le_max_right _ _) hl)
  simp only [Pi.sub_apply,translate,add_zero] at hg
  obtain ⟨h₀,h₁,h₂⟩ := mass_cost a n
  constructor
  · rw [le_div_iff₀ (by positivity),norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact (mul_le_mul h₀ hf (by positivity) (by positivity)).trans
      (by rw [mul_right_comm]; gcongr; linarith)
  rw [le_div_iff₀ (by positivity),
    show (massFactor a (n+1):ℂ)*f (n+1) z - massFactor a n*f n z =
      (massFactor a (n+1) - (massFactor a n:ℂ))*f n z +
      massFactor a (n+1)*(f (n+1) z - f n z) by ring]
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)).trans
  rw [add_mul,norm_mul,norm_mul,←Complex.ofReal_sub,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc,mul_assoc]
  have h₃ : ((n:ℝ)+1)*(‖f (n+1) z - f n z‖ * extent n z ^ k) ≤ D := by
    rw [pow_succ,←mul_assoc,mul_comm _ (extent n z)] at hg
    exact (mul_le_mul_of_nonneg_right (extent_width n z) (by positivity)).trans hg
  calc
    _ ≤ massCost a * (n+1) * C +
        massCost a * ((n:ℝ)+1)^2 * (‖f (n+1) z - f n z‖ * extent n z ^ k) := by
      exact add_le_add (mul_le_mul h₂ hf (by positivity) (by positivity))
        (mul_le_mul_of_nonneg_right h₁ (by positivity))
    _ = massCost a * (n+1) * C +
        massCost a * (n+1) * (((n:ℝ)+1)*(‖f (n+1) z - f n z‖ * extent n z ^ k)) := by ring
    _ ≤ massCost a * (n+1) * C + massCost a * (n+1) * D := by gcongr
    _ = _ := by ring

end Kpz.ThermalState.Fusion
