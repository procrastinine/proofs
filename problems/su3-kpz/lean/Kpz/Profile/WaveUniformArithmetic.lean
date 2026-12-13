module

public import Kpz.Profile.WaveUniformComparison

/-!
# Two spatial tests for a calibrated width

All constants in the test are rational. The reference width is moved
slightly above the width that matches the two values at zero. The two
increments at this trial width then differ in opposite directions.
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour

namespace Certificate

def ratio : ℝ := 5011/5000

def first (A : ℝ) := ratio * (7*A/5)

def second (A : ℝ) := ratio * (4*A)

def band : Set ℝ := Icc (1/10000000) 1000000

def margin : ℝ := 101/200000

lemma points {A : ℝ} (ha : 1 ≤ A) (hb : A ≤ 1.245) :
    first A ∈ Icc (0:ℝ) 5 ∧ second A ∈ Icc (0:ℝ) 5 ∧ 7*A/5 ≤ first A := by
  unfold first second ratio
  simp only [Set.mem_Icc]
  constructor
  · constructor <;> linarith only [ha,hb]
  constructor
  · constructor <;> linarith only [ha,hb]
  linarith only [ha]

private lemma tail {x : ℝ} (hx : x ∈ Icc (0:ℝ) 5) :
    1/10000000 * x^2 + 4/1000000 ≤ 1/100000 := by
  nlinarith only [hx.1, hx.2]

theorem increments {A : ℝ} {V W : ℝ → ℝ} (ha : 1 ≤ A) (hb : A ≤ 1.245)
    (h₀ : |V 0 - A| ≤ 1/1000000)
    (h₁ : V (first A) ≤ first A + 0.157275766*A + 1/1000000)
    (h₂ : second A - 1/1000000 ≤ V (second A))
    (h₃ : W 0 = ratio * A)
    (h₄ : first A + 0.159887609*ratio*A ≤ W (first A))
    (h₅ : W (second A) ≤ second A + 0.000144*ratio*A) :
    margin * |first A| + 1/10000000 * first A ^ 2 + 4/1000000 <
      (W (first A) - W 0) - (V (first A) - V 0) ∧
    margin * |second A| + 1/10000000 * second A ^ 2 + 4/1000000 <
      (V (second A) - V 0) - (W (second A) - W 0) := by
  obtain ⟨hx,hy,_⟩ := points ha hb
  have ht := tail hx
  have hu := tail hy
  rw [abs_of_nonneg hx.1,abs_of_nonneg hy.1]
  obtain ⟨he,hf⟩ := abs_le.mp h₀
  constructor
  · unfold margin first ratio at *
    linarith only [ha,he,h₁,h₃,h₄,ht]
  · unfold margin second ratio at *
    linarith only [ha,hf,h₂,h₃,h₅,hu]

end Certificate

end Kpz.Profile.UniformColour
