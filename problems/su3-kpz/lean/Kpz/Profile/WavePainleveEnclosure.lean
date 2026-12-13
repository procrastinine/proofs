module

public import Kpz.Profile.WavePainleveComparison
public import Kpz.Profile.WavePainleveGrouped

/-!
# A certified approximation to the Hastings–McLeod solution

Every positive decreasing solution on the real line is within
10⁻⁷⁰ of this explicit spline from −52 through 48.
-/

@[expose] public section

noncomputable section

open Set

namespace Kpz.Profile.Painleve

def curve := spline (-575) nodes

theorem curve_verified : Approximation curve := by
  have hc := spline_correct (us:=nodes) (c:= -575) (by rw [nodes_length];norm_num) nodes_checked
  have h₀ : knot (-575) = -144 := by norm_num [knot]
  rw [h₀] at hc
  unfold curve
  refine ⟨hc.1,?_,?_⟩ <;> rw [hc.2.2] <;> simp [atJet]

theorem uniform_enclosure {q v : ℝ → ℝ} (h : HastingsMcLeod q v)
    ⦃s : ℝ⦄ (hs : s ∈ Icc (-52) 48) : |q s - (curve s).q| ≤ 1/10^70 :=
  curve_verified.enclosure h hs

end Kpz.Profile.Painleve
