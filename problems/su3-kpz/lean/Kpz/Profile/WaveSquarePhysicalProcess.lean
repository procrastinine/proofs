import Kpz.Profile.WaveSquareCentredEnergy
import Kpz.Profile.WaveSquarePhysicalRegularity
import Kpz.Profile.WaveSegmentEstimates
import Kpz.Profile.WaveSegmentVariance

/-!
# The finite-colour square process

The finite products determine the law and its time derivative.
Resampling one interval bounds the variance of the scalar trace,
which controls the fluctuations of the kernel on the whole circle.
-/

noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Schur Square.Disk Square.Circle

variable (n : ℕ) [NeZero n] {t L : ℝ}

theorem physical_fluctuation (ht : 0 ≤ t) (L : ℝ) :
    Fluctuation (fluctuation n t) (distributionAt n t) (Table.loop 1) t L := by
  have hf := (square n ht).factored
  have hb := (square n ht).local_bound (fun _ => ht)
  obtain ⟨hi,hz,hs⟩ := centered n ht
  refine ⟨hi,hz,hs,fun a => centred hb hf a,?_,angular_variance hb hf (quotient n ht)⟩
  intro a _
  refine ⟨(centred_entire hb hf a).differentiableOn,fun z hζ => ⟨?_,Or.inr ?_⟩⟩
  · filter_upwards [centred_ae hb hf a z,hf] with A hA he
    rw [hA,tracePoint,Table.observation,he.back]
  intro hL hn h₀ h₁ hm he
  have hl : 1 < L := lt_of_lt_of_le (by norm_num) hL
  have hh := Real.log_pos hl
  have hp := zero_lt_one.trans hl
  have ha : |(a:ℂ).im| ≤ thickness L := by
    rw [Complex.ofReal_im,abs_zero]
    unfold thickness
    positivity
  rw [centred_square]
  exact scalar_variance n hL hn h₀ h₁ a (a+z) ha (by simpa using hζ) hm he

variable {K₀ Z J : Op Space}

theorem physical_process
    (hk : ∀ j : ℤ, K₀ (basis j) = if 0 ≤ j then basis j else -(basis j))
    (hz : ∀ j : ℤ, Z (basis j) = basis (j+1))
    (hj : ∀ j : ℤ, J (basis j) = basis (-j-1))
    (L T : ℝ) :
    Circle.Process K₀ Z J n L T (regular n) (kernel n) where
  initial := by rw [regular_start,map_zero]
  analytic _ ht := analytic n ht.1
  formula _ ht := quotient n ht.1
  continuous := regular_continuous n hk T
  derivative _ ht := regular_derivative n hk ht.1
  self _ ht := regular_self n ht.1 hk
  reversal _ ht := regular_reversal n ht.1 hk hj
  slice t ht := by
    refine ⟨Table n,inferInstance,distributionAt n t,inferInstance,Table.loop 1,norm_law n ht.1,
      fun _ _ _ _ => rfl,fun _ => ?_⟩
    exact ⟨physical_inverse n ht.1,physical_reality n ht.1,measurable_direction n t,fluctuation n t,
      physical_fluctuation n ht.1 L,involution n hk ht.1,physical_derivative n hk hz ht.1⟩

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
