import Kpz.Headline.TraceMomentumPrice
import Kpz.Headline.TraceSliceControl

/-!
# Comparing translated windows by their real phases

The two finite lists may have a common additional factor. Its attenuation
does not contribute to the cost of the comparison, since the complex
modulus of the common factor is at most one.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Comparison

open Kpz.Profile.Cut.JointRows

open Correlation Kpz.Transport

variable {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {e K M N : ℝ} {C : Cutoff}

omit [NeZero d] [NeZero (d-1)] in
private lemma comparison_scale (hd : 10^250 ≤ d) (he : 0 < e) (he' : e ≤ 1) (hd' : e ≤ 1/(16*(d:ℝ)))
    (hn : (2*d/e)^80000 ≤ N) (hM : 1 ≤ M) (hm : M ≤ 1/e) :
    M ≤ N ∧ 1/N ≤ e^16 ∧ 20*(2*d/e)^6*M*e^16 ≤ 1 := by
  have hb := base hd he he'
  have h₀ : 20 ≤ 2*d/e := by rw [le_div_iff₀ he]; linarith [large hd]
  have h₁ : M ≤ 2*d/e :=
    hm.trans (div_le_div_of_nonneg_right (by linarith [one hd]) he.le)
  refine ⟨h₁.trans ((le_self_pow₀ hb (by decide : 80000 ≠ 0)).trans hn),?_⟩
  have := zero_le_one.trans hM
  have h₂ : 0 < (d:ℝ) := zero_lt_one.trans_le (one hd)
  constructor
  · have ha : 1/e ≤ 2*d/e :=
      div_le_div_of_nonneg_right (by linarith [one hd]) he.le
    have hb' : 1/e^16 ≤ N := by
      rw [←one_pow 16,← div_pow]
      exact (pow_le_pow_left₀ (by positivity) ha 16).trans
        ((pow_le_pow_right₀ hb (by decide : 16 ≤ 80000)).trans hn)
    have hc := le_trans hM (h₁.trans ((le_self_pow₀ hb (by decide : 80000 ≠ 0)).trans hn))
    rw [one_div_le (by linarith : 0 < N) (by positivity)]
    exact hb'
  rw [le_div_iff₀ (by positivity)] at hd'
  calc
    _ ≤ (2*d/e)*(2*d/e)^6*(2*d/e)*e^16 := by gcongr
    _ = (2*d*e)^8 := by field_simp
    _ ≤ _ := pow_le_one₀ (by positivity) (by linarith)

omit [NeZero d] [NeZero (d-1)] in
private lemma Estimate.compare {a b : Ω → ℂ} {f g r : ℝ × Y → ℂ}
    {v w z : ℝ × Y → ℝ} {P₁ P₂ P₃ : ℝ}
    (hd : 10^250 ≤ d) (he : 0 < e) (he' : e ≤ 1) (hd' : e ≤ 1/(16*(d:ℝ))) (hn : (2*d/e)^80000 ≤ N)
    (hM : 1 ≤ M) (hm : M ≤ 1/e) (hK : 0 ≤ K) (hp : 0 ≤ P₁) (hq : 0 ≤ P₂)
    (hf : FibreControl κ N (4*(2*d/e)^6) P₁ f v)
    (hg : FibreControl κ N (4*(2*d/e)^6) P₂ g w)
    (hr : FibreControl κ N ((2*d/e)^6) P₃ r z)
    (hφ : PhaseBound κ N M K v w (e^16))
    (ha : Estimate D κ N e a (f*r)) (hb : Estimate D κ N e b (g*r)) :
    |total D.ν a - total D.ν b| ≤ 2*e^2+6/M+2*M*(K+P₁+P₂) := by
  obtain ⟨hm',hδ,hn'⟩ := comparison_scale hd he he' hd' hn hM hm
  have h := FibreControl.compare hM hm' hK (by positivity) hδ hn' hp hq hf hg hr hφ ha.right hb.right
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha.error,abs_le.mp hb.error,abs_le.mp h]

namespace Slice

variable (s : Slice e)

lemma fibre (hd : 10^250 ≤ d) (he : 0 < e) (hn : (2*d/e)^80000 ≤ N)
    (hc : Regular C d) (hC : Derivatives C) (hJ : ∀ᵐ k ∂brillouin, J.Good k) :
    FibreControl κ N ((2*d/e)^6) (s.penalty d)
      (s.quantum J (uniform_bound (large hd) hc) N) (s.readout J C N) := by
  refine ⟨s.measurable_quantum J (s.window hd he hn hc),?_⟩
  filter_upwards [hJ] with k hk
  exact s.control hd he hn hc hC hk

variable [SFinite D.ν] (J : JointRows hS q Q κ) (hf : Version D F G)
  (hc : Regular C d) (hC : Derivatives C) (hd : 10^250 ≤ d) (he : 0 < e)
  (hn : (2*d/e)^80000 ≤ N) (hd' : e ≤ 1/(16*(d:ℝ))) (hi : Isometry D G Q) (hJ : ∀ᵐ k ∂brillouin, J.Good k)
  (hM : 1 ≤ M) (hm : M ≤ 1/e) (hK : 0 ≤ K)

include hf hc hC hd he hn hd' hi hJ hM hm hK

theorem compare (u : Slice e)
    (hφ : PhaseBound κ N M K (s.readout J C N) (u.readout J C N) (e^16)) :
    |total D.ν (s.classical C G) -
      total D.ν (u.classical C G)| ≤
      2*e^2+6/M+2*M*(K+s.penalty d+u.penalty d) := by
  have hw : (2*d/e)^6 ≤ 4*(2*d/e)^6 := by linarith [show 0 ≤ (2*d/e)^6 by positivity]
  exact Estimate.compare hd he (by linarith [s.lower,s.upper]) hd' hn hM hm hK
    (s.penalty_nonneg d) (u.penalty_nonneg d)
    ((s.fibre hd he hn hc hC hJ).widen hw)
    ((u.fibre hd he hn hc hC hJ).widen hw)
    (FibreControl.blank κ N (by positivity)) hφ
    (by simpa only [mul_one] using s.single J hf hc hd he hn hi)
    (by simpa only [mul_one] using u.single J hf hc hd he hn hi)

theorem with_other (u r : Slice e)
    (hφ : PhaseBound κ N M K (s.readout J C N) (u.readout J C N) (e^16)) :
    |total D.ν (s.classical C G * r.classical C G) -
      total D.ν (u.classical C G * r.classical C G)| ≤
      2*e^2+6/M+2*M*(K+s.penalty d+u.penalty d) := by
  have hw : (2*d/e)^6 ≤ 4*(2*d/e)^6 := by linarith [show 0 ≤ (2*d/e)^6 by positivity]
  exact Estimate.compare hd he (by linarith [s.lower,s.upper]) hd' hn hM hm hK
    (s.penalty_nonneg d) (u.penalty_nonneg d)
    ((s.fibre hd he hn hc hC hJ).widen hw)
    ((u.fibre hd he hn hc hC hJ).widen hw)
    (r.fibre hd he hn hc hC hJ) hφ
    (s.pair J hf hc hd he hn hi r)
    (u.pair J hf hc hd he hn hi r)

theorem two_compare (t u : Slice e)
    (hφ : PhaseBound κ N M K (s.readout J C N + t.readout J C N) (u.readout J C N) (e^16)) :
    |total D.ν (s.classical C G * t.classical C G) -
      total D.ν (u.classical C G)| ≤
      2*e^2+6/M+2*M*(K+(s.penalty d + t.penalty d)+u.penalty d) := by
  have hw : (2*d/e)^6 ≤ 4*(2*d/e)^6 := by linarith [show 0 ≤ (2*d/e)^6 by positivity]
  exact Estimate.compare hd he (by linarith [s.lower,s.upper]) hd' hn hM hm hK
    (add_nonneg (s.penalty_nonneg d) (t.penalty_nonneg d)) (u.penalty_nonneg d)
    ((s.fibre hd he hn hc hC hJ).pair (t.fibre hd he hn hc hC hJ))
    ((u.fibre hd he hn hc hC hJ).widen hw)
    (FibreControl.blank κ N (by positivity)) hφ
    (by simpa only [mul_one] using s.pair J hf hc hd he hn hi t)
    (by simpa only [mul_one] using u.single J hf hc hd he hn hi)

theorem two_with_other (t u r : Slice e)
    (hφ : PhaseBound κ N M K (s.readout J C N + t.readout J C N) (u.readout J C N) (e^16)) :
    |total D.ν (s.classical C G * t.classical C G * r.classical C G) -
      total D.ν (u.classical C G * r.classical C G)| ≤
      2*e^2+6/M+2*M*(K+(s.penalty d + t.penalty d)+u.penalty d) := by
  have hw : (2*d/e)^6 ≤ 4*(2*d/e)^6 := by linarith [show 0 ≤ (2*d/e)^6 by positivity]
  exact Estimate.compare hd he (by linarith [s.lower,s.upper]) hd' hn hM hm hK
    (add_nonneg (s.penalty_nonneg d) (t.penalty_nonneg d)) (u.penalty_nonneg d)
    ((s.fibre hd he hn hc hC hJ).pair (t.fibre hd he hn hc hC hJ))
    ((u.fibre hd he hn hc hC hJ).widen hw)
    (r.fibre hd he hn hc hC hJ) hφ
    (s.triple J hf hc hd he hn hi t r)
    (u.pair J hf hc hd he hn hi r)

end Slice
end Comparison
end Kpz.Headline.Static
