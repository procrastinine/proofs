import Kpz.ModeExclusion.FejerNode

/-!
# A short-arc estimate forces decay of the response

The square root of the spatial length is chosen to be √p. Translating
by one half period has a vanishing cost on this scale. The packet values
at the two ends approximate opposite signs of the response.
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology Kpz.Transport
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

namespace Kpz.Profile.Gauge.Rectangular

variable {P R L h x y : ℝ} {j : ℕ}


open Matrix
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

lemma half_period (h : ShortArc G) (hc : Continuous (response G))
    (hb : ∀ p, |response G p| ≤ 1) (he : Function.Even (response G)) :
    Tendsto (fun p => average (response G) p p (spacing p)-average (response G) p p 0)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hw⟩ := average_arc h hc hb he
  have hl := (tendsto_rpow_neg_atTop (show (0:ℝ) < 1/2 by norm_num)).const_mul C
  rw [mul_zero] at hl
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hl
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp' := zero_lt_one.trans_le hp
  have ha := hw p (√p) (spacing p) (Real.one_le_sqrt.mpr hp)
    ⟨(spacing_pos hp).le,spacing_one hp⟩
  rw [Real.sq_sqrt hp'.le] at ha
  refine ha.trans ((mul_le_mul_of_nonneg_left (spacing_le hp) (by positivity)).trans_eq ?_)
  rw [show -(1/2:ℝ) = 1/2-1 by norm_num,Real.rpow_sub_one hp'.ne',
    Real.sqrt_eq_rpow,div_eq_mul_inv (p ^ (1/2:ℝ)),mul_assoc]

end Kpz.Profile.Gauge.Rectangular

namespace Kpz.Profile.Gauge
open Rectangular Matrix
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} {G : ℝ → ℝ}

theorem ShortArc.vanishes (h : ShortArc G) (hg : StrongLimit q G)
    (hd : 2 ≤ d) (hq : qᴴ = q) (h₀ : q ≠ 0) (ht : trace q = 0) :
    Tendsto (response G) atTop (𝓝 0) := by
  have ha := half_period h hg.response_continuous (hg.response_bounds hd hq h₀ ht)
    (hg.response_even hd hq h₀ ht)
  have hm := average_node hg hd hq h₀ ht (show (1:ℕ) ≤ 1 by exact le_rfl)
  have hp := average_node hg hd hq h₀ ht (show (0:ℕ) ≤ 1 by decide)
  simp only [Nat.cast_zero,Nat.cast_one,zero_mul,one_mul,pow_one,pow_zero,neg_mul] at hm hp
  have he := ((hm.sub hp).sub ha).div_const 2
  rw [sub_zero,sub_zero,zero_div] at he
  exact he.congr (fun p => by ring)

end Kpz.Profile.Gauge
