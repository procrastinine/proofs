module

public import Squeezing.ProductCostLaw

@[expose] public section

/-!
# A quantitative gap away from the optimal shear

A quadratic lower support for the cost survives the perturbation. It
applies uniformly on every bounded multiple of the square-root time,
even though the pre-collapse formula itself does not hold on this
whole interval.
-/

noncomputable section
namespace Squeezing.ProductCost

open ChainOperators Mixed MixedNoise OAT CubicTime PairNoise
open GraphCost (scale_top scales_top root_scale nonzero compactness cubic_early cubic_grows)
open Filter
open scoped Topology

def curvature (p : ℝ) := Optimal.angle p^2/(3*p^2)
def barrier (p x : ℝ) := Optimal.minimum p + curvature p * (|x| - Optimal.angle p)^2

variable {p x : ℝ}

theorem curvature_pos (hp : 0 < p) : 0 < curvature p := by
  have := Optimal.angle_pos hp
  unfold curvature
  positivity

theorem barrier_min (hp : 0 < p) (x : ℝ) : Optimal.minimum p ≤ barrier p x :=
  le_add_of_nonneg_right (mul_nonneg (curvature_pos hp).le (sq_nonneg _))

theorem coefficient_abs (p x : ℝ) : coefficient p |x| = coefficient p x := by
  rw [coefficient,coefficient,sq_abs,Even.pow_abs (by decide : Even (4:ℕ))]

theorem gap (hp : 0 < p) (hx : x ≠ 0) : barrier p x ≤ coefficient p x := by
  have ha := Optimal.angle_pos hp
  have hu := abs_pos.mpr hx
  have hv : 0 ≤ p^2 * (|x|-Optimal.angle p)^2 *
      (|x|^2*(|x|+Optimal.angle p)^2 + 2*Optimal.angle p^2*(2*|x| *Optimal.angle p+
        Optimal.angle p^2)) := by positivity
  rw [←coefficient_abs,barrier,curvature,coefficient]
  field_simp
  linear_combination 3*hv + 18*|x|^2 * Optimal.minimum_eq hp + 6*Optimal.angle_six hp

variable {n : ℕ → ℕ} {ρ : ∀ k, Op (n k+2)} {s R : ℕ → ℝ}

theorem negligible (hn : Tendsto n atTop atTop) (p : ℝ) {K : ℝ}
    (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 K)) :
    Tendsto (fun k => barrier p (s k/scale (n k))/scale (n k)^2) atTop (𝓝 0) := by
  have hs := ht.div_atTop (Real.tendsto_sqrt_atTop.comp (scale_top hn))
  have ha := (tendsto_const_nhds (x:=Optimal.angle p)).div_atTop (scale_top hn)
  have hm := (tendsto_const_nhds (x:=Optimal.minimum p)).div_atTop (scales_top hn)
  have hu := hm.add (((hs.abs.sub ha).pow 2).const_mul (curvature p))
  simp only [abs_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hu
  apply hu.congr'
  filter_upwards with k
  have := scale_positive (n k)
  rw [Function.comp_apply,div_div,root_scale,mul_assoc,←sq,Real.sq_sqrt this.le,
    barrier,abs_div,abs_div,abs_of_pos this,abs_of_pos (by positivity : 0 < scale (n k)*scale (n k))]
  ring

namespace Sequence

variable (h : Sequence ρ p s R)
include h

/-- Both the true optimum and the regression readout attain the same
cost for any asymptotically cubic choice of time. -/
theorem cubic (hx : x ≠ 0) (ht : Tendsto (fun k => s k/scale (n k)) atTop (𝓝 x)) :
    Tendsto (fun k => scale (n k)^2 * cost (ρ k)) atTop (𝓝 (coefficient p x)) ∧
    Tendsto (fun k => scale (n k)^2 * trialCost (ρ k)) atTop (𝓝 (coefficient p x)) := by
  have hp := h.positive
  have hg := cubic_grows h.size hx ht
  obtain ⟨_,hc,hw⟩ := h.law (cubic_early h.size ht) hg
  have hs : Tendsto (fun k => coefficient p (s k/scale (n k))) atTop (𝓝 (coefficient p x)) :=
    ((tendsto_const_nhds (x:=(1:ℝ))).div ((ht.pow 2).const_mul (p^4)) (by positivity)).add
      ((ht.pow 4).div_const (6*p^2))
  have ha := hs.mul hc
  have hb := hs.mul hw
  rw [mul_one] at ha hb
  constructor
  · apply ha.congr'
    filter_upwards [ProductCost.positive hp hg (n:=n)] with k hk
    rw [←scaled _ hp,mul_assoc,mul_div_cancel₀ _ hk.ne']
  apply hb.congr'
  filter_upwards [ProductCost.positive hp hg (n:=n)] with k hk
  rw [←scaled _ hp,mul_assoc,mul_div_cancel₀ _ hk.ne']

theorem rigidity {K : ℝ}
    (ht : Tendsto (fun k => s k/Real.sqrt (particles (n k))) atTop (𝓝 K))
    (hc : Tendsto (fun k => cost (ρ k)) atTop (𝓝 0)) :
    K = 0 ∧ Tendsto (fun k => s k^2) atTop atTop := by
  by_cases hk : K = 0
  · subst K
    exact ⟨rfl,h.necessary ht hc⟩
  obtain ⟨q,hq,h₁⟩ := h.collapse ht hk
  exact False.elim (hq.ne' (tendsto_nhds_unique h₁ hc))

theorem stability {C q : ℝ} (hb : ∀ᶠ k in atTop, |s k/Real.sqrt (particles (n k))| ≤ C)
    (hq : q < 1) :
    ∀ᶠ k in atTop, q * barrier p (s k/scale (n k)) ≤ scale (n k)^2 * cost (ρ k) := by
  by_contra! hf
  obtain ⟨φ,hφ,hv⟩ := frequently_iff_seq_forall.mp hf
  have hi : ∀ᶠ k in atTop, s (φ k)/Real.sqrt (particles (n (φ k))) ∈ Set.Icc (-C) C :=
    (hφ.eventually hb).mono fun _ hk => abs_le.mp hk
  obtain ⟨K,_,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq' hi.frequently
  have hh := h.comp (hφ.comp hψ.tendsto_atTop)
  have hK : Tendsto (fun k => (s ∘ φ ∘ ψ) k/Real.sqrt (particles ((n ∘ φ ∘ ψ) k)))
      atTop (𝓝 K) := ht
  have hu := (negligible hh.size p hK).const_mul q
  rw [mul_zero] at hu
  have hc : Tendsto (fun k => cost (ρ (φ (ψ k)))) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ hu
    · filter_upwards [hh.centered,hh.signal hK] with k hk hs
      exact (hk.cost_positive hs).le
    filter_upwards with k
    rw [←mul_div_assoc,le_div_iff₀ (sq_pos_of_pos (scale_positive _)),mul_comm]
    exact (hv (ψ k)).le
  obtain ⟨rfl,hg⟩ := hh.rigidity hK hc
  have hr := (hh.law hK hg).2.1
  obtain ⟨k,hrk,hgk,hck,hsk⟩ := ((hr.eventually_const_lt hq).and ((nonzero hg).and
    (hh.centered.and (hh.signal hK)))).exists
  have hz := scale_positive ((n ∘ φ ∘ ψ) k)
  have hd := gap h.positive (div_ne_zero hgk hz.ne')
  rw [←scaled _ h.positive] at hd
  have hp := (Optimal.minimum_pos h.positive).trans_le (barrier_min h.positive
    ((s ∘ φ ∘ ψ) k/scale ((n ∘ φ ∘ ψ) k)))
  have hpos : 0 < benchmark ((n ∘ φ ∘ ψ) k) p ((s ∘ φ ∘ ψ) k) :=
    pos_of_mul_pos_right (hp.trans_le hd) (sq_nonneg _)
  have he := mul_le_mul hrk.le hd hp.le (div_nonneg (hck.cost_positive hsk).le hpos.le)
  rw [mul_comm _ (_ * benchmark _ _ _),mul_assoc,mul_div_cancel₀ _ hpos.ne'] at he
  exact (hv (ψ k)).not_ge he

end Sequence
end Squeezing.ProductCost
