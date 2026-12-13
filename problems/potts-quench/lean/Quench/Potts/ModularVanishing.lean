module

public import Quench.Potts.ModularMaximum
public import Mathlib.Analysis.Convex.Basic

/-!
# A vanishing principle for holomorphic columns

The weighted norm need only be invariant under translation and
inversion. At a point maximizing the norm, pairing with that fixed
vector gives a scalar holomorphic function to which the maximum
modulus principle applies.
-/

@[expose] public section
noncomputable section

open Filter Topology Complex Finset
namespace Quench.Potts.ModularMaximum

open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate
local notation "∞ᵢ" => (comap Complex.im (atTop : Filter ℝ))

variable {ι : Type*} [Fintype ι] (w : ι → ℝ) (F : ι → ℂ → ℂ) {z u : ℂ}

def size (z : ℂ) := ∑ i, w i * ‖F i z‖^2

def pairing (u z : ℂ) := ∑ i, w i * F i z * conj (F i u)

theorem size_pos (hw : ∀ i, 0 < w i) {j : ι} (hj : F j z ≠ 0) : 0 < size w F z := by
  exact sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
    ⟨j,mem_univ _,mul_pos (hw j) (sq_pos_of_pos (norm_pos_iff.mpr hj))⟩

theorem pairing_self (u : ℂ) : pairing w F u u = ↑(size w F u) := by
  simp only [pairing,size,ofReal_sum,ofReal_mul,ofReal_pow,mul_assoc,mul_conj']

theorem pairing_le (hw : ∀ i, 0 < w i) (h : size w F z ≤ size w F u) :
    ‖pairing w F u z‖ ≤ size w F u := by
  calc
    _ ≤ ∑ i, ‖(w i:ℂ)*F i z*conj (F i u)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (w i*‖F i z‖^2 + w i*‖F i u‖^2)/2 := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul,norm_mul,norm_conj,norm_real,Real.norm_of_nonneg (hw i).le]
      linarith [mul_nonneg (hw i).le (sq_nonneg (‖F i z‖-‖F i u‖))]
    _ ≤ size w F u := by rw [← sum_div,sum_add_distrib]; unfold size at *;linarith

theorem size_continuous (hd : ∀ i z, 0 < z.im → DifferentiableAt ℂ (F i) z) :
    ContinuousOn (size w F) upperHalfPlaneSet := by
  exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
    ((show ContinuousOn (F i) upperHalfPlaneSet from
      fun z hz => (hd i z hz).continuousAt.continuousWithinAt).norm.pow _)

theorem size_decay (hd : ∀ i, Tendsto (F i) ∞ᵢ (𝓝 0)) :
    Tendsto (size w F) ∞ᵢ (𝓝 0) := by
  have h := tendsto_finsetSum (f := fun i z => w i*‖F i z‖^2)
    (a := fun i => w i*‖(0:ℂ)‖^2) univ (fun i _ => ((hd i).norm.pow _).const_mul _)
  simp only [norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,sum_const_zero] at h
  exact h

theorem pairing_decay (hd : ∀ i, Tendsto (F i) ∞ᵢ (𝓝 0)) (u : ℂ) :
    Tendsto (pairing w F u) ∞ᵢ (𝓝 0) := by
  have h := tendsto_finsetSum (f := fun i z => (w i:ℂ)*F i z*conj (F i u))
    (a := fun i => (w i:ℂ)*0*conj (F i u)) univ
    (fun i _ => ((hd i).const_mul _).mul_const _)
  simp only [mul_zero,zero_mul,sum_const_zero] at h
  exact h

theorem vanish (hw : ∀ i, 0 < w i)
    (hT : ∀ z : ℂ, 0 < z.im → size w F (z+1) = size w F z)
    (hS : ∀ z : ℂ, 0 < z.im → size w F (-(1/z)) = size w F z)
    (hd : ∀ i z, 0 < z.im → DifferentiableAt ℂ (F i) z)
    (he : ∀ i, Tendsto (F i) ∞ᵢ (𝓝 0))
    (j : ι) (hz : 0 < z.im) : F j z = 0 := by
  by_contra hj
  have hp := size_pos w F hw hj
  obtain ⟨u,hu,hm⟩ := attain hT hS (size_continuous w F hd) (size_decay w F he) hz hp
  have hu' := hp.trans_le (show size w F z ≤ size w F u from hm hz)
  have hs : ‖pairing w F u u‖ = size w F u := by
    rw [pairing_self,norm_real,Real.norm_of_nonneg hu'.le]
  have ha : IsMaxOn (norm ∘ pairing w F u) upperHalfPlaneSet u := by
    intro y hy
    exact (pairing_le w F hw (hm hy)).trans_eq hs.symm
  have hc : Convex ℝ upperHalfPlaneSet := convex_halfSpace_gt imLm.isLinear 0
  have hg : DifferentiableOn ℂ (pairing w F u) upperHalfPlaneSet := by
    intro y hy
    exact (DifferentiableAt.fun_sum
      (fun i _ => ((hd i y hy).const_mul (w i:ℂ)).mul_const (conj (F i u)))).differentiableWithinAt
  have hh := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn hc.isPreconnected
    isOpen_upperHalfPlaneSet hg hu ha
  have ht := (pairing_decay w F he u).norm
  rw [norm_zero] at ht
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp (ht.eventually (gt_mem_nhds hu')))
  let y := (↑(max R 1):ℂ)*I
  have hy : y.im = max R 1 := by simp [y]
  have h₁ : 0 < y.im := by rw [hy];positivity
  exact (hR _ (le_max_left _ _) y hy).ne ((hh h₁).trans hs)

end Quench.Potts.ModularMaximum
end
