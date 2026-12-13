module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Ring.Periodic

/-!
# Attainment of a modular invariant maximum

Translation places the real part between minus and plus one half.
While the imaginary part is less than one half, inversion then at
least doubles it. This reduction and decay at the cusp put any
positive maximum in a compact subset of the upper half-plane.
-/

@[expose] public section
noncomputable section

open Filter Topology Complex
namespace Quench.Potts.ModularMaximum

open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)

variable {E : ℂ → ℝ} {z : ℂ}

theorem shift (hT : ∀ z : ℂ, 0 < z.im → E (z+1) = E z) (hz : 0 < z.im) :
    ∃ u : ℂ, |u.re| ≤ 1/2 ∧ u.im = z.im ∧ E u = E z := by
  have hp : Function.Periodic (fun x : ℝ => E (z+x)) 1 := by
    intro x
    change E (z+((x+1:ℝ):ℂ)) = E (z+x)
    rw [ofReal_add,ofReal_one,← add_assoc,hT _ (by simpa using hz)]
  refine ⟨z-(round z.re:ℂ),?_,by simp,?_⟩
  · simpa using abs_sub_round z.re
  simpa [sub_eq_add_neg] using hp.sub_int_mul_eq (x := 0) (round z.re)

theorem boost (hr : |z.re| ≤ 1/2) (hz : 0 < z.im) (hi : z.im < 1/2) :
    2*z.im ≤ (-(1/z)).im := by
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  have hs : normSq z ≤ 1/2 := by
    rw [normSq_apply]
    nlinarith [(abs_le.mp hr).1,(abs_le.mp hr).2]
  rw [one_div,neg_im,inv_im,← neg_div,neg_neg,le_div_iff₀ (normSq_pos.mpr hn)]
  linarith [mul_le_mul_of_nonneg_left hs hz.le]

theorem reduce (hT : ∀ z : ℂ, 0 < z.im → E (z+1) = E z)
    (hS : ∀ z : ℂ, 0 < z.im → E (-(1/z)) = E z) (hz : 0 < z.im) :
    ∃ u : ℂ, |u.re| ≤ 1/2 ∧ 1/2 ≤ u.im ∧ E u = E z := by
  obtain ⟨n,hn⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).eventually (gt_mem_nhds hz) |>.exists
  induction n generalizing z with
  | zero =>
    obtain ⟨u,hr,hi,h⟩ := shift hT hz
    rw [pow_zero] at hn
    exact ⟨u,hr,by linarith,h⟩
  | succ n ih =>
    obtain ⟨u,hr,hi,h⟩ := shift hT hz
    rcases le_or_gt (1/2) u.im with ht|ht
    · exact ⟨u,hr,ht,h⟩
    have hu := hz.trans_eq hi.symm
    have hv := boost hr hu ht
    rw [pow_succ] at hn
    obtain ⟨v,hv₁,hv₂,hv₃⟩ := ih (z := -(1/u)) (by linarith) (by linarith)
    exact ⟨v,hv₁,hv₂,hv₃.trans ((hS u hu).trans h)⟩

theorem attain (hT : ∀ z : ℂ, 0 < z.im → E (z+1) = E z)
    (hS : ∀ z : ℂ, 0 < z.im → E (-(1/z)) = E z)
    (hc : ContinuousOn E upperHalfPlaneSet) (hd : Tendsto E (comap im atTop) (𝓝 0))
    (hz : 0 < z.im) (hp : 0 < E z) :
    ∃ u : ℂ, 0 < u.im ∧ IsMaxOn E upperHalfPlaneSet u := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp (hd.eventually (gt_mem_nhds hp)))
  let D := Set.Icc (-(1/2)) (1/2) ×ℂ Set.Icc (1/2) R
  have hD : IsCompact D := isCompact_Icc.reProdIm isCompact_Icc
  have hs : insert z D ⊆ upperHalfPlaneSet := by
    rintro x (rfl|hx)
    · exact hz
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hx.2.1
  obtain ⟨u,hu,hm⟩ := (hD.insert z).exists_isMaxOn (Set.insert_nonempty _ _) (hc.mono hs)
  refine ⟨u,hs hu,?_⟩
  intro x hx
  obtain ⟨v,hr,hi,h⟩ := reduce hT hS hx
  change E x ≤ E u
  rw [← h]
  rcases le_total R v.im with hv|hv
  · exact (hR _ hv v rfl).le.trans (hm (Set.mem_insert _ _))
  exact hm (Set.mem_insert_of_mem _ ⟨abs_le.mp hr,hi,hv⟩)

end Quench.Potts.ModularMaximum
end
