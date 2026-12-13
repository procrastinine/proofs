module

public import Quench.Three.Dilation.Branch
public import Quench.Three.Dilation.Smooth
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Uniqueness from conjugate temperatures

An affine complex line through a prescribed pair of temperatures
can be chosen so that its entire real locus consists of conjugate
pairs. The region where both real parts are positive is convex.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Filter Topology Complex
open scoped Real ComplexConjugate

def Along (F : ℂ → ℂ → ℂ) : Prop :=
  ∀ {Z W : ℂ → ℂ} {u}, AnalyticAt ℂ Z u → AnalyticAt ℂ W u →
    0 < (Z u).re → 0 < (W u).re → AnalyticAt ℂ (fun v => F (Z v) (W v)) u

theorem positive_ne {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
  rintro rfl
  simp at hz

theorem positive_analytic {Z : ℂ → ℂ} {u : ℂ} (h : AnalyticAt ℂ Z u)
    (hz : 0 < (Z u).re) :
    ∀ᶠ v in 𝓝 u, AnalyticAt ℂ Z v ∧ 0 < (Z v).re :=
  h.eventually_analyticAt.and
    ((continuous_re.continuousAt.comp h.continuousAt).tendsto.eventually (lt_mem_nhds hz))

theorem positive_log {Z : ℂ → ℂ} {u : ℂ} (h : AnalyticAt ℂ Z u)
    (hz : 0 < (Z u).re) : AnalyticAt ℂ (fun v => log (Z v)) u :=
  h.clog (mem_slitPlane_iff.mpr (.inl hz))

theorem affine_convex (a b : ℂ) : Convex ℝ {v : ℂ | 0 < (a + v*b).re} := by
  intro x hx y hy s t hs ht hst
  have he : a+(s • x+t • y)*b = s • (a+x*b)+t • (a+y*b) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,hst,one_smul]
    simp only [real_smul]
    ring
  change 0 < (a+(s • x+t • y)*b).re
  rw [he,real_smul,real_smul,add_re,re_ofReal_mul,re_ofReal_mul]
  have hx' : 0 < (a+x*b).re := hx
  have hy' : 0 < (a+y*b).re := hy
  rcases eq_or_lt_of_le hs with hs|hs
  · subst s
    simp only [zero_add] at hst
    simpa only [hst,zero_mul,one_mul,zero_add] using hy'
  exact add_pos_of_pos_of_nonneg (mul_pos hs hx') (mul_nonneg ht hy'.le)

theorem ofReal_puncture : Tendsto ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [ofReal_zero] using ((continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ)))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact fun h => ht (ofReal_eq_zero.mp h)

theorem conjugate_identity {F G : ℂ → ℂ → ℂ} (hf : Along F) (hg : Along G)
    (he : ∀ z : ℂ, 0 < z.re → F z (conj z) = G z (conj z))
    {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) : F z w = G z w := by
  let a := (z + conj w)/2
  let b := (z - conj w)/2 * (-I)
  let X (u : ℂ) := a + u*b
  let Y (u : ℂ) := conj a + u*conj b
  have hi : X I = z := by
    unfold X a b
    rw [mul_comm I, mul_assoc,neg_mul,I_mul_I]
    ring
  have hj : Y I = w := by
    simp only [Y,a,b,map_add,map_mul,map_div₀,map_sub,map_neg,conj_I,starRingEnd_self_apply,
      map_ofNat,neg_neg]
    rw [mul_comm I,mul_assoc,I_mul_I]
    ring
  have hc : Convex ℝ ({u | 0 < (X u).re} ∩ {u | 0 < (Y u).re}) :=
    (affine_convex a b).inter (affine_convex _ _)
  have hm : 0 < a.re := by simp [a,add_pos hz hw]
  have h₀ : 0 < (X 0).re ∧ 0 < (Y 0).re := by simpa [X,Y] using hm
  have hi' : 0 < (X I).re ∧ 0 < (Y I).re := by rwa [hi,hj,and_iff_left hw]
  have hX (u : ℂ) : AnalyticAt ℂ X u := by unfold X; fun_prop
  have hY (u : ℂ) : AnalyticAt ℂ Y u := by unfold Y; fun_prop
  have hd {A} (h : Along A) : AnalyticOnNhd ℂ (fun u => A (X u) (Y u))
      ({u | 0 < (X u).re} ∩ {u | 0 < (Y u).re}) :=
    fun u hu => h (hX u) (hY u) hu.1 hu.2
  rw [← hi,← hj]
  refine (hd hf).eqOn_of_preconnected_of_frequently_eq (hd hg) hc.isPreconnected h₀
    (ofReal_puncture.frequently ?_) hi'
  apply Eventually.frequently
  filter_upwards [ofReal_puncture.mono_right nhdsWithin_le_nhds |>.eventually
    (positive_analytic (hX 0) h₀.1)] with t ht
  rw [show Y t = conj (X t) by simp [X,Y]]
  exact he _ ht.2

end Quench.Potts.Three.Magnetic.Dilation
