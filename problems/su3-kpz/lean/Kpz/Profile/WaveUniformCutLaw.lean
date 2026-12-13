import Kpz.Profile.WaveUniformResolution

/-!
# The angular law from finite line exchanges

We approximate the positive and negative translations separately,
using a common bound on all line widths. After making the rapidities
distinct the two lists form a single rectangle. Its derivative gives
the required lower bound for the phase energy, and its two orders
give the angular factorization at every point of the semicircle.
-/

noncomputable section

open Matrix Real MeasureTheory Set Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {F : Ω → ℝ × ℝ → ℂ}
  {n : ℕ} [NeZero n] {Q : SquareMatrix n} {P : Board n}
  {δ R H b x : ℝ} {w : Weights} {A B : List RowLabel}

private lemma budget {a b t u p q e f : ℝ} (ha : |a-t| ≤ p) (hb : |b-u| ≤ q)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hp : p+q ≤ 1)
    (he : t+u = e) (hf : t-u = f) :
    |a-b| ≤ |f|+1 ∧ 10*a ≤ 10*(1+e) ∧ 10*b ≤ 10*(1+e) := by
  have h₁ := (abs_nonneg _).trans ha
  have h₂ := (abs_nonneg _).trans hb
  have h₃ := (abs_sub _ _).trans (add_le_add ha hb)
  have h₄ : |a-b-(t-u)| ≤ 1 := by rw [sub_sub_sub_comm]; exact h₃.trans hp
  rw [hf] at h₄
  have h₅ := abs_sub_abs_le_abs_sub (a-b) f
  exact ⟨by linarith only [h₄,h₅],by linarith only [(abs_le.mp ha).2,h₂,he,hu,hp],
    by linarith only [(abs_le.mp hb).2,h₁,he,ht,hp]⟩

theorem Places.factor (h : Places D.ν F P A B δ)
    (ha : Readings D F n (advance w b H x) δ A)
    (hb : Readings D F n (retreat w b H x) δ B)
    (hg : Geometry R H x) (hw : w.valid)
    (hh : 30*R^3*δ*(total (advance w b H x)+total (retreat w b H x)) ≤ 1)
    (hf : ∀ u : ℝ, |u| ≤ 3*δ*R → ∀ r : ℕ, r < n → Fine n r u ∧ Fine n r (-u))
    (hs : ∀ i, Small R (translate P.s b i)) (θ : ℝ)
    (hm : w.count R H x θ ≤ (n:ℝ)/100) :
    ∃ a : ℝ, |a| ≤ |w.offset R H x θ| + 1 ∧
      Factored (auxiliaryLaw n (Fin P.count))
        (fun ξ => P.rect.angular b hs ξ (Arc.arc θ)) (w.count R H x θ) a := by
  obtain ⟨hj,hk⟩ := confined hg hw b
  have ht := h.aligned ha hb hj hk
  have h₁ := h.front_clock ht hg.radius ha hs θ
  have h₂ := h.side_clock ht hg.radius hb hs θ
  have h₃ := measured_nonneg (fun i hi => (hj i hi).1) b R θ
  have h₄ := measured_nonneg (fun i hi => (hk i hi).1) b R θ
  have h₅ := clocks hg hw b θ
  rw [mul_add] at hh
  obtain ⟨he,hL,hM⟩ := budget h₁ h₂ h₃ h₄ hh h₅.1 h₅.2
  let t := ⌈10*(1+w.energy R H x θ)⌉₊
  have h₀ : (1:ℝ) ≤ t := (hg.count θ hw).1
  have hm' : 0 < t := by exact_mod_cast h₀
  rw [← mul_sub] at he
  refine ⟨_,he,P.rect.factored b hs hg.radius (Arc.arc_norm θ).le hm' hm ?_
    (hL.trans (Nat.le_ceil _)) (hM.trans (Nat.le_ceil _))⟩
  intro i r hr
  have hh := argument_bound hg.radius (hs i)
    (show ‖-Arc.arc θ‖ = 1 by rw [norm_neg,Arc.arc_norm])
  exact hf _ (hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (ht i).1 (by norm_num : (0:ℝ) ≤ 3)) hg.radius.le)) r hr

/-- The angular cut law needs neither a stochastic matrix process
nor any hypothesis on the growth of its singular values. -/
theorem Classical.cutLaw (h : Classical D.ν F Q) (hn : 1 < n) (hf : Regular D.ν F)
    (hq : Q.IsHermitian) (hz : trace Q = 0) (hm : trace (Q*Q) = n)
    (ho : Origin D F n) (hs : Stationary D F) (hp : ∀ b, Measurable (D.p b)) :
    CutLaw D n := by
  intro H R b x hg _ w hw hmax ε hε
  let J := advance w b H x
  let K := retreat w b H x
  obtain ⟨δ,hd,hu,hr,ht,he,hi⟩ := resolution n (NeZero.pos _) R (total J + total K)
    (lpNorm (request D J - request D K) 2 D.ν) hε
  obtain ⟨hj,hk⟩ := confined hg hw b
  obtain ⟨A,hA⟩ := ho.readings hs hp hf J (fun i hi => (hj _ hi).1) hd
  obtain ⟨B,hB⟩ := ho.readings hs hp hf K (fun i hi => (hk _ hi).1) hd
  have hu' : ∀ i ∈ A++B, i.r ≤ 1 := by
    intro i hi
    rcases List.mem_append.mp hi with hi|hi
    · exact (hA.narrow i hi).1.trans hu
    exact (hB.narrow i hi).1.trans hu
  obtain ⟨P,⟨hl⟩⟩ := hf.places n A B hu' hd
  have ha := hl.aligned hA hB hj hk
  have hdisk := hl.small ha hg.radius hr
  refine ⟨Auxiliary n (Fin P.count),inferInstance,⟨auxiliaryLaw n (Fin P.count),inferInstance⟩,
    P.rect.slope,P.rect.angular b hdisk,P.rect.analytic b hdisk,?_,?_⟩
  · rw [request_norm hp]
    exact h.trace_bound hn hf hq hz hm hA hB hl he
  exact fun θ hθ => hl.factor hA hB hg hw ht hi hdisk θ (hmax θ hθ)

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
