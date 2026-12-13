import Kpz.Profile.WaveUniformClockTerms

/-!
# A common resolution for every angle

The energy tolerance is fixed before constructing a line array.
A single mesh makes both clock errors small independently of the
angle and of the number of sites. It also ensures the smallness
conditions for each of the finitely many possible quotient ranks.
-/

noncomputable section

open Real MeasureTheory Set Filter Kpz.Profile.Scatter Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {F : Ω → ℝ × ℝ → ℂ}
  {R b δ ε H x : ℝ} {w : Weights} {J K : List (ℝ × ℝ)}

lemma request_norm (hp : ∀ t, Measurable (D.p t)) (w : Weights) (b H x : ℝ) :
    lpNorm (1-w.combination D b H x) 2 D.ν =
      lpNorm (request D (advance w b H x) - request D (retreat w b H x)) 2 D.ν := by
  let f := request D (advance w b H x)
  let g := request D (retreat w b H x)
  have hf : Measurable f := request_measurable hp _
  have hg : Measurable g := request_measurable hp _
  have he : ∀ᵐ y ∂D.ν, ‖((1:Ω → ℂ)-f/g) y‖ = ‖(f-g) y‖ := by
    filter_upwards with y
    have hu : ‖g y‖ = 1 := request_unit _ y
    have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
    simp only [Pi.sub_apply,Pi.one_apply,Pi.div_apply]
    rw [show 1-f y/g y = (g y-f y)/g y by rw [sub_div,div_self hn],norm_div,hu,div_one,norm_sub_rev]
  rw [← request_ratio D w b H x,← toReal_eLpNorm,← toReal_eLpNorm]
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (measurable_const.sub (hf.div hg)).aestronglyMeasurable
    (hf.sub hg).aestronglyMeasurable he)

lemma resolution (n : ℕ) (hn : 0 < n) (R t z : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ*R ≤ 1/4 ∧ 30*R^3*δ*t ≤ 1 ∧ 8*δ*z ≤ ε ∧
      ∀ u : ℝ, |u| ≤ 3*δ*R → ∀ r : ℕ, r < n → Fine n r u ∧ Fine n r (-u) := by
  obtain ⟨η,hη,hh⟩ := fine_at_origin n hn
  have h (f : ℝ → ℝ) (h : Continuous f) (a : ℝ) (ha : f 0 < a) :
      ∀ᶠ x in 𝓝[>] (0:ℝ), f x < a :=
    eventually_nhdsWithin_of_eventually_nhds (h.continuousAt.eventually (gt_mem_nhds ha))
  have hp : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨δ,hδ,h₁,h₂,h₃,h₄,h₅⟩ := (hp.and ((h id continuous_id 1 zero_lt_one).and
      ((h (fun x => x*R) (by fun_prop) (1/4) (by norm_num)).and
        ((h (fun x => 30*R^3*x*t) (by fun_prop) 1 (by norm_num)).and
          ((h (fun x => 8*x*z) (by fun_prop) ε (by simpa using hε)).and
            (h (fun x => 3*x*R) (by fun_prop) η (by simpa using hη))))))).exists
  exact ⟨δ,hδ,h₁.le,h₂.le,h₃.le,h₄.le,fun u hu => hh u (hu.trans h₅.le)⟩

lemma energy_loss {a z c : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (hz : 0 ≤ z) (hd : |a-z| ≤ δ+δ+(δ+δ)) (he : 8*δ*z ≤ ε) :
    c*z^2 ≤ c*a^2 + ε := by
  have hδ := (abs_nonneg _).trans hd
  have ht : 0 ≤ 8*δ*z := mul_nonneg (by linarith only [hδ]) hz
  have hh : z^2 ≤ a^2 + 8*δ*z := by
    nlinarith only [sq_nonneg (a-z),mul_le_mul_of_nonneg_right (abs_le.mp hd).1 hz]
  refine (mul_le_mul_of_nonneg_left hh hc.1).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl ((mul_le_of_le_one_left ht hc.2).trans he)

variable {n : ℕ} [NeZero n] {Q : SquareMatrix n} {P : Board n} {A B : List RowLabel}

lemma Classical.trace_bound (h : Classical D.ν F Q) (hn : 1 < n) (hf : Regular D.ν F)
    (hq : Q.IsHermitian) (hz : trace Q = 0) (hm : trace (Q*Q) = n)
    (ha : Readings D F n J δ A) (hb : Readings D F n K δ B)
    (hp : Places D.ν F P A B δ)
    (he : 8*δ*lpNorm (request D J - request D K) 2 D.ν ≤ ε) :
    (1-((n:ℝ)^2)⁻¹)*lpNorm (request D J - request D K) 2 D.ν ^ 2 ≤
      (∫ x, work (P.rect.slope x) ∂auxiliaryLaw n (Fin P.count)) / n + ε := by
  obtain ⟨_,hd,hc⟩ := h.compare_clock hn hf hq hz hm P
    (hp.front.trans ha.close) (hp.side.trans hb.close)
  have hh : 1 ≤ (n:ℝ) := by exact_mod_cast hn.le
  have hu : 1-((n:ℝ)^2)⁻¹ ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hh)),sub_le_self _ (by positivity)⟩
  rw [P.rect.slope_energy hn,← hc]
  exact energy_loss hu lpNorm_nonneg hd he

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
