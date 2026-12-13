module

public import Kpz.Profile.WaveUniformDrift

/-!
# Translating and dilating the two points of a cut

Only the image measures of pairs of momenta are needed. They determine
the change in a second norm even though individual phases have infinite
second norm. A separate estimate on a disk controls the distance between
two such phases using a bound on their drift.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate

variable {R H u x b z d : ℝ}

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}

def TwoSites (d H : ℝ) (F : (ℝ → ℝ) → ℝ) : Prop :=
  ∃ (s t p q : ℝ), s ∈ Icc (0:ℝ) H ∧ t ∈ Icc (0:ℝ) H ∧
    |p| ≤ 2/middleStep d ∧ |q| ≤ 2/middleStep d ∧ ∀ f, F f = p*f s - q*f t

def evaluate (D : Cut Ω) (F : (ℝ → ℝ) → ℝ) : Ω → ℂ :=
  fun y => phase (F fun t => D.p t y)

/-- The image law for a simultaneous translation and dilation of
two arguments. The mass factor on the right is the square of the
change of rapidity scale. -/
def ScaleLaw (D : Cut Ω) : Prop :=
  ∀ (a b u : ℝ), 0 < a → 0 < u → u ≤ 1 →
    D.ν.map (fun y => (a^2 * D.p b y, a^2 * D.p (b+a*u) y)) =
      ENNReal.ofReal (a^2) • D.ν.map (fun y => (D.p 0 y, D.p u y))

/-- The four-segment disk estimate. The absolute drift is bounded by
`R² B`. The last term bounds the four centred log quotients from
their individual quadratic variations and the allowed lengths. -/
def DiskLaw (D : Cut Ω) (d : ℝ) : Prop :=
  ∀ H R : ℝ, 0 < H → 0 < R → R*H ≤ 1/100 →
    ∀ F G, TwoSites d H F → TwoSites d H G → ∀ B : ℝ,
    (∀ z : ℝ, |z| ≤ R → |F (kernel R z) - G (kernel R z)| ≤ B) →
      lpNorm (evaluate D F - evaluate D G) 2 D.ν ≤
        4/R * (40*log (2*d) + R^2*B + 16*R*d^(-(1/4:ℝ)))

lemma measurable_eval (hm : ∀ t, Measurable (D.p t)) {F : (ℝ → ℝ) → ℝ}
    (hf : TwoSites d H F) : Measurable (evaluate D F) := by
  obtain ⟨s,t,p,q,_,_,_,_,he⟩ := hf
  unfold evaluate
  simp only [he]
  exact (measurable_const.mul
    (((hm s).const_mul p).sub ((hm t).const_mul q)).complex_ofReal).cexp

lemma pair_sites (hv : 0 < middleStep d) (hv' : middleStep d ≤ u)
    (hu : u ≤ H) (hH : H ≤ 1/10000) (hx : x ∈ Icc (0:ℝ) 5) :
    TwoSites d H (pair x u (H/2)) := by
  have hu' := hv.trans_le hv'
  obtain ⟨ht,ht'⟩ := offset_bounds hx.1 hu'.le
  have ha := dilation_pos hx.1 hu'.le
  have hb := dilation_le hx.1 hu'.le
  refine ⟨H/2+offset x u,H/2-offset x u,dilation x u^2/u,
    dilation x u^2/u+x*dilation x u^2,?_,?_,?_,?_,fun _ => rfl⟩
  · constructor <;> linarith only [ht,ht',hu,hu']
  · constructor <;> linarith only [ht,ht',hu,hu']
  · rw [abs_of_pos (by positivity)]
    exact div_le_div₀ (by norm_num) (by nlinarith only [ha,hb]) hv hv'
  · have h₀ := hx.1
    rw [abs_of_nonneg (by positivity)]
    refine le_trans ?_ (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) hv hv')
    rw [← mul_div_cancel_right₀ (x*dilation x u^2) hu'.ne',← add_div,div_le_div_iff_of_pos_right hu']
    nlinarith only [ha,hb,mul_le_mul hx.2 (hu.trans hH) hu'.le (by norm_num : (0:ℝ) ≤ 5),
      mul_le_of_le_one_right (by positivity : 0 ≤ x*u)
        (show dilation x u^2 ≤ 1 by nlinarith only [ha,hb])]

lemma phase_sub (v w : ℝ) : ‖phase v - phase w‖ = ‖1 - phase (w-v)‖ := by
  have he : phase v - phase w = (1 - phase (w-v)) * phase v := by
    rw [phase,phase,phase,Complex.ofReal_sub,mul_sub,Complex.exp_sub,one_sub_mul,
      div_mul_cancel₀ _ (Complex.exp_ne_zero _)]
  rw [he,norm_mul,show ‖phase v‖ = 1 from Complex.norm_exp_I_mul_ofReal _,mul_one]

lemma transported {a : ℝ} (ha : 0 < a) (hm : ∀ t, Measurable (D.p t))
    (hl : ScaleLaw D) (hf : D.Finite) (b x : ℝ) (hu : 0 < u) (hu' : u ≤ 1) :
    let Y := fun y => (a^2 * D.p b y, a^2 * D.p (b+a*u) y)
    let f := fun s : ℝ × ℝ => phase (x*s.1) - phase ((s.2-s.1)/u)
    MemLp (f ∘ Y) 2 D.ν ∧ lpNorm (f ∘ Y) 2 D.ν = a*D.norm u x := by
  intro Y f
  let X := fun y => (D.p 0 y,D.p u y)
  have hX : Measurable X := (hm 0).prodMk (hm u)
  have hY : Measurable Y := ((hm _).const_mul _).prodMk ((hm _).const_mul _)
  have hM : Measurable f := by unfold f phase; fun_prop
  have hi : MemLp f 2 (D.ν.map X) :=
    (memLp_map_measure_iff hM.aestronglyMeasurable hX.aemeasurable).mpr (hf.2 u hu hu' x)
  have he : D.ν.map Y = ENNReal.ofReal (a^2) • D.ν.map X := hl a b u ha hu hu'
  constructor
  · rw [← memLp_map_measure_iff hM.aestronglyMeasurable hY.aemeasurable,he]
    exact hi.smul_measure ENNReal.ofReal_ne_top
  · change lpNorm (f ∘ Y) 2 D.ν = a*lpNorm (f ∘ X) 2 D.ν
    rw [← toReal_eLpNorm,← toReal_eLpNorm,
      ← eLpNorm_map_measure hM.aestronglyMeasurable hY.aemeasurable,
      ← eLpNorm_map_measure hM.aestronglyMeasurable hX.aemeasurable,he,
      eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)),
      smul_eq_mul, ENNReal.toReal_mul,← ENNReal.toReal_rpow,ENNReal.toReal_ofReal (sq_nonneg a),
      ENNReal.toReal_div,ENNReal.toReal_one,ENNReal.toReal_ofNat,← Real.sqrt_eq_rpow,
      Real.sqrt_sq ha.le]

theorem pair_norm (hm : ∀ t, Measurable (D.p t)) (hl : ScaleLaw D) (hf : D.Finite)
    (hv : 0 < middleStep d) (hv' : middleStep d ≤ u)
    (hu : u ≤ H) (hH : H ≤ 1/10000) (hx : x ∈ Icc (0:ℝ) 5) :
    MemLp (1 - evaluate D (pair x u (H/2))) 2 D.ν ∧
      lpNorm (1 - evaluate D (pair x u (H/2))) 2 D.ν = dilation x u * D.norm u x := by
  have hu' := hv.trans_le hv'
  let a := dilation x u
  let y := H/2 - offset x u
  let X := fun s => (a^2 * D.p y s, a^2 * D.p (y+a*u) s)
  let f := fun p : ℝ × ℝ => phase (x*p.1) - phase ((p.2-p.1)/u)
  have hi : MemLp (f ∘ X) 2 D.ν ∧ lpNorm (f ∘ X) 2 D.ν = a*D.norm u x :=
    transported (dilation_pos hx.1 hu'.le) hm hl hf y x hu' (hu.trans (by linarith only [hH]))
  have hg : AEStronglyMeasurable (1 - evaluate D (pair x u (H/2))) D.ν :=
    (measurable_const.sub (measurable_eval hm (pair_sites hv hv' hu hH hx))).aestronglyMeasurable
  have he : ∀ᵐ s ∂D.ν, ‖(f ∘ X) s‖ = ‖(1 - evaluate D (pair x u (H/2))) s‖ := by
    refine ae_of_all _ fun s => ?_
    simp only [Function.comp_apply,f,X,Pi.sub_apply,Pi.one_apply,evaluate,pair]
    rw [phase_sub,show y+a*u = H/2+offset x u by unfold y offset a; ring]
    unfold y a
    congr 3
    ring
  refine ⟨hi.1.congr_norm hg he,?_⟩
  rw [← hi.2,← toReal_eLpNorm,← toReal_eLpNorm,
    eLpNorm_congr_norm_ae hi.1.aestronglyMeasurable hg he]

theorem adjusted (hm : ∀ t, Measurable (D.p t)) (hl : ScaleLaw D) (hf : D.Finite)
    (hg : DiskLaw D d) (hv : 0 < middleStep d)
    (hu : middleStep d ≤ H) (hH : H ≤ 1/10000) (hx : x ∈ Icc (0:ℝ) 5)
    (hR : 1 ≤ R) (hr : R*H ≤ 1/100) :
    |dilation x (middleStep d) * D.norm (middleStep d) x - dilation x H * D.norm H x| ≤
      4/R * (40*log (2*d) + R^2*(400*(R*(R*H)^2+H)) + 16*R*d^(-(1/4:ℝ))) := by
  obtain ⟨ht,ht'⟩ := pair_norm hm hl hf hv le_rfl hu hH hx
  obtain ⟨hs,hs'⟩ := pair_norm hm hl hf hv hu le_rfl hH hx
  rw [← ht',← hs']
  refine (lp_variation ht hs).trans ?_
  exact hg H R (hv.trans_le hu) (by linarith only [hR]) hr _ _
    (pair_sites hv le_rfl hu hH hx) (pair_sites hv hu le_rfl hH hx) _
    (fun _ hz => drift_difference hR hz hr hx hv hu)

private lemma middle_kernel (hu : 0 < u) (hu' : u ≤ 1/10000) (hz : |z| ≤ 1/2)
    (hx : x ∈ Icc (0:ℝ) 5) :
    |1/u * kernel (1/2) z u - (1/u + x) * kernel (1/2) z 0| ≤ 12 := by
  let Q := 1 - 2*z*u+((1/2)*u)^2
  have hq : |Q-1| ≤ 2*u := by
    obtain ⟨hz₁,hz₂⟩ := abs_le.mp hz
    unfold Q
    have ht := mul_le_mul_of_nonneg_right hu' hu.le
    rw [abs_le]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right hz₁ hu.le,
      mul_le_mul_of_nonneg_right hz₂ hu.le,ht,hu,sq_nonneg u]
  obtain ⟨hq₁,hq₂⟩ := abs_le.mp hq
  have hp : 9/10 ≤ Q := by linarith only [hu',hq₁]
  have hp' : Q ≤ 11/10 := by linarith only [hu',hq₂]
  have hs : 4/5 ≤ Q^2 := by nlinarith only [hp]
  have hb : |1-Q^2| ≤ 5*u := by
    rw [abs_sub_comm,show Q^2-1=(Q-1)*(Q+1) by ring,abs_mul,
      abs_of_nonneg (by linarith only [hp] : 0 ≤ Q+1)]
    linarith only [mul_le_mul hq (add_le_add_left hp' 1) (by linarith only [hp])
      (by positivity : 0 ≤ 2*u),hu]
  have hQ : 0 < Q := by linarith only [hp]
  have he : |(1-Q^2)/(u*Q^2)| ≤ 7 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < u*Q^2),div_le_iff₀ (by positivity)]
    linarith only [hb,mul_le_mul_of_nonneg_left hs hu.le,hu]
  rw [show kernel (1/2) z 0 = 1 by simp [kernel],mul_one,
    show 1/u * kernel (1/2) z u - (1/u+x) = (1-Q^2)/(u*Q^2) - x by
      change 1/u * (1/Q^2) - _ = _
      field_simp
      ring]
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg hx.1]; linarith only [hx.2,he])

theorem middle_norm (hm : ∀ t, Measurable (D.p t)) (hf : D.Finite)
    (hg : DiskLaw D d) (hd : Large d) (hv : middleStep d ≤ 1/10000) (hx : x ∈ Icc (0:ℝ) 5) :
    D.norm (middleStep d) x ≤ 1000*log (2*d) := by
  let v := middleStep d
  have hd₀ := hd.positive
  have hv₀ : 0 < v := by unfold v middleStep; positivity
  let F := fun f : ℝ → ℝ => 1/v * f v - (1/v+x) * f 0
  have hF : TwoSites d v F := by
    refine ⟨v,0,1/v,1/v+x,⟨hv₀.le,le_rfl⟩,⟨le_rfl,hv₀.le⟩,?_,?_,fun _ => rfl⟩
    · rw [abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_right (by norm_num) hv₀.le
    · have hx₀ := hx.1
      rw [abs_of_nonneg (by positivity),le_div_iff₀ hv₀,add_mul,div_mul_cancel₀ _ hv₀.ne']
      linarith only [mul_le_mul hx.2 hv hv₀.le (by norm_num : (0:ℝ) ≤ 5)]
  have hG : TwoSites d v 0 := by
    refine ⟨0,0,0,0,⟨le_rfl,hv₀.le⟩,⟨le_rfl,hv₀.le⟩,?_,?_,?_⟩
    · simpa only [abs_zero] using div_nonneg (by norm_num : (0:ℝ) ≤ 2) hv₀.le
    · simpa only [abs_zero] using div_nonneg (by norm_num : (0:ℝ) ≤ 2) hv₀.le
    · simp
  have he := hg v (1/2) hv₀ (by norm_num) (by change 1/2 * middleStep d ≤ _; linarith only [hv])
    F 0 hF hG 12 (fun z hz => by rw [Pi.zero_apply,sub_zero]; exact middle_kernel hv₀ hv hz hx)
  have ht : ∀ᵐ y ∂D.ν, ‖(D.space x - D.shifted v) y‖ =
      ‖(evaluate D F - evaluate D 0) y‖ := by
    refine ae_of_all _ fun y => ?_
    simp only [Pi.sub_apply,Cut.space,Cut.shifted,Function.comp_apply,Cut.slope,evaluate,F,
      Pi.zero_apply]
    rw [show phase 0 = 1 by simp [phase],phase_sub,norm_sub_rev (1:ℂ)]
    congr 3
    ring
  have hl : 10 ≤ log (2*d) := by
    linarith only [hd.log_bound,Real.log_le_log hd.positive (show d ≤ 2*d by linarith only [hd₀])]
  have hi := hf.2 v hv₀ (hv.trans (by norm_num)) x
  rw [Cut.norm,← toReal_eLpNorm,eLpNorm_congr_norm_ae hi.aestronglyMeasurable
    ((measurable_eval hm hF).sub (measurable_eval hm hG)).aestronglyMeasurable ht,toReal_eLpNorm]
  linarith only [he,hl,Real.rpow_le_one_of_one_le_of_nonpos hd.one (by norm_num : -(1/4:ℝ) ≤ 0)]

end Kpz.Profile.UniformColour.Certificate
