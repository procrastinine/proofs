module

public import Kpz.Profile.WaveUniformTruncation
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Analytic shifts of the covariance kernel on two unit circles

Translate both variables of a Fourier coefficient in the direction
of its two signs. Translation invariance on the real torus gives
the change in phase. The identity theorem then allows one imaginary
translation, giving simultaneous exponential decay in both indices.
-/

@[expose] public section

noncomputable section

open Real Set Filter Metric
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

variable {d N T : ℝ}

open MeasureTheory UnitAddTorus

namespace Fourier

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

abbrev Torus := UnitAddTorus (Fin 2)

private lemma integral_analytic {g : ℂ → Torus → ℂ} {R M : ℝ}
    (hc : ∀ z ∈ ball (0:ℂ) R, Continuous (g z))
    (hd : ∀ x, DifferentiableOn ℂ (fun z => g z x) (ball (0:ℂ) R))
    (hb : ∀ z ∈ ball (0:ℂ) R, ∀ x, ‖g z x‖ ≤ M) :
    AnalyticOnNhd ℂ (fun z => ∫ x, g z x) (ball (0:ℂ) R) := by
  refine DifferentiableOn.analyticOnNhd ?_ isOpen_ball
  intro z hz
  have hp := mem_ball.mp hz
  let r := (R - dist z 0) / 3
  have hr : 0 < r := by unfold r; linarith only [hp]
  have hi : ∀ w ∈ ball z r, closedBall w r ⊆ ball (0:ℂ) R := by
    intro w hw t ht
    have h₁ := mem_ball.mp hw
    have h₂ := mem_closedBall.mp ht
    rw [mem_ball]
    unfold r at h₁ h₂
    linarith only [hp,h₁,h₂,dist_triangle t w z,dist_triangle t z 0]
  let dg := fun z x => deriv (fun z => g z x) z
  have H (x) := (hd x).differentiableAt (isOpen_ball.mem_nhds hz)
  have hm : AEStronglyMeasurable (dg z) volume := by
    classical
    let f : ℂ → Torus → ℂ := fun w x =>
      if w ∈ ball 0 R then slope (fun t => g t x) z w else 0
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] z) (f := f) ?_ (.of_forall fun x => ?_)
    · intro w
      apply Continuous.aestronglyMeasurable
      by_cases hw : w ∈ ball (0:ℂ) R
      · simp only [f, hw, ↓reduceIte, slope_def_field]
        exact ((hc w hw).sub (hc z hz)).div_const _
      · simp only [f, hw, ↓reduceIte]
        exact continuous_const
    · refine (H x).hasDerivAt.tendsto_slope.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz)] with w hw
      simp only [f, hw, ↓reduceIte]
  have hmeas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (g w) volume := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hc w hw).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume : Measure Torus), ∀ w ∈ ball z r, ‖dg w x‖ ≤ M/r := by
    refine .of_forall fun x w hw =>
      Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
        ((hd x).mono (closure_ball_subset_closedBall.trans (hi w hw))).diffContOnCl ?_
    exact fun t ht => hb t (hi w hw (sphere_subset_closedBall ht)) x
  have hder : ∀ᵐ x ∂(volume : Measure Torus), ∀ w ∈ ball z r,
      HasDerivAt (fun w => g w x) (dg w x) w := by
    refine .of_forall fun x w hw =>
      ((hd x).differentiableAt (isOpen_ball.mem_nhds (hi w hw (mem_closedBall_self hr.le)))).hasDerivAt
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := dg)
    (ball_mem_nhds z hr) hmeas
    ((hc z hz).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hm hbound (integrable_const _) hder).2.differentiableAt.differentiableWithinAt

private def dir (n : ℤ) : ℝ := if 0 ≤ n then 1 else -1

private lemma dir_abs (n : ℤ) : |dir n| = 1 := by
  unfold dir
  split <;> simp

private lemma dir_mul (n : ℤ) : dir n*n = |(n:ℝ)| := by
  unfold dir
  split
  · rw [one_mul,abs_of_nonneg (by exact_mod_cast ‹0 ≤ n›)]
  · rw [neg_one_mul,abs_of_neg (by exact_mod_cast lt_of_not_ge ‹¬0 ≤ n›)]

private def rotation (n : ℤ) (z : ℂ) (x : UnitAddCircle) :=
  Complex.exp (Complex.I * (dir n : ℂ) * z) * fourier 1 x

private def rotated (n : Fin 2 → ℤ) (z : ℂ) (x : Torus) :=
  (rotation (n 0) z (x 0),rotation (n 1) z (x 1))

private def angle (n : Fin 2 → ℤ) (r : ℝ) : Torus :=
  fun i => ((dir (n i) * r / (2 * π) : ℝ) : UnitAddCircle)

private lemma fourier_coe (m n : ℤ) (r : ℝ) :
    fourier m ((dir n * r / (2*π) : ℝ) : UnitAddCircle) =
      Complex.exp (Complex.I * (dir n:ℂ) * r * m) := by
  rw [fourier_coe_apply]
  push_cast
  congr 1
  have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

private lemma rotation_real (n : ℤ) (x : UnitAddCircle) (r : ℝ) :
    rotation n r x = fourier 1 (((dir n * r / (2*π) : ℝ) : UnitAddCircle) + x) := by
  rw [rotation, fourier_one (x := _ + x),AddCircle.toCircle_add,Circle.coe_mul,← fourier_one,
    fourier_coe,Int.cast_one,mul_one,fourier_one]

private lemma rotated_real (n : Fin 2 → ℤ) (x : Torus) (r : ℝ) :
    rotated n r x = (fourier 1 ((angle n r + x) 0),fourier 1 ((angle n r + x) 1)) := by
  rw [rotated,rotation_real,rotation_real]
  rfl

private lemma monomial (n : Fin 2 → ℤ) (x : Torus) :
    ‖mFourier n x‖ = 1 := by
  simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
    Finset.prod_const_one]

private lemma translated (n : Fin 2 → ℤ) (x y : Torus) :
    mFourier n (x+y) = mFourier n x * mFourier n y := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
    AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]

private def cost (n : Fin 2 → ℤ) := |(n 0:ℝ)| + |(n 1:ℝ)|

private lemma shifted (n : Fin 2 → ℤ) (r : ℝ) :
    mFourier n (angle n r) = Complex.exp (Complex.I * (cost n:ℂ) * r) := by
  simp only [mFourier,angle,ContinuousMap.coe_mk,Fin.prod_univ_two,fourier_coe,
    ← Complex.exp_add,cost,← dir_mul]
  push_cast
  congr 1
  ring

def orbit (x : Torus) : ℂ × ℂ := (fourier 1 (x 0),fourier 1 (x 1))

private lemma orbit_norm (x : UnitAddCircle) : ‖fourier 1 x‖ = 1 := by
  rw [fourier_apply,Circle.norm_coe]

private lemma orbit_surjective {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ x, orbit x = (a,b) := by
  have h {c : ℂ} (hc : ‖c‖ = 1) : ∃ x : UnitAddCircle, fourier 1 x = c := by
    let u : Circle := ⟨c, by change c ∈ sphere (0:ℂ) 1; rwa [mem_sphere,dist_zero_right]⟩
    obtain ⟨x,hx⟩ := (AddCircle.homeomorphCircle (by norm_num : (1:ℝ) ≠ 0)).surjective u
    rw [AddCircle.homeomorphCircle_apply] at hx
    exact ⟨x,by rw [fourier_one,hx]⟩
  obtain ⟨x,hx⟩ := h ha
  obtain ⟨y,hy⟩ := h hb
  exact ⟨![x,y],by unfold orbit; exact Prod.ext hx hy⟩

def sector (N : ℝ) : Set ℂ :=
  {a | a ≠ 0 ∧ |log ‖a‖| < 4096/N}

/-- The logarithmic strip in each variable has width `4096/N`. -/
def tube (N : ℝ) : Set (ℂ × ℂ) := sector N ×ˢ sector N

private lemma rotation_mem {z : ℂ} (hz : z ∈ ball (0:ℂ) (4096/N)) (n : ℤ)
    (x : UnitAddCircle) : rotation n z x ∈ sector N := by
  rw [sector,Set.mem_ofPred_eq]
  have hi : ‖rotation n z x‖ = Real.exp (-(dir n * z.im)) := by
    rw [rotation,norm_mul,orbit_norm,mul_one,Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im]
  constructor
  · exact norm_pos_iff.mp (hi.symm ▸ Real.exp_pos _)
  · rw [hi,Real.log_exp,abs_neg,abs_mul,dir_abs,one_mul]
    exact (Complex.abs_im_le_norm z).trans_lt (by simpa using hz)

private lemma orbit_mem (hn : 0 < N) (x : Torus) : orbit x ∈ tube N := by
  have hh (y : UnitAddCircle) : fourier 1 y ∈ sector N := by
    refine ⟨norm_pos_iff.mp (by rw [orbit_norm]; norm_num),?_⟩
    rw [orbit_norm,Real.log_one,abs_zero]
    positivity
  exact ⟨hh _,hh _⟩

private def deformed (F : ℂ × ℂ → ℂ) (n : Fin 2 → ℤ) (z : ℂ) (x : Torus) :=
  mFourier (-n) x * F (rotated n z x)

private def integral (F : ℂ × ℂ → ℂ) (n : Fin 2 → ℤ) (z : ℂ) :=
  ∫ x, deformed F n z x

private lemma integral_real (F : ℂ × ℂ → ℂ) (n : Fin 2 → ℤ) (r : ℝ) :
    integral F n r = Complex.exp (Complex.I * (cost n:ℂ) * r) * mFourierCoeff (F ∘ orbit) n := by
  rw [← shifted,mFourierCoeff,
    ← integral_add_left_eq_self (μ := (volume : Measure Torus)) _ (angle n r),← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [deformed,rotated_real,translated,smul_eq_mul,← mul_assoc,← mul_assoc,← mFourier_add,
    add_neg_cancel,mFourier_zero,ContinuousMap.one_apply,one_mul]
  rfl

private lemma integral_extension {F : ℂ × ℂ → ℂ} (hN : 0 < N)
    (hd : DifferentiableOn ℂ F (tube N)) (hb : ∀ w ∈ tube N, ‖F w‖ ≤ 2*N^7)
    (n : Fin 2 → ℤ) :
    EqOn (integral F n)
      (fun z => Complex.exp (Complex.I * (cost n:ℂ) * z) * mFourierCoeff (F ∘ orbit) n)
      (ball (0:ℂ) (4096/N)) := by
  have hi : ∀ z ∈ ball (0:ℂ) (4096/N), ∀ x, rotated n z x ∈ tube N :=
    fun _ hz _ => ⟨rotation_mem hz _ _,rotation_mem hz _ _⟩
  have hg : AnalyticOnNhd ℂ (integral F n) (ball (0:ℂ) (4096/N)) := by
    refine integral_analytic (g := deformed F n) (M := 2*N^7) ?_ ?_ ?_
    · intro z hz
      exact (mFourier (-n)).continuous.mul
        (hd.continuousOn.comp_continuous (by unfold rotated rotation; fun_prop) (hi z hz))
    · intro x
      refine (hd.comp (f := fun z => rotated n z x) ?_ (fun _ hz => hi _ hz x)).const_mul _
      unfold rotated rotation
      fun_prop
    · intro z hz x
      rw [deformed,norm_mul,monomial,one_mul]
      exact hb _ (hi z hz x)
  have hh : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  exact hg.eqOn_of_preconnected_of_frequently_eq
    (DifferentiableOn.analyticOnNhd (by fun_prop) isOpen_ball)
    (convex_ball (0:ℂ) (4096/N)).isPreconnected (mem_ball_self (by positivity))
    (hh.frequently (.of_forall (integral_real F n)))

/-- Normalized squared integral on the two circles. -/
def meanSquare (F : ℂ × ℂ → ℂ) := ∫ x, ‖F (orbit x)‖ ^ 2

theorem coefficient {F : ℂ × ℂ → ℂ} (hN : 0 < N)
    (hd : DifferentiableOn ℂ F (tube N)) (hb : ∀ w ∈ tube N, ‖F w‖ ≤ 2*N^7)
    (n : Fin 2 → ℤ) :
    ‖mFourierCoeff (F ∘ orbit) n‖ ≤
      2*N^7 * Real.exp (-(2048/N * (|(n 0:ℝ)| + |(n 1:ℝ)|))) := by
  let z := -Complex.I * (2048/(N:ℂ))
  have hz : z ∈ ball (0:ℂ) (4096/N) := by
    rw [mem_ball,dist_zero_right]
    unfold z
    rw [norm_mul,norm_neg,Complex.norm_I,one_mul,norm_div,Complex.norm_of_nonneg hN.le]
    norm_num
    exact div_lt_div_of_pos_right (by norm_num) hN
  have hh : ‖integral F n z‖ ≤ 2*N^7 := by
    have hh : ∀ᵐ x ∂(volume : Measure Torus), ‖deformed F n z x‖ ≤ 2*N^7 := by
      refine .of_forall fun x => ?_
      rw [deformed,norm_mul,monomial,one_mul]
      exact hb _ ⟨rotation_mem hz _ _,rotation_mem hz _ _⟩
    simpa [integral] using norm_integral_le_of_norm_le_const hh
  have he : Complex.I * (cost n:ℂ) * z = ((2048/N * cost n:ℝ):ℂ) := by
    unfold z
    push_cast
    linear_combination -(2048/(N:ℂ)*(cost n:ℂ)) * Complex.I_sq
  rw [integral_extension hN hd hb n hz] at hh
  dsimp only at hh
  rw [he,norm_mul,Complex.norm_exp,Complex.ofReal_re] at hh
  rw [Real.exp_neg,← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact hh

private def enumerate : (ℤ × ℤ) ≃ (Fin 2 → ℤ) where
  toFun i := ![i.1,i.2]
  invFun n := (n 0,n 1)
  left_inv _ := rfl
  right_inv _ := by ext i; fin_cases i <;> rfl

private lemma parseval (g : C(Torus,ℂ)) :
    HasSum (fun n => ‖mFourierCoeff g n‖^2) (∫ x, ‖g x‖^2) := by
  have hs := hasSum_sq_mFourierCoeff (g.toLp 2 volume ℂ)
  simp only [mFourierCoeff_toLp] at hs
  convert hs using 1
  refine integral_congr_ae ?_
  filter_upwards [g.coeFn_toLp (p := 2) (𝕜 := ℂ) (volume : Measure Torus)] with x hx
  rw [hx]

/-- A bound on the normalized mean square and an analytic annulus
yield a uniform bound on the original pair of circles. -/
theorem uniform {F : ℂ × ℂ → ℂ} (hd : 1 ≤ d) (hN : 16 ≤ N)
    (ha : DifferentiableOn ℂ F (tube N)) (hb : ∀ w ∈ tube N, ‖F w‖ ≤ 2*N^7)
    (h₂ : meanSquare F ≤ (N^34/d^2)^2)
    {a b : ℂ} (ha' : ‖a‖ = 1) (hb' : ‖b‖ = 1) :
    ‖F (a,b)‖ ≤ N^36 * d^(-(199/100:ℝ)) := by
  have hn : 0 < N := by linarith only [hN]
  obtain ⟨x,hx⟩ := orbit_surjective ha' hb'
  let g : C(Torus,ℂ) := ⟨F ∘ orbit,ha.continuousOn.comp_continuous (by unfold orbit; fun_prop)
    (orbit_mem hn)⟩
  have h₁ : Summable (mFourierCoeff g) :=
    enumerate.summable_iff.mp (summable hN fun _ => coefficient hn ha hb _)
  have hp := enumerate.hasSum_iff.mpr (parseval g)
  rw [← hx]
  refine bound hd hN (enumerate.hasSum_iff.mpr
    (hasSum_mFourier_series_apply_of_summable h₁ x)) ?_ ?_
  · intro s
    simp only [Function.comp_apply, norm_smul,monomial,mul_one]
    refine le_trans ?_ h₂
    rw [show meanSquare F = ∫ x, ‖g x‖^2 from rfl,← hp.tsum_eq]
    exact hp.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  · intro i
    simp only [Function.comp_apply,norm_smul,monomial,mul_one]
    exact coefficient hn ha hb (enumerate i)

end Fourier

end Kpz.Profile.UniformColour.Certificate
