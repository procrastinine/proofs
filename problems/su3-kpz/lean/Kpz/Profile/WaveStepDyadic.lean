module

public import Kpz.Profile.WaveStepBand

/-!
# Convergence of steps from an estimate in frequency

Truncating a square-integrable transform gives a sequence of bounded
frequency bands. The sum of their Lʳ estimates converges geometrically
for every finite r at least two.
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory FourierTransform SchwartzMap
open scoped Topology ENNReal ContDiff

namespace Kpz.Profile.Step

variable {B L r : ℝ}

def trunc (u : Signal) (L : ℝ) : Signal :=
  ((Lp.memLp u).indicator (measurableSet_Icc (a := -L) (b := L)).nullMeasurableSet).toLp _

lemma trunc_ae (u : Signal) (L : ℝ) :
    ⇑(trunc u L) =ᵐ[volume] (Icc (-L) L).indicator (⇑u) :=
  MemLp.coeFn_toLp _

lemma trunc_tendsto (u : Signal) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    Tendsto (fun n => trunc u (R n)) atTop (𝓝 u) := by
  let f (n : ℕ) := (Icc (-R n) (R n)).indicator (⇑u) - ⇑u
  have he (n : ℕ) : ⇑(trunc u (R n) - u) =ᵐ[volume] f n := by
    filter_upwards [Lp.coeFn_sub (trunc u (R n)) u,trunc_ae u (R n)] with x hx hy
    simp only [hx,Pi.sub_apply,hy,f]
  have hm (n : ℕ) : AEStronglyMeasurable (f n) volume :=
    (Lp.memLp (trunc u (R n) - u)).aestronglyMeasurable.congr (he n)
  have h := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (F := fun n x => ‖f n x‖^2) (fun x => ‖u x‖^2)
    (fun n => by fun_prop) (square_integrable u)
  have hlim : Tendsto (fun n => ‖trunc u (R n) - u‖^2) atTop (𝓝 0) := by
    simp_rw [fun n => norm_square_of_ae (he n)]
    rw [← integral_zero ℝ ℝ (μ := volume)]
    apply h
    · intro n
      filter_upwards with x
      by_cases hx : x ∈ Icc (-R n) (R n)
      · simp [f,hx]
      simp [f,hx]
    filter_upwards with x
    apply tendsto_const_nhds.congr'
    filter_upwards [hR.eventually (eventually_ge_atTop |x|)] with n hn
    have hx : x ∈ Icc (-R n) (R n) := abs_le.mp hn
    simp [f,hx]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa using hlim.sqrt

lemma trunc_fourier_tendsto (u : Signal) {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) :
    TendstoInMeasure volume (fun n => ⇑(𝓕 (trunc u (R n)) : Signal)) atTop ⇑(𝓕 u : Signal) :=
  tendstoInMeasure_of_tendsto_Lp
    (((Lp.fourierTransformₗᵢ ℝ ℂ).continuous.tendsto u).comp (trunc_tendsto u hR))

private lemma trunc_bound (hL : 0 < L) (hB : 0 < B) (u : Signal)
    (hb : ∀ᵐ x, ‖u x‖ ≤ B*|x|/L^2) :
    ∀ᵐ x, ‖trunc u L x‖ ≤ bandBound (2*B) L x := by
  filter_upwards [trunc_ae u L,hb] with x hx hy
  rw [hx]
  unfold bandBound
  by_cases hz : x ∈ Icc (-L) L
  · rw [indicator_of_mem hz,indicator_of_mem hz]
    refine hy.trans ?_
    field_simp
    linarith [abs_le.mpr hz]
  simp [hz]

private lemma annulus_bound (hL : 0 < L) (hB : 0 < B) (u : Signal)
    (hb : ∀ᵐ x, |x| * ‖u x‖ ≤ B) :
    ∀ᵐ x, ‖(trunc u (2*L) - trunc u L) x‖ ≤ bandBound (2*B) (2*L) x := by
  filter_upwards [Lp.coeFn_sub (trunc u (2*L)) (trunc u L),trunc_ae u L,
    trunc_ae u (2*L),hb] with x hx hy hz hi
  rw [hx,Pi.sub_apply,hy,hz]
  unfold bandBound
  by_cases h : x ∈ Icc (-L) L
  · have h' : x ∈ Icc (-(2*L)) (2*L) := abs_le.mp ((abs_le.mpr h).trans (by linarith))
    simp only [indicator_of_mem h,indicator_of_mem h',sub_self,norm_zero]
    positivity
  rw [indicator_of_notMem h,sub_zero]
  by_cases h' : x ∈ Icc (-(2*L)) (2*L)
  · rw [indicator_of_mem h',indicator_of_mem h',le_div_iff₀ (by positivity)]
    have hd := mul_le_mul_of_nonneg_right
      (le_of_not_ge (fun h₁ : |x| ≤ L => h (abs_le.mp h₁))) (norm_nonneg (u x))
    linarith
  simp [h']

theorem dyadic_bound (hr : 2 ≤ r) (hL : 0 < L) (hB : 0 < B) (u : Signal)
    (hb : ∀ᵐ x, ‖u x‖ ≤ B*|x|/L^2 ∧ |x| * ‖u x‖ ≤ B) :
    eLpNorm (⇑(𝓕 u : Signal)) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal (4*B/(1-2^(-r⁻¹)) * L^(-r⁻¹)) := by
  let z : ℝ := 2^(-r⁻¹)
  have hr' : 0 < r := by linarith
  have hz : 0 < z := by unfold z; positivity
  have hz' : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (neg_neg_of_pos (by positivity))
  let R (n : ℕ) := 2^n * L
  have hR (n : ℕ) : 0 < R n := by unfold R; positivity
  have ht : Tendsto R atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const hL
  let U (n : ℕ) : Signal := 𝓕 (trunc u (R n))
  let D : ℝ := 4*B * L^(-r⁻¹)
  have hd : 0 ≤ D := by unfold D; positivity
  have hi (n : ℕ) : eLpNorm (⇑(U n)) (ENNReal.ofReal r) volume ≤
      ENNReal.ofReal (D * ∑ j ∈ Finset.range (n+1), z^j) := by
    induction n with
    | zero =>
      have h := band_norm hr hL (by positivity : 0 < 2*B) _
        (trunc_bound hL hB u (hb.mono fun _ h => h.1))
      simpa [U,R,D,show 2*(2*B)=4*B by ring] using h
    | succ n ih =>
      have he : R (n+1) = 2*R n := by unfold R; ring
      have h : eLpNorm (⇑(U (n+1) - U n)) (ENNReal.ofReal r) volume ≤
          ENNReal.ofReal (D * z^(n+1)) := by
        dsimp only [U]
        rw [← fourier_sub,he]
        refine (band_norm hr (mul_pos (by norm_num) (hR n)) (by positivity : 0 < 2*B) _
          (annulus_bound (hR n) hB u (hb.mono fun _ h => h.2))).trans_eq ?_
        rw [← he]
        congr 1
        dsimp only [R,D,z]
        rw [Real.mul_rpow (by positivity) hL.le,
          ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm ((n+1:ℕ):ℝ),
          Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
        ring
      have hsum : ⇑(U (n+1)) =ᵐ[volume] ⇑(U n) + ⇑(U (n+1) - U n) := by
        simpa only [add_sub_cancel] using Lp.coeFn_add (U n) (U (n+1) - U n)
      rw [eLpNorm_congr_ae hsum,Finset.sum_range_succ,mul_add,
        ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr (by linarith))).trans (add_le_add ih h)
  refine eLpNorm_le_of_tendstoInMeasure ?_ (trunc_fourier_tendsto u ht)
    (fun _ => (Lp.memLp _).aestronglyMeasurable)
  filter_upwards with n
  refine (hi n).trans (ENNReal.ofReal_le_ofReal ?_)
  have hs := hasSum_geometric_of_lt_one hz.le hz'
  refine (mul_le_mul_of_nonneg_left
    ((hs.summable.sum_le_tsum (Finset.range (n+1)) (fun _ _ => by positivity)).trans_eq
      hs.tsum_eq) hd).trans_eq ?_
  unfold D z
  ring

end Kpz.Profile.Step
