import Kpz.Headline.TraceDual

/-!
# Two independent spatial blocks

A repeated half-shift supplies the spatial factor in the comparison
of two window laws. We bound its error in both models in the same
coordinates before applying the transfer inequality.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Correlation

open Kpz.Profile.Cut.JointRows


open Kpz.Transport Kpz.Rows.Gate Anchor

variable {C : Cutoff} {e N x M B K H R : ℝ}
  {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {hb : UniformBounds C d B}


lemma square {f g : Ω → ℂ} {μ : Measure Ω} (h : Close μ f g K)
    (hf : Measurable f) (hg : Measurable g) (hu : ∀ y, ‖f y‖ ≤ 1) (hv : ∀ y, ‖g y‖ ≤ 1) :
    Close μ (f*f) (g*g) (2*K) := by
  have ht := h.finite.norm.const_smul (2:ℝ)
  have hd : ∀ y, ‖(f*f-g*g) y‖ ≤ ((2:ℝ) • (fun y => ‖(f-g) y‖)) y := by
    intro y
    simp only [Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    rw [show f y*f y-g y*g y = (f y+g y)*(f y-g y) by ring,norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (by linarith [hu y,hv y])) (norm_nonneg _)
  refine ⟨ht.mono' ((hf.mul hf).sub (hg.mul hg)).aestronglyMeasurable (.of_forall hd),?_⟩
  refine (lpNorm_mono_real ht hd).trans ?_
  rw [lpNorm_const_smul,lpNorm_norm h.finite.aestronglyMeasurable,coe_nnNorm,Real.norm_of_nonneg (by norm_num)]
  exact mul_le_mul_of_nonneg_left h.bound (by norm_num)

omit [MeasurableSpace Ω] in
lemma twice (p : Ω → ℝ) (x : ℝ) : wave p (x/2)*wave p (x/2) = wave p x := by
  funext y
  simp only [Pi.mul_apply,wave,UniformColour.phase,← Complex.exp_add]
  congr 1
  push_cast
  ring

def scaled (N : ℝ) (z : ℝ × Y) := -(N^2)*chart N z.1

lemma scaled_measurable (N : ℝ) : Measurable (scaled (Y := Y) N) := by
  unfold scaled chart
  fun_prop

omit [MeasurableSpace Y] in
lemma wave_scaled (N x : ℝ) (y : ℝ × Y) :
    wave (scaled N) x y = translation x N y.1 := by
  unfold wave scaled translation
  congr 1
  ring

lemma wave_measurable {p : Ω → ℝ} (hp : Measurable p) (x : ℝ) : Measurable (wave p x) := by
  unfold wave UniformColour.phase
  fun_prop

omit [IsMarkovKernel κ] in
lemma window_measurable (J : JointRows hS q Q κ) (hb : UniformBounds C d B)
    (he : 0 < e) (N x t : ℝ) : Measurable (J.windowMean hb he N x t) := by
  apply quantum_measurable
  apply J.field_measurable
  · exact under_measurable (quantumRate_measurable C d e N x t)
  · exact measurable_markIndex d he _
  · exact measurable_const.mul (measurable_rapidity d)

lemma quantum_space (hv : J.VectorApproximation C B 1 R H) (hH : 0 ≤ H)
    (w : Cell.Window C d B e N) (hn : e^(-R) ≤ N) (hx : |x| ≤ 1*e^(-(1/32:ℝ))) :
    Close (lattice κ N) (pull N (J.windowMean w.bounds w.positive N x 0)) (wave (scaled N) x)
      (spaceFactor H * e^(1/6:ℝ)) := by
  obtain ⟨w',h⟩ := hv e w.positive w.small N hn x 0 hx (by linarith [abs_nonneg x])
  have he := w.positive
  have hn' := lt_of_lt_of_le (by positivity : 0 < e^(-R)) hn
  have hm := window_measurable J w.bounds w.positive N x 0
  obtain ⟨hi,hh⟩ := pulled (U := pull N (J.windowMean w.bounds w.positive N x 0))
    J hn' x hm (fun _ => rfl) h.mean_integrable
  have hs : MemLp ((pull N (J.windowMean w.bounds w.positive N x 0))-wave (scaled N) x) 2
      (lattice κ N) := by
    refine (memLp_two_iff_integrable_sq_norm ((pull_measurable hm N).sub
      (wave_measurable (scaled_measurable N) x)).aestronglyMeasurable).mpr ?_
    simp only [Pi.sub_apply,wave_scaled]
    exact hi
  refine ⟨hs,?_⟩
  have hc := le_of_sq_le_sq (b := √(2*(H*e^(1/3:ℝ)))) (a :=
    lpNorm ((pull N (J.windowMean w.bounds w.positive N x 0))-wave (scaled N) x) 2
      (lattice κ N)) (by
      rw [second_norm hs,Real.sq_sqrt (by positivity)]
      simp only [Pi.sub_apply,wave_scaled]
      rw [hh]
      exact h.mean) (by positivity)
  refine hc.trans ?_
  rw [← combine hH he]
  refine le_trans (Real.sqrt_le_sqrt ?_) (le_add_of_nonneg_right (by positivity))
  linarith [show 0 ≤ H*e^(1/3:ℝ) by positivity,sq_nonneg (e^(1/6:ℝ))]

variable {J₀ : JointRows hS q (normalizedProbe q) κ}

set_option maxHeartbeats 800000 in
lemma spatial_pair (ha : Access D F J₀) (h : Model D F q) (hf : Version D F G)
    (hv : J₀.VectorApproximation C B 1 R H) (hH : 0 ≤ H)
    (w : Cell.Window C d B e N) (hn : e^(-R) ≤ N) (hx : |x| ≤ 1) :
    Close D.ν (signal C G e (x/2) 0*signal C G e (x/2) 0) (wave (D.p 0) x)
      (2*(spaceFactor H*e^(1/6:ℝ))) ∧
    Close (lattice κ N) (pull N (J₀.windowMean w.bounds w.positive N (x/2) 0) *
      pull N (J₀.windowMean w.bounds w.positive N (x/2) 0)) (wave (scaled N) x)
      (2*(spaceFactor H*e^(1/6:ℝ))) := by
  have hx' : |x/2| ≤ 1*e^(-(1/32:ℝ)) := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),one_mul]
    have hw : 1 ≤ e^(-(1/32:ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos w.positive (by linarith [w.small]) (by norm_num)
    linarith
  constructor
  · rw [← twice,←strip_mean hf w]
    let hi := strip hf.measurable hf.unit w (x/2) 0
    exact square (ha.mean h hf hv hH w hx') hi.mean_measurable
      (measurable_space h (x/2)) hi.mean_bound
      (fun _ => (Complex.norm_exp_I_mul_ofReal _).le)
  · rw [← twice]
    exact square (quantum_space (J := J₀) hv hH w hn hx')
      (pull_measurable (window_measurable _ _ _ _ _ _) _) (wave_measurable (scaled_measurable _) _)
      (fun y => meanProduct_bound _ _ (J₀.field_unit _ _ _) _)
      (fun _ => (Complex.norm_exp_I_mul_ofReal _).le)

end Correlation
end Kpz.Headline.Static
