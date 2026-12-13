module

public import Kpz.Profile.WaveSquareAnnulus
public import Kpz.Profile.WaveSquareRecovery

/-!
# Growth on the two spectral disks

Marginal moments of the extreme singular values bound the two-variable
kernel at finite colour count. Passing to the pointwise limit preserves
the bound. The larger disk is used for Taylor remainders and the unit
disk for interpolation.
-/

@[expose] public section

noncomputable section

open Real Set Metric Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Square

/-- A finite kernel is the expectation of the normalized relative trace
of a random matrix loop. -/
def Realized (m : ℕ) (l : ℝ) (g : ℂ × ℂ → ℂ) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsProbabilityMeasure ν)
    (W : ℂ → Ω → Operator m), Law ν W l ∧
    ∀ a b : ℂ, a ≠ 0 → b ≠ 0 → g (a,b) = kernelMean ν W (a,b)

/-- At each nonzero spectral pair, F compares the finite kernel with
its pointwise limit in the colour count. -/
def Difference (F : ℂ × ℂ → ℂ) (n : ℕ) (l : ℝ) : Prop :=
  ∃ g : ℕ → ℂ × ℂ → ℂ, (∀ m, n ≤ m → Realized m l (g m)) ∧
    ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
      Tendsto (fun m => g n (a,b) - g m (a,b)) atTop (𝓝 (F (a,b)))

def nonzero : Set (ℂ × ℂ) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0}

variable {l r L h u x : ℝ} {n : ℕ} {w : Window} {F : ℂ × ℂ → ℂ}

lemma coordinate_analytic (r : ℝ) (hf : DifferentiableOn ℂ F nonzero) :
    DifferentiableOn ℂ (coordinates r F) (closedBall 0 2) := by
  refine hf.comp (show DifferentiableOn ℂ
    (fun p : ℂ × ℂ => (spectral r p.1,spectral r p.2)) (closedBall 0 2) by
      unfold spectral; fun_prop) ?_
  exact fun p _ => ⟨spectral_ne _ _,spectral_ne _ _⟩

lemma physical_analytic (hg : Geometry u x) (hf : DifferentiableOn ℂ F nonzero) :
    DifferentiableOn ℂ (fun b => F (-(scale u x:ℂ),b))
      (closedBall (-(scale u x:ℂ)) (u/64)) := by
  have hs := zero_lt_one.trans_le hg.scale_bounds.1
  have ha : (scale u x:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  refine hf.comp (show DifferentiableOn ℂ (fun b : ℂ => (-(scale u x:ℂ),b))
    (closedBall (-(scale u x:ℂ)) (u/64)) by fun_prop) ?_
  intro b hb
  refine ⟨neg_ne_zero.mpr ha,?_⟩
  change b ≠ 0
  rintro rfl
  rw [mem_closedBall,dist_zero_left,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs] at hb
  linarith only [hb,hg.scale_bounds.1,hg.small]

private lemma finite_bound (hl : 0 < l) (hh : 0 < h) (hh' : h ≤ 2/10^8)
    (hc : l*h^3 = 1) (hr : 2 ≤ r) (hr' : r ≤ 6.4)
    (hL : 10^27 ≤ L) (hl' : l ≤ L) (hn : L^9 ≤ n)
    (hg : Realized n l F) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : Narrow l h r a) (hb' : Narrow l h r b) : ‖F (a,b)‖ ≤ kernelPrice l r := by
  obtain ⟨Ω,hΩ,ν,hν,W,hw,he⟩ := hg
  have hl₀ : 0 < L := hl.trans_le hl'
  have hn₀ : 0 < n := Nat.cast_pos.mp ((pow_pos hl₀ _).trans_le hn)
  rw [he a b ha hb]
  exact hw.pair hl hh hc hn₀ ha hb (ha'.size hh hh' hc hr hr' hL hl' hn)
    (hb'.size hh hh' hc hr hr' hL hl' hn) ha' hb'

lemma Difference.disks (H : Difference F n l) (hl : 0 < l)
    (hh : 0 < h) (hh' : h ≤ 2/10^8) (hc : l*h^3 = 1)
    (hr : 2 ≤ r) (hr' : r ≤ 6.4) (hL : 10^27 ≤ L) (hl' : l ≤ L) (hn : L^9 ≤ n) :
    DiskBound (coordinates (r*h) F) (2 * kernelPrice l r) := by
  obtain ⟨g,hg,ht⟩ := H
  intro z v hz hv
  have ha := narrow hl hh hh' hc hr hr' hz
  have hb := narrow hl hh hh' hc hr hr' hv
  have ha' := spectral_ne (r*h) z
  have hb' := spectral_ne (r*h) v
  apply le_of_tendsto (ht _ _ ha' hb').norm
  filter_upwards [eventually_ge_atTop n] with m hm
  have he := hn.trans (Nat.cast_le.mpr hm)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    (finite_bound hl hh hh' hc hr hr' hL hl' hn (hg _ le_rfl) ha' hb' ha hb)
    (finite_bound hl hh hh' hc hr hr' hL hl' he (hg _ hm) ha' hb' ha hb))

lemma Window.radii (w : Window) : 2 ≤ w.radius ∧ w.radius ≤ 3.2 := by
  cases w <;> norm_num [Window.radius]

private lemma exp_price {x : ℝ} (k : ℕ) (h : x ≤ k * 2.3) : exp x ≤ 10^k := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,Real.log_pow]
  exact h.trans (mul_le_mul_of_nonneg_left log_ten_lower (by positivity))

lemma kernelPrice_local (w : Window) (hl : 0 < l) (hl' : l ≤ L) :
    2 * kernelPrice l w.radius ≤ major w L := by
  rw [kernelPrice,major,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hl.le |>.trans
    (mul_le_mul_of_nonneg_left hl' (by positivity))
  cases w with
  | near =>
    have he := exp_price (x:=3.1*2^3) 11 (by norm_num)
    norm_num [Window.radius,Window.digits] at he ⊢
    linarith only [he]
  | far =>
    have he := exp_price (x:=3.1*3.2^3) 45 (by norm_num)
    norm_num [Window.radius,Window.digits] at he ⊢
    linarith only [he]

lemma kernelPrice_larger (w : Window) (hl : 0 < l) (hl' : l ≤ L) :
    2 * kernelPrice l (2*w.radius) ≤ largeDisk L := by
  rw [kernelPrice,largeDisk,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hl.le |>.trans
    (mul_le_mul_of_nonneg_left hl' (by positivity))
  have he := exp_price (x:=3.1*(2*w.radius)^3) 354
    (by cases w <;> norm_num [Window.radius])
  rw [show (380:ℕ) = 26+354 by decide,pow_add]
  rw [mul_right_comm (4*10^12:ℝ) (exp _) _,← mul_assoc]
  exact mul_le_mul (by cases w <;> norm_num [Window.radius]) he (by positivity)
    (by positivity)

theorem Difference.growth (H : Difference F n (side u x)) (hg : Geometry u x)
    (hL : 10^27 ≤ L) (hl : side u x ≤ L) (hn : L^9 ≤ n)
    (hf : DifferentiableOn ℂ F nonzero) (w : Window) :
    DoubleDisk (coordinates (aperture w u x) F) (largeDisk L) ∧
    DiskBound (coordinates (aperture w u x) F) (major w L) := by
  have hh := hg.positive.trans_le hg.step_bounds.1
  have hb := H.disks hg.side_positive hh hg.step_small hg.cube w.radii.1
    (w.radii.2.trans (by norm_num)) hL hl hn
  have hr : 2 ≤ 2*w.radius := by linarith only [w.radii.1]
  have hr' : 2*w.radius ≤ 6.4 := by linarith only [w.radii.2]
  have ha := H.disks hg.side_positive hh hg.step_small hg.cube hr hr' hL hl hn
  refine ⟨⟨coordinate_analytic _ hf,?_⟩,fun z v hz hv =>
    (hb z v hz hv).trans (kernelPrice_local w hg.side_positive hl)⟩
  intro z v hz hv
  have he (z : ℂ) (hz : ‖z‖ ≤ 2) : ‖z/2‖ ≤ 1 := by
    rw [norm_div,Complex.norm_ofNat]
    linarith only [hz]
  have hs (z : ℂ) : spectral (2*w.radius*step u x) (z/2) = spectral (aperture w u x) z := by
    rw [spectral,spectral,aperture]
    push_cast
    congr 2
    ring
  simpa only [coordinates,hs] using (ha _ _ (he _ hz) (he _ hv)).trans
    (kernelPrice_larger w hg.side_positive hl)

end Kpz.Profile.UniformColour.Certificate.Square
