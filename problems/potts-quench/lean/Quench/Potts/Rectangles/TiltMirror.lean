module

public import Quench.Three.Dilation.TiltExchange
public import Quench.Potts.Rectangles.ObliqueVacuum

/-!
# Reflection of the two marked tilted periods

Entrywise conjugation on the lattice exchanges the two tilts. On
the spectral side it reverses only the spatial phase. Continuing
this identity fixes the orientation of the reciprocal period after
exchange.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Real Matrix

theorem marked_star {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
    {l : ℝ} {P : Bulk l} (D : Calibrated C P) (f : C → ℝ) (w : ℝ)
    {m n : ℕ} [NeZero n] (p : Fin m) (q : Fin n) :
    twoMarks (markMatrix C P n (-w)) (fun c => (f c : ℂ)) (fun c => (f c : ℂ)) p q =
      star (twoMarks (markMatrix C P n w) (fun c => (f c : ℂ)) (fun c => (f c : ℂ)) p q) := by
  have hM : (markMatrix C P n w)ᴴ = (markMatrix C P n (-w))ᵀ := by
    rw [markMatrix,markMatrix,D.pressure_even,oblique_neg,conjTranspose_smul,
      barePair_star,transpose_smul,Complex.star_def,Complex.conj_ofReal]
  have hF (j : Fin n) : (Twist.site j (fun c => (f c : ℂ)))ᴴ =
      (Twist.site j (fun c => (f c : ℂ)))ᵀ := by
    ext; simp [Twist.site,diagonal_apply,apply_ite star]
  rw [twoMarks,twoMarks,← trace_conjTranspose]
  simp only [conjTranspose_mul,conjTranspose_pow,hF,hM,← transpose_pow,← transpose_mul,
    trace_transpose]

namespace Three.Magnetic.Dilation

open Filter Topology Real SpinTorus FK Spectral RowSpectrum
open Quench.Potts.Three.Modular
open Contact (Ratio)

local notation "γ₀" => (26/25:ℝ)
local notation "ζ₀" => (9/10:ℝ)
local notation "η₀" => (4/15:ℝ)
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {d x y z b c r B K : ℝ}
  {ι : Type} {l : Filter ι} {v : Ultrafilter ι} {N J M T U : ι → ℕ}

open scoped ComplexConjugate

theorem realPair_star (w : Weights) (p x y θ : ℝ) :
    realPair w p x y (-θ) = star (realPair w p x y θ) := by
  simp only [realPair,Complex.star_def,Complex.conj_tsum]
  refine tsum_congr fun z => ?_
  simp only [tiltedWave,map_mul,Complex.conj_ofReal,← Complex.exp_conj,
    Complex.ofReal_neg,Complex.conj_I,map_sub,map_intCast]
  ring_nf

variable {a : ℝ} {w w' : Weights} [∀ i, NeZero (M i)] {S : ∀ i, RowSpectrum Colour (M i)}
  [∀ i, NeZero (T i)] {S' : ∀ i, RowSpectrum Colour (T i)} {u : ℂ}

theorem Scale.real_mirror (h : Scale v N S f r w a) (ht : Ratio v T N b)
    (hx : x ∈ Set.Ioo 0 (exp r)) (hy : y ∈ Set.Ioo 0 b) :
    ∀ᶠ p : ℝ in 𝓝 0,
      (a:ℂ)*realPair w p ((b-y)/exp r) (y/exp r) (2*π*(x/exp r)) =
      (a:ℂ)*realPair w (-p) ((b-y)/exp r) (y/exp r) (2*π*(-x/exp r)) := by
  obtain ⟨q,hq⟩ := mark_ratio h.reference h.aspect hx
  obtain ⟨j,hj⟩ := mark_ratio h.reference ht hy
  obtain ⟨H⟩ := Three.torus
  have hh : Tendsto (fun p : ℝ => -p) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  filter_upwards [eventually_near H,hh.eventually (eventually_near H)] with p hp hp'
  rw [neg_div,mul_neg,realPair_star]
  have h₁ := h.tilted_limit hp ht j q hj hy hq
  have h₂ := (h.tilted_limit hp' ht j q hj hy hq).star
  rw [star_mul,show star (a:ℂ) = (a:ℂ) from Complex.conj_ofReal _,mul_comm _ (a:ℂ)] at h₂
  refine tendsto_nhds_unique h₁ (h₂.congr fun i => ?_)
  rw [star_div₀,marked_star calibrated,star_star,Complex.star_def,Complex.conj_ofReal]

theorem Scale.mirror (h : Scale v N S f r w a) (ht : Ratio v T N b)
    (hx : x ∈ Set.Ioo 0 (exp r)) (hy : y ∈ Set.Ioo 0 b) (hu : |u.im| < π/2) :
    (a:ℂ) * angled w (exp r) b x y u =
      (a:ℂ) * angled w (exp r) b (-x) y (-u) := by
  let D := {z : ℂ | -(π/2) < z.im} ∩ {z : ℂ | z.im < π/2}
  have hd : Convex ℝ D := (convex_halfSpace_gt Complex.imLm.isLinear _).inter
    (convex_halfSpace_lt Complex.imLm.isLinear _)
  have h₀ : (0:ℂ) ∈ D := ⟨by simp [pi_pos],by simp [pi_pos]⟩
  have h₁ : AnalyticOnNhd ℂ (fun z => (a:ℂ)*angled w (exp r) b x y z) D :=
    fun _ hz => analyticAt_const.mul (h.angled_analytic (exp_pos _) hy (abs_lt.mpr hz))
  have h₂ : AnalyticOnNhd ℂ (fun z => (a:ℂ)*angled w (exp r) b (-x) y (-z)) D := by
    intro z hz
    have hh : |(-z).im| < π/2 := by rw [Complex.neg_im,abs_neg]; exact abs_lt.mpr hz
    exact analyticAt_const.mul ((h.angled_analytic (exp_pos _) hy hh).comp
      (f := fun z => -z) (by fun_prop))
  refine h₁.eqOn_of_preconnected_of_frequently_eq h₂ hd.isPreconnected h₀
    (ofReal_puncture.frequently ?_) (abs_lt.mp hu)
  have hp : Tendsto (fun z : ℝ => z/π) (𝓝[≠] 0) (𝓝 0) :=
    by simpa only [id_eq,zero_div] using
      ((continuous_id.tendsto (0:ℝ)).div_const π).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine (hp.eventually (h.real_mirror ht hx hy)).frequently.mono fun z hz => ?_
  rw [← angled_real,← angled_real,mul_neg,mul_div_cancel₀ _ pi_pos.ne',
    Complex.ofReal_neg] at hz
  exact hz

end Three.Magnetic.Dilation

end Quench.Potts
