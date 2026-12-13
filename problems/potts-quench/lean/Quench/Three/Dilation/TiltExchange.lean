module

public import Quench.Three.Dilation.TiltComplex

/-!
# Exchange of the oblique periods for both signs of the spatial separation

For a negative spatial displacement, add one period before using the
positive exchange, then swap the two marked spins on the new torus.
The new time separation is positive and the new spatial one is negative.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic.Dilation

open Filter Topology Real SpinTorus FK Spectral RowSpectrum
open Quench.Potts.Three.Modular
open Contact (Ratio)

local notation "γ₀" => (26/25:ℝ)
local notation "ζ₀" => (9/10:ℝ)
local notation "η₀" => (4/15:ℝ)
local notation "x₀" => (2/15:ℝ)

variable {f : Colour → ℝ} {d x y z b c r B K : ℝ}
  {ι : Type} {l : Filter ι} {v : Ultrafilter ι} {N J M T U : ι → ℕ}

open Complex (I)

variable {a : ℝ} {w w' : Weights} [∀ i, NeZero (M i)] {S : ∀ i, RowSpectrum Colour (M i)}
  [∀ i, NeZero (T i)] {S' : ∀ i, RowSpectrum Colour (T i)} {u : ℂ}

theorem Scale.complex_exchange (h : Scale v N S f r w a)
    (h' : Scale v N S' f b w' c) (hx : x ∈ Set.Ioo 0 (exp r))
    (hy : y ∈ Set.Ioo 0 (exp b)) (hu : |u.im| < π/2) :
    (a:ℂ) * angled w (exp r) (exp b) x y u = (c:ℂ) * angled w' (exp b) (exp r) y x u := by
  let D := {z : ℂ | -(π/2) < z.im} ∩ {z : ℂ | z.im < π/2}
  have hd : Convex ℝ D := (convex_halfSpace_gt Complex.imLm.isLinear _).inter
    (convex_halfSpace_lt Complex.imLm.isLinear _)
  have h₀ : (0:ℂ) ∈ D := ⟨by simp [pi_pos],by simp [pi_pos]⟩
  have h₁ : AnalyticOnNhd ℂ (fun z => (a:ℂ)*angled w (exp r) (exp b) x y z) D :=
    fun _ hz => analyticAt_const.mul (h.angled_analytic (exp_pos _) hy (abs_lt.mpr hz))
  have h₂ : AnalyticOnNhd ℂ (fun z => (c:ℂ)*angled w' (exp b) (exp r) y x z) D :=
    fun _ hz => analyticAt_const.mul (h'.angled_analytic (exp_pos _) hx (abs_lt.mpr hz))
  refine h₁.eqOn_of_preconnected_of_frequently_eq h₂ hd.isPreconnected h₀
    (ofReal_puncture.frequently ?_) (abs_lt.mp hu)
  have ht : Tendsto (fun z : ℝ => z/π) (𝓝[≠] 0) (𝓝 0) :=
    by simpa only [id_eq,zero_div] using
      ((continuous_id.tendsto (0:ℝ)).div_const π).mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine (ht.eventually (h.real_exchange h' hx hy)).frequently.mono fun z hz => ?_
  rw [← angled_real,← angled_real,mul_div_cancel₀ _ pi_pos.ne'] at hz
  exact hz

omit [∀ i, NeZero (M i)] [∀ i, NeZero (T i)] in
theorem angled_period (w : Weights) (P Q s t : ℝ) (u : ℂ) (hp : 0 < P) :
    angled w P Q (P+s) t u = angled w P Q s t u := by
  rw [angled,angled,add_div,div_self hp.ne']
  simp only [Complex.ofReal_add,Complex.ofReal_one,add_mul,one_mul]
  rw [add_comm I,← add_assoc,← sub_sub,pairAt_period]

omit [∀ i, NeZero (T i)] in
theorem Realization.angled_reverse (h : Realization v S f w)
    (P Q s t : ℝ) (u : ℂ) : angled w P Q s (Q+t) u = angled w P Q (-s) (-t) u := by
  rw [angled,angled,← h.reverse _ _ ((-t/P:ℝ)*Complex.exp u+(-s/P:ℝ)*I)
    ((-t/P:ℝ)*Complex.exp (-u)-(-s/P:ℝ)*I)]
  congr 1 <;> push_cast <;> ring

theorem Scale.negative_exchange (h : Scale v N S f r w a)
    (h' : Scale v N S' f b w' c) (hx : x ∈ Set.Ioo (-(exp r)) 0)
    (hy : y ∈ Set.Ioo 0 (exp b)) (hu : |u.im| < π/2) :
    (a:ℂ) * angled w (exp r) (exp b) x y u = (c:ℂ) * angled w' (exp b) (exp r) (-y) (-x) u := by
  have hs : exp r + x ∈ Set.Ioo 0 (exp r) := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  rw [← angled_period w _ _ x _ _ (exp_pos _),h.complex_exchange h' hs hy hu,
    h'.angled_reverse]

end Quench.Potts.Three.Magnetic.Dilation
