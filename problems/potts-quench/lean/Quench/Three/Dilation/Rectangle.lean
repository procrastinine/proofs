module

public import Quench.Classical.Long
public import Quench.Potts.Contact.Ceiling

/-!
# Sharp contact bounds for marked rectangles

At any fixed range of aspect ratios, shortening the longer period
keeps the sharp exponent of the square block moment. The uniform
constant depends on the allowed range of the aspect ratio.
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

theorem sum_ratio (h : Ratio l M N x) (h' : Ratio l J N y) :
    Ratio l (fun i => M i + J i) N (x+y) := by
  unfold Ratio at *
  exact (h.add h').congr fun i => by rw [Nat.cast_add,add_div]

theorem min_ratio (h : Ratio l M N x) (h' : Ratio l J N y) :
    Ratio l (fun i => min (M i) (J i)) N (min x y) := by
  unfold Ratio at *
  exact (h.min h').congr fun i => by rw [Nat.cast_min,min_div_div_right (Nat.cast_nonneg _)]

theorem rectangle_size (hn : Tendsto N l atTop) (hm : Ratio l M N x)
    (hd : d ∈ Set.Ioc (0:ℝ) 1) (hx : x ∈ Set.Icc d 3) :
    ∀ᶠ i in l, 0 < N i ∧ d/2*N i ≤ (min (N i) (M i):ℕ) ∧
      ((max (N i) (M i):ℕ):ℝ) ≤ 4*N i := by
  filter_upwards [hn.eventually (eventually_gt_atTop 0),
    Tendsto.eventually hm (lt_mem_nhds ((half_lt_self hd.1).trans_le hx.1)),
    Tendsto.eventually hm (gt_mem_nhds (show x < 4 by linarith [hx.2]))] with i hi h₁ h₂
  have hp : (0:ℝ) < N i := by exact_mod_cast hi
  rw [Nat.cast_min,Nat.cast_max]
  exact ⟨hi,le_min (mul_le_of_le_one_left hp.le (by linarith [hd.1,hd.2]))
    ((le_div_iff₀ hp).mp h₁.le),max_le (by linarith) ((div_le_iff₀ hp).mp h₂.le)⟩

theorem rectangle_upper (hf : ∑ a, f a = 0) (hv : spinVariance f = 1)
    (hd : d ∈ Set.Ioc (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type} {l : Filter ι} {N M J : ι → ℕ} {p z : ℝ},
      Tendsto N l atTop → Ratio l M N p → p ∈ Set.Icc d 3 →
      Ratio l J N z → z ∈ Set.Ioo (0:ℝ) d →
      ∀ᶠ i in l, moment normalization f (N i) (M i) (J i) ≤
        C*z^(-η₀)*ceiling f γ₀ (N i) := by
  obtain ⟨A,hA,h⟩ := upper_contact hf hv
  have hd' := hd.1
  let P := penalty Colour
  have hP : 0 ≤ P := penalty_nonneg _
  refine ⟨exp (P*(8/d))*A*(2/d)^γ₀,by positivity,?_⟩
  intro ι l N M J p z hn hm hp hj hz
  let L (i : ι) := min (N i) (M i)
  have hs : Ratio l L N (min 1 p) := min_ratio (ratio_self hn) hm
  have hc : d ≤ min 1 p := le_min hd.2 hp.1
  have hl := ratio_large hn hs (hd'.trans_le hc)
  have hj' := hj.scale hs (hd'.trans_le hc) hn
  have hJ := (hj.compare hs (hz.2.trans_le hc)).mono fun _ h => h.le
  have hq : z/min 1 p ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨div_pos hz.1 (hd'.trans_le hc),(div_le_one (hd'.trans_le hc)).mpr (hz.2.le.trans hc)⟩
  have hh := h _ hq hl hj' hJ
  have hz' : (z/min 1 p)^(-η₀) ≤ z^(-η₀) :=
    rpow_le_rpow_of_nonpos hz.1
      (le_div_self hz.1.le (hd'.trans_le hc) (min_le_left _ _)) (by norm_num)
  filter_upwards [rectangle_size hn hm hd hp,hh,hJ,(ratio_large hn hj hz.1).eventually
    (eventually_gt_atTop 0)] with i hi hi' hj₀ hj₁
  have hn₀ := hi.1
  have hl₀ := hj₁.trans_le hj₀
  have ha : (0:ℝ) < L i := by exact_mod_cast hl₀
  have h₁ : d/2 * N i ≤ L i := hi.2.1
  have h₂ : ((max (N i) (M i):ℕ):ℝ) ≤ 4 * N i := hi.2.2
  have h₃ : (N i:ℝ) / L i ≤ 2/d := by
    rw [div_le_div_iff₀ ha hd']
    linarith
  have h₄ : ceiling f γ₀ (L i) ≤ (2/d)^γ₀ * ceiling f γ₀ (N i) :=
    (Contact.ceiling_compare f γ₀ hl₀ (min_le_left (N i) (M i))).trans
      (mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity) h₃ (by norm_num))
        (ceiling_pos hf hv γ₀ hn₀).le)
  have h₅ : P * (max (N i) (M i):ℕ) / L i ≤ P * (8/d) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right h₂ ha.le).trans ?_) hP
    rw [mul_div_assoc,show (8:ℝ)/d = 4*(2/d) by ring]
    exact mul_le_mul_of_nonneg_left h₃ (by norm_num)
  refine (moment_rectangle calibrated f hj₁ (hj₀.trans (min_le_left _ _))
    (hj₀.trans (min_le_right _ _))).trans ?_
  refine (mul_le_mul (exp_le_exp.mpr h₅)
    (hi'.trans (mul_le_mul (mul_le_mul_of_nonneg_left hz' hA.le) h₄
      (ceiling_pos hf hv γ₀ hl₀).le (by have := hz.1; positivity)))
    (moment_nonneg calibrated _ _ _ _) (exp_pos _).le).trans_eq ?_
  ring

end Quench.Potts.Three.Magnetic.Dilation
