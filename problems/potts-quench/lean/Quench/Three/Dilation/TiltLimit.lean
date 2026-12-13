module

public import Quench.Three.Dilation.TiltError
public import Quench.Three.Dilation.Select

/-!
# Two tilted spin insertions at finite aspect ratio

The tilt can be chosen in a fixed real neighbourhood of zero. After
passing to the limit, all dependence on the choice of microscopic
sequence is in the same table as for square tori.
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

variable {w θ a : ℝ} {W : Weights} [∀ i, NeZero (M i)] {S : ∀ i, RowSpectrum Colour (M i)}

def realPair (W : Weights) (w x y θ : ℝ) :=
  ∑' p, (W p:ℂ) * tiltedWave x y θ w p

def NearZero (H : TorusBound Colour normalization) (w : ℝ) : Prop :=
  |w| ≤ H.height ∧ exp (π*|w|) ≤ 2 ∧ |sinh (π*w)| ≤ 1/4

theorem eventually_near (H : TorusBound Colour normalization) :
    ∀ᶠ w : ℝ in 𝓝 0, NearZero H w := by
  have h₁ : Continuous (fun w : ℝ => |w|) := by fun_prop
  have h₂ : Continuous (fun w : ℝ => exp (π*|w|)) := by fun_prop
  have h₃ : Continuous (fun w : ℝ => |sinh (π*w)|) := by fun_prop
  filter_upwards [(h₁.tendsto 0).eventually
    (gt_mem_nhds (show |(0:ℝ)| < H.height by simpa using H.positive)),
    (h₂.tendsto 0).eventually (gt_mem_nhds (show exp (π*|(0:ℝ)|) < 2 by norm_num)),
    (h₃.tendsto 0).eventually (gt_mem_nhds (show |sinh (π*0)| < 1/4 by norm_num))]
    with w h i j
  exact ⟨h.le,i.le,j.le⟩

theorem Realization.tilted_limit (h : Realization v S f W)
    {H : TorusBound Colour normalization} (hw : NearZero H w)
    (ht : Ratio v T M x) (hx : 0 < x) (hu : Ratio v U M y) (hy : 0 < y)
    (hk : Ratio v J M (θ/(2*π))) :
    Tendsto (fun i => ∑ p, tiltedSignal (S i) f (ceiling f γ₀ (M i)) w (T i) (U i) (J i) p)
      v (𝓝 (realPair W w x y θ)) := by
  obtain ⟨K,hK,e,he,hd⟩ := h.tilted_short H hw.1 hw.2.1 ht hx hu hy
  have h₁ := Contact.width_ratio h.large (show 0 < x/8 by positivity)
  have h₂ := Contact.width_ratio h.large (show 0 < y/8 by positivity)
  have h₃ := h.weights.tilted_limit (.of_forall h.positive) h.large hw.2.2 ht hx hu hy hk
  refine (sum_of_phased_windows (s := fun i => cell (S i)) (fun i => cell_disjoint _) h₃
    ?_ (fun ε hε => ?_)).2
  · obtain ⟨C,hc⟩ := charge_uniform h.basis (.of_forall h.positive) h.axisBound
      h₁ (by positivity) h₂ (by positivity)
    refine ⟨K*C+1,?_⟩
    filter_upwards [hd,hc,he.eventually (gt_mem_nhds zero_lt_one)] with i hi hc' he'
    exact (hi _ _).trans (add_le_add (mul_le_mul_of_nonneg_left hc' hK.le) he'.le)
  obtain ⟨F,hf⟩ := charge_residual h.large h.basis (.of_forall h.positive) h.axisBound
    h₁ (by positivity) h₂ (by positivity) (show 0 < ε/2/K by positivity)
  refine ⟨F,?_⟩
  filter_upwards [hd,hf,he.eventually (gt_mem_nhds (half_pos hε))] with i hi hf' he'
  refine (hi _ _).trans ((add_le_add (mul_le_mul_of_nonneg_left hf' hK.le) he'.le).trans ?_)
  rw [mul_div_cancel₀ _ hK.ne',add_halves]

theorem Scale.tilted_limit (h : Scale v N S f r W a)
    {H : TorusBound Colour normalization} (hw : NearZero H w)
    [∀ i, NeZero (T i)] (hh : Ratio v T N b)
    (p : ∀ i, Fin (T i)) (q : ∀ i, Fin (M i))
    (hp : Ratio v (fun i => (p i).val) N y) (hy : y ∈ Set.Ioo 0 b)
    (hq : Ratio v (fun i => (q i).val) N x) :
    Tendsto (fun i => twoMarks (markMatrix Colour normalization (M i) w)
      (fun c => (f c : ℂ)) (fun c => (f c : ℂ)) (p i) (q i) /
        (ceiling f γ₀ (N i) : ℂ)) v
      (𝓝 ((a:ℂ) * realPair W w ((b-y)/exp r) (y/exp r) (2*π*(x/exp r)))) := by
  have hk : Ratio v (fun i => (q i).val) M (2*π*(x/exp r)/(2*π)) := by
    rw [mul_div_cancel_left₀ _ (by positivity)]
    exact hq.scale h.aspect (exp_pos _) h.reference
  have hd := h.toRealization.tilted_limit hw
    ((hh.subtract hp hy.2).scale h.aspect (exp_pos _) h.reference)
    (div_pos (sub_pos.mpr hy.2) (exp_pos _))
    (hp.scale h.aspect (exp_pos _) h.reference) (div_pos hy.1 (exp_pos _)) hk
  refine (((Complex.continuous_ofReal.tendsto _).comp h.factor).mul hd).congr fun i => ?_
  simp only [Function.comp_apply,Complex.ofReal_div,
    tilted_sum _ _ _ (h.basis i) w (p i) (q i)]
  rw [div_mul_div_comm, mul_comm ((ceiling f γ₀ (M i)):ℂ),
    mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr (h.positive i).ne')]

theorem mark_ratio (hn : Tendsto N l atTop) (hp : Ratio l M N r)
    (hx : x ∈ Set.Ioo 0 r) :
    ∃ p : ∀ i, Fin (M i), Ratio l (fun i => (p i).val) N x := by
  have ht := Contact.width_ratio hn hx.1
  refine ⟨fun i => if h : Contact.width x (N i) < M i then
    ⟨Contact.width x (N i),h⟩ else 0,ratio_congr ht ?_⟩
  filter_upwards [ht.compare hp hx.2] with i hi
  simp [hi]

theorem Scale.real_exchange (h : Scale v N S f r W a)
    [∀ i, NeZero (T i)] {S' : ∀ i, RowSpectrum Colour (T i)}
    {W' : Weights} (h' : Scale v N S' f b W' c)
    (hx : x ∈ Set.Ioo 0 (exp r)) (hy : y ∈ Set.Ioo 0 (exp b)) :
    ∀ᶠ w : ℝ in 𝓝 0,
      (a:ℂ)*realPair W w ((exp b-y)/exp r) (y/exp r) (2*π*(x/exp r)) =
      (c:ℂ)*realPair W' w ((exp r-x)/exp b) (x/exp b) (2*π*(y/exp b)) := by
  obtain ⟨p,hp⟩ := mark_ratio h.reference h.aspect hx
  obtain ⟨q,hq⟩ := mark_ratio h.reference h'.aspect hy
  obtain ⟨H⟩ := Three.torus
  filter_upwards [eventually_near H] with w hw
  refine tendsto_nhds_unique (h.tilted_limit hw h'.aspect q p hq hy hp)
    ((h'.tilted_limit hw h.aspect p q hp hx hq).congr fun i => ?_)
  rw [marked_rotate]

end Quench.Potts.Three.Magnetic.Dilation
