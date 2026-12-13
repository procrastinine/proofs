module

public import Kpz.Profile.WaveReferenceGrid
public import Kpz.Profile.WaveUniformShape

/-!
# A bounded frequency interval at the first colour threshold

If the trial width is small, the normalized reference measurement
controls a short spatial increment. For a larger width, positivity of
the sum of the spin covariances provides an increment at a distance
between 5 and 10000. Neither argument requires the spin profile to
be a nonnegative density.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Kpz.Profile.UniformColour

variable {w : ℝ → ℝ} {a b : ℝ}

/-- For an even density, increasing its scale increases the mean
distance from a fixed point. -/
lemma Shape.potential_mono (h : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : 0 < potential w 1 0)
    (ha : 0 < a) (hab : a ≤ b) (x : ℝ) : potential w a x ≤ potential w b x := by
  have hb := ha.trans_le hab
  have hl := h.potential_lipschitz hw (integrable_of_height hk) a x (a*(x/b))
  have he : x-a*(x/b) = (b-a)*(x/b) := by rw [sub_mul, mul_div_cancel₀ _ hb.ne']
  rw [he, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab), potential_scale w ha.le] at hl
  have ht := mul_le_mul_of_nonneg_left (h.potential_ge hw (integrable_of_height hk) (x/b))
    (sub_nonneg.mpr hab)
  have hu := potential_scale w hb.le (x/b)
  rw [mul_div_cancel₀ _ hb.ne'] at hu
  linarith only [(abs_le.mp hl).2,ht,hu]

namespace Certificate

variable {C V : ℝ → ℝ}

lemma profile_tail (h : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : 0 < potential w 1 0)
    (hf : (potential w 1 (4*potential w 1 0) - 4*potential w 1 0) / potential w 1 0 ≤ 0.000144)
    (hb : 0 < b) (hu : b*potential w 1 0 ≤ 1.25) {x : ℝ} (hx : 5 ≤ |x|) :
    potential w b x - |x| ≤ 0.00018 := by
  let K := potential w 1 0
  have hl := h.potential_lipschitz hw (integrable_of_height hk) b
  have ht := mul_le_mul_of_nonneg_left ((div_le_iff₀ hk).mp hf) hb.le
  have h₁ : b * (4*K) ≤ |x| := by unfold K; linarith only [hu,hx]
  rcases le_total 0 x with hp|hp
  · rw [abs_of_nonneg hp] at h₁ ⊢
    have hm := hl x (b*(4*K))
    rw [potential_scale w hb.le,abs_of_nonneg (sub_nonneg.mpr h₁)] at hm
    unfold K at hm
    linarith only [(abs_le.mp hm).2,ht,hu]
  rw [abs_of_nonpos hp] at h₁ ⊢
  have hm := hl x (b*(-(4*K)))
  rw [potential_scale w hb.le,h.potential_even,mul_neg,
    abs_of_nonpos (by linarith only [h₁] : x - -(b * (4*K)) ≤ 0)] at hm
  unfold K at hm
  linarith only [(abs_le.mp hm).2,ht,hu]

private lemma inner_point (ha : 1.24477 ≤ C 0) (hc : normalized C ≤ 0.157275766)
    (h : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : 0 < potential w 1 0)
    (hl : 0.159887609 ≤ normalized (potential w 1))
    (hb : C 0 ≤ b * potential w 1 0) :
    C (7*C 0/5) + 0.003251 < potential w b (7*C 0/5) := by
  have h₀ : 0 < C 0 := by linarith only [ha]
  let c := C 0 / potential w 1 0
  have hp : 0 < c := div_pos h₀ hk
  have he : c * potential w 1 0 = C 0 := div_mul_cancel₀ _ hk.ne'
  have hu := h.potential_mono hw hk hp ((div_le_iff₀ hk).mpr hb) (7*C 0/5)
  have hx : c * (7 * potential w 1 0 / 5) = 7*C 0/5 := by rw [← he]; ring
  have hy := potential_scale w hp.le (7 * potential w 1 0/5)
  rw [hx] at hy
  have ht := mul_le_mul_of_nonneg_left ((le_div_iff₀ hk).mp hl) hp.le
  linarith only [ht,he,(div_le_iff₀ h₀).mp hc,hu,hy,ha]

/-- Error in a spatial increment if the two Fourier curves differ by
at most 101/10⁹ on the interval [10⁻¹², 10⁵]. -/
def bandCost (x : ℝ) := 101/10^9 * |x| + 1/10^12 * x^2 + 4/10^5

/-- Only the centre and one interior height are needed from the comparison
with the curve at infinite colour. -/
structure TwoHeights (V C : ℝ → ℝ) : Prop where
  origin : |V 0 - C 0| ≤ 0.00156
  inner : |V (7*C 0/5) - C (7*C 0/5)| ≤ 0.00156

lemma TwoHeights.of_interval (ha : 1.24477 ≤ C 0) (hb : C 0 ≤ 1.245)
    (he : ∀ x ∈ Icc (0:ℝ) 1.8, |V x - C x| ≤ 0.00155) : TwoHeights V C :=
  ⟨(he 0 (by norm_num)).trans (by norm_num),
    (he _ (by constructor <;> linarith only [ha,hb])).trans (by norm_num)⟩

/-- A single pair of increments works for all scales. This allows the
trial scale to vary even during passage to a limit. -/
theorem separating_increments (ha : 1.24477 ≤ C 0) (hb : C 0 ≤ 1.245)
    (hc : normalized C ≤ 0.157275766)
    (h : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : 0 < potential w 1 0)
    (hl : 0.159887609 ≤ normalized (potential w 1))
    (hf : (potential w 1 (4*potential w 1 0) - 4*potential w 1 0) / potential w 1 0 ≤ 0.000144)
    (he : TwoHeights V C)
    (hs : 0 ≤ ∑ i, ∑ j, (V (Grid.point i-Grid.point j) - |Grid.point i-Grid.point j|)) :
    ∃ b x y : ℝ, 0 < b ∧
      V x - V 0 - (potential w b x - potential w b 0) < -bandCost x ∧
      bandCost y < V y - V 0 - (potential w b y - potential w b 0) := by
  have ⟨h₀,h₁⟩ := abs_le.mp he.origin
  let b := (V 0 + 0.00156) / potential w 1 0
  have hpos : 0 < b := div_pos (by linarith only [ha,h₀]) hk
  have hbk : b * potential w 1 0 = V 0 + 0.00156 := div_mul_cancel₀ _ hk.ne'
  have hb₀ : potential w b 0 = V 0 + 0.00156 := by
    rw [← hbk, ← potential_scale w hpos.le, mul_zero]
  let x := 7*C 0/5
  obtain ⟨y,hy,hy',hu⟩ := Grid.exists_distance (by linarith only [hb,h₁] : V 0 ≤ 1.25) hs
  refine ⟨b,x,y,hpos,?_,?_⟩
  · have hx : x ∈ Icc (0:ℝ) 1.8 := by
      unfold x
      constructor <;> linarith only [ha,hb]
    have ht := inner_point ha hc h hw hk hl (b:=b) (by linarith only [hbk,h₀])
    change V x - V 0 - (potential w b x - potential w b 0) < -bandCost x
    rw [bandCost, abs_of_nonneg hx.1]
    have hx₂ := pow_le_pow_left₀ hx.1 hx.2 2
    have hx' : V x - C x ≤ 0.00156 := (abs_le.mp he.inner).2
    linarith only [hx',hb₀,ht,hx.2,hx₂]
  have hr := profile_tail h hw hk hf hpos (by linarith only [hbk,h₁,hb]) hy
  have hy₂ := pow_le_pow_left₀ (abs_nonneg y) hy' 2
  rw [sq_abs] at hy₂
  unfold bandCost
  linarith only [hu,hr,hb₀,hy,hy₂,hy']

theorem reject_increments (ha : 1.24477 ≤ C 0) (hb : C 0 ≤ 1.245)
    (hc : normalized C ≤ 0.157275766)
    (h : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : 0 < potential w 1 0)
    (hl : 0.159887609 ≤ normalized (potential w 1))
    (hf : (potential w 1 (4*potential w 1 0) - 4*potential w 1 0) / potential w 1 0 ≤ 0.000144)
    (he : TwoHeights V C)
    (hs : 0 ≤ ∑ i, ∑ j, (V (Grid.point i-Grid.point j) - |Grid.point i-Grid.point j|))
    (hp : 0 < a)
    (ht : ∀ x : ℝ, |(V x - V 0) - (potential w a x - potential w a 0)| ≤ bandCost x) : False := by
  obtain ⟨b,x,y,hp',hx,hy⟩ := separating_increments ha hb hc h hw hk hl hf he hs
  have hm := integrable_of_height hk
  rcases le_total a b with hab|hab
  · linarith only [hx,h.increment_antitone hw hm hp.le hab x,(abs_le.mp (ht x)).1]
  linarith only [hy,h.increment_antitone hw hm hp'.le hab y,(abs_le.mp (ht y)).2]

theorem reject_eventually (ha : 1.24477 ≤ C 0) (hb : C 0 ≤ 1.245)
    (hc : normalized C ≤ 0.157275766)
    (h : Shape w) (hw : ∀ y, 0 ≤ w y) (hk : 0 < potential w 1 0)
    (hl : 0.159887609 ≤ normalized (potential w 1))
    (hf : (potential w 1 (4*potential w 1 0) - 4*potential w 1 0) / potential w 1 0 ≤ 0.000144)
    (he : TwoHeights V C)
    (hs : 0 ≤ ∑ i, ∑ j, (V (Grid.point i-Grid.point j) - |Grid.point i-Grid.point j|))
    {ι : Type*} {l : Filter ι} {U : ι → ℝ → ℝ}
    (ht : ∀ x, Tendsto (fun i => U i x) l (𝓝 (V x - V 0))) :
    ∀ᶠ i in l, ∀ a : ℝ, 0 < a →
      ¬ ∀ x, |U i x - (potential w a x - potential w a 0)| ≤ bandCost x := by
  obtain ⟨b,x,y,hp',hx,hy⟩ := separating_increments ha hb hc h hw hk hl hf he hs
  have hm := integrable_of_height hk
  filter_upwards [((ht x).sub_const _).eventually (gt_mem_nhds hx),
    ((ht y).sub_const _).eventually (lt_mem_nhds hy)] with i h₁ h₂
  intro a hp hu
  rcases le_total a b with hab|hab
  · linarith only [h₁,h.increment_antitone hw hm hp.le hab x,(abs_le.mp (hu x)).1]
  linarith only [h₂,h.increment_antitone hw hm hp'.le hab y,(abs_le.mp (hu y)).2]

end Certificate

end Kpz.Profile.UniformColour
