module

public import Kpz.Profile.WaveSchurRectangle
public import Kpz.Profile.WaveUniformModulus
public import Kpz.Profile.WaveReferenceRatio

/-!
# The two reference heights for the colour comparison
-/

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Kpz.Profile.Schur.Rectangle

open UniformColour.Certificate

variable {x u : ℝ}


open UniformColour ComplexKernel

/-- The reference height is the long-rectangle variance in spatial units. -/
def colour (x : ℝ) := limUnder (𝓝[>] (0:ℝ)) (fun u => measurement u x)

private lemma in_range (hx : x ∈ Icc (0:ℝ) 1.8) : x ∈ Icc (0:ℝ) 5 :=
  ⟨hx.1,hx.2.trans (by norm_num)⟩

theorem colour_limit (hx : x ∈ Icc (0:ℝ) 1.8) :
    Tendsto (fun u => measurement u x) (𝓝[>] 0) (𝓝 (colour x)) := by
  obtain ⟨_,_,h⟩ := integral_limit (in_range hx)
  rwa [colour,h.limUnder_eq]

theorem colour_nonneg (hx : x ∈ Icc (0:ℝ) 1.8) : 0 ≤ colour x := by
  let R := ray (in_range hx) (Ultrafilter.of toward) (Ultrafilter.of_le toward)
  have hm : map (fun v : Steps => (v:ℝ)) toward = 𝓝[>] (0:ℝ) :=
    map_comap_of_mem step_range
  have hc := colour_limit hx
  rw [← hm,tendsto_map'_iff] at hc
  have h : colour x = 2*R.a :=
    tendsto_nhds_unique (hc.mono_left (Ultrafilter.of_le toward))
      (limit_ray (in_range hx) _ (Ultrafilter.of_le toward))
  rw [h]
  exact mul_nonneg (by norm_num) (ge_of_tendsto R.area_limit
    (.of_forall fun _ => Ray.area_nonneg _ _))

theorem colour_integral_wide (hx : x ∈ Icc (0:ℝ) 5) :
    Painleve.ReferenceIntegral 0 (x/2) (colour x/2) := by
  obtain ⟨a,h,h'⟩ := integral_limit hx
  rwa [colour,h'.limUnder_eq,mul_div_cancel_left₀ a (by norm_num : (2:ℝ) ≠ 0)]

theorem colour_integral (hx : x ∈ Icc (0:ℝ) 1.8) :
    Painleve.ReferenceIntegral 0 (x/2) (colour x/2) :=
  colour_integral_wide (in_range hx)

theorem colour_law : Reference.ColourLaw colour := by
  intro y hy
  have hx : 2*y ∈ Icc (0:ℝ) 5 :=
    ⟨mul_nonneg (by norm_num) hy.1,by linarith only [hy.2]⟩
  simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using colour_integral_wide hx

theorem origin : 1.2447709384626 ≤ colour 0 ∧ colour 0 ≤ 1.2447709384632 := by
  have h := colour_integral (x:=0) (by norm_num)
  rw [zero_div] at h
  obtain ⟨ha,hb⟩ := abs_le.mp (Painleve.ColourZero.height h)
  constructor <;> linarith only [ha,hb]

theorem inner_mem : 7*colour 0/5 ∈ Icc (0:ℝ) 1.8 := by
  constructor <;> linarith only [origin.1,origin.2]

theorem both (x : ℝ) (hx : x = 0 ∨ x = 7*colour 0/5) :
    Tendsto (fun u => measurement u x) (𝓝[>] 0) (𝓝 (colour x)) := by
  apply colour_limit
  rcases hx with rfl|rfl
  · norm_num
  · exact inner_mem

variable {S : ℕ → Type*} [∀ d, MeasurableSpace (S d)] {D : ∀ d, Cut (S d)}

theorem inner (he : Effective D measurement) :
    normalized colour ≤ 0.157275766 := by
  let y := (871339656924003:ℝ) / 1000000000000000
  let z := 7*colour 0/5
  have hy : 2*y ∈ Icc (0:ℝ) 1.8 := by norm_num [y]
  have hc := colour_integral hy
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
  have hu := (abs_le.mp (Painleve.ColourInner.height hc)).2
  have ht := he.limit (x:=2*y) (by norm_num [y]) (colour_limit hy)
    (by linarith only [hu])
  have hδ : |z-2*y| ≤ 6/10^13 := by
    unfold z y
    exact abs_le.mpr ⟨by linarith only [origin.1],by linarith only [origin.2]⟩
  have hb : ∀ᶠ n : ℕ in atTop, (D n).limitNorm z^2 ≤ 1.93845161625 := by
    filter_upwards [eventually_ge_atTop (10^(250:ℕ):ℕ),
      ht.eventually (gt_mem_nhds (by linarith only [hu] : colour (2*y) < 1.938451616198))]
      with n hn hn'
    have hg : Large n := Threshold.of_nat hn
    have hh := Clock.modulus (he.measurable n hg) (he.scale n hg) (he.cost n hg)
      (he.finite n hg) (2*y) (z-2*y) 40
    rw [add_sub_cancel] at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh,hδ,hn']
  have hz := he.bounded_limit (x:=z) ⟨inner_mem.1,by unfold z; linarith only [origin.2]⟩
    (colour_limit inner_mem) (hb.mono fun _ h => h.trans (by norm_num))
  have h₀ : 0 < colour 0 := by linarith only [origin.1]
  rw [normalized,div_le_iff₀ h₀]
  have hm := le_of_tendsto hz hb
  unfold z at hm
  linarith only [hm,origin.1]

end Kpz.Profile.Schur.Rectangle

