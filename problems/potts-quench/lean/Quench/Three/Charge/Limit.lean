module

public import Quench.Three.Charge.Trace
public import Quench.Three.TorusTail
public import Quench.Three.Spin.Doublet

/-!
# Charged and uncharged traces on long finite rectangles

The charged projection is constant on every fixed spectral window
once the circumference is large. This identifies the full projected
spin trace at any aspect ratio. In the partition function it suffices
to retain the two states of the lowest charged level.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Matrix Real Filter Topology SpinTorus Spectral RowSpectrum Quench.Potts.Three.Modular
open Quench.Potts.Three.Magnetic.Dilation (bottom sector)
open Contact (Ratio)

local notation "γ₀" => (26/25:ℝ)
local notation "D₀" => (2*π/15:ℝ)

variable {n m : ℕ} {f : Colour → ℝ}

local notation "X" => (Fin n → Colour)
local notation "U" => SpinTorus.transfer Colour n (SpinTorus.scale normalization) (bond ell)

variable {ι : Type} {l : Filter ι} {v : Ultrafilter ι} {N M T L J : ι → ℕ}
  {x y θ ε : ℝ} {w : Weights}

def chargeWeights (w : Weights) (p : Label × Label) :=
  if p.1.Neutral then 0 else w p

def exteriorPair (w : Weights) (x y θ : ℝ) :=
  ∑' p, (w p:ℂ) * bareWave x y θ p

theorem magnetic_rate : (bottom 2).rate = D₀ := by
  norm_num [bottom,Label.rate,Label.height,number];ring

theorem full_size_limit [l.NeBot] (R : ∀ i, CycleBasis (N i))
    (hn : Tendsto N l atTop) (hm : Ratio l M N x) (hx : 0 < x) :
    Tendsto (fun i => unmarked Colour (SpinTorus.scale normalization) (bond ell) (N i) (M i))
      l (𝓝 (torusLimit x)) := by
  obtain ⟨H⟩ := Three.torus
  have ht := H.tilt_all calibrated (fun i => (R i).toRowSpectrum) hn
    (ratio_large hn hm hx) hx hm (w := 0) (by simpa using H.positive.le) (by norm_num)
  have hd := Modular.thermal_limit (fun i => (R i).toRowSpectrum) hn hx (w := 0) (by norm_num)
  have he := ht.add hd
  simp only [sub_add_cancel,zero_add,obliquePoint,Complex.ofReal_zero,zero_mul,add_zero] at he
  simpa only [trace_bulk calibrated,torusLimit] using he

theorem doublet_size_lower (R : ∀ i, CycleBasis (N i))
    (hn : Tendsto N l atTop) (hm : Ratio l M N x) (hx : 0 < x) (he : 0 < ε) :
    ∀ᶠ i in l, 2*(exp (-(x*D₀))-ε) ≤ chargedTotal (N i) (M i) := by
  have hw := window_power (bottom 2) (fun i => (R i).toRowSpectrum) hn hm hx he
  filter_upwards [hw,hn.eventually doublet_indices,hn.eventually Three.multiplicity,
    hn.eventually (bottom 2).matching_sector] with i hi h₁ h₂ h₃
  let S := (R i).toRowSpectrum
  have hc : #(Modular.window S (bottom 2)) = 2 := by
    rw [S.energy_dimension] at h₂
    rw [show Modular.window S (bottom 2) = _ from h₁ S]
    exact h₂
  have h' : ¬(bottom 2).Neutral := by norm_num [bottom,Label.Neutral]
  rw [charged_total (R i)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (Modular.window S (bottom 2)))
    fun j _ _ => ite_nonneg le_rfl (pow_nonneg (S.base_nonneg _ _) _))
  rw [show 2*(exp (-(x*D₀))-ε) =
      ∑ _j ∈ Modular.window S (bottom 2), (exp (-(x*D₀))-ε) by rw [sum_const,hc];simp [two_mul]]
  refine sum_le_sum fun j hj => ?_
  have hg := h₃ ((R i).level j) ((mem_window _ _ _).mp hj)
  rw [ite_eq_right (mt hg.mp h')]
  have hh := (abs_le.mp (hi j hj)).1
  rw [magnetic_rate] at hh
  exact sub_le_iff_le_add'.mpr (by linarith only [hh])

variable [∀ i, NeZero (N i)] {R : ∀ i, CycleBasis (N i)}
  (h : Dilation.Realization v (fun i => (R i).toRowSpectrum) f w)

include h

theorem projected_limit (hx : 0 < x) (hy : 0 < y)
    (ht : Ratio v T N x) (hu : Ratio v L N y) (hj : Ratio v J N (θ/(2*π))) :
    Tendsto (fun i => ∑ q, chargedSignal (R i) f (ceiling f γ₀ (N i)) (T i) (L i) (J i) q)
      v (𝓝 (exteriorPair (chargeWeights w) x y θ)) := by
  let S := fun i => (R i).toRowSpectrum
  refine (packed_limit h.large h.basis (.of_forall h.positive) h.axisBound ht hx hu hy
    _ _ (.of_forall fun i q => charged_norm _ _ (h.positive i) _ _ _ q) ?_).2
  intro p
  have he : ∀ᶠ i in v, ∀ q ∈ cell (S i) p, chargedSignal (R i) f (ceiling f γ₀ (N i))
      (T i) (L i) (J i) q = if p.1.Neutral then 0 else
      signal (S i) f (ceiling f γ₀ (N i)) (T i) (L i) (J i) q := by
    filter_upwards [h.large.eventually p.1.matching_sector] with i hi
    intro q hq
    have hh := hi ((R i).level q.1)
      ((mem_window (S i) p.1 _).mp (mem_product.mp hq).1)
    rw [chargedSignal,hh]
  by_cases hp : p.1.Neutral
  · simp only [chargeWeights,ite_eq_left hp,Complex.ofReal_zero,zero_mul]
    refine tendsto_const_nhds.congr' (he.mono fun i hi => ?_)
    simpa only [ite_eq_left hp,sum_const_zero] using (sum_congr rfl hi).symm
  simp only [chargeWeights,ite_eq_right hp]
  refine (h.weights.signal_limit (.of_forall h.positive) h.large ht hx hu hy hj p).congr'
    (he.mono fun i hi => ?_)
  simpa only [ite_eq_right hp] using (sum_congr rfl hi).symm

end Quench.Potts.Three.Magnetic
