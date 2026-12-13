module

public import Quench.Three.Charge.Limit
public import Quench.Three.Spin.FourierLimit

/-!
# A two-point lower bound from colour projection

At fixed aspect ratio the two charged levels give an explicit lower
bound on the charged partition function. Positivity of the ordinary
correlation permits this replacement in the seam comparison.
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

variable [∀ i, NeZero (N i)] {R : ∀ i, CycleBasis (N i)}
  (h : Dilation.Realization v (fun i => (R i).toRowSpectrum) f w)

include h

theorem finite_charge_bound [∀ i, NeZero (M i)]
    {p : ∀ i, Fin (M i)} {q : ∀ i, Fin (N i)}
    (hx : 0 < x) (hy : 0 < y)
    (ht : Ratio v M N (x+y)) (hp : Ratio v (fun i => (p i).val) N y)
    (hq : Ratio v (fun i => (q i).val) N (θ/(2*π))) (he : 0 < ε) :
    2*(exp (-((x+y)*D₀))-ε) * (exteriorPair w x y θ).re ≤
      (exteriorPair (chargeWeights w) x y θ).re * torusLimit (x+y) := by
  have ht' := ht.subtract hp (by linarith)
  rw [add_sub_cancel_right] at ht'
  have hc := projected_limit h hx hy ht' hp hq
  have hu := (h.weights.angular_limit h.large h.basis (.of_forall h.positive) h.axisBound
    ht' hx hp hy hq).2
  have hi := full_size_limit R h.large ht (add_pos hx hy)
  refine le_of_tendsto_of_tendsto
    (((Complex.continuous_re.tendsto _).comp hu).const_mul _)
    (((Complex.continuous_re.tendsto _).comp hc).mul hi) ?_
  filter_upwards [doublet_size_lower R h.large ht (add_pos hx hy) he] with i hh
  simp only [Function.comp_apply]
  rw [signal_sum (R i).unit _ _ (p i) (q i),charged_sum (R i) _ _ (p i) (q i),
    ← Complex.ofReal_div,Complex.ofReal_re,Complex.ofReal_re,← mul_div_assoc,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hh (SpinTorus.correlation_nonneg calibrated h.centered _ _)).trans
      (charge_dominates h.centered _ _)) (h.positive i).le

theorem charge_bound (hx : 0 < x) (hy : 0 < y) (hs : θ/(2*π) ∈ Set.Ico 0 1) :
    2*exp (-((x+y)*D₀)) * (exteriorPair w x y θ).re ≤
      (exteriorPair (chargeWeights w) x y θ).re * torusLimit (x+y) := by
  obtain ⟨M,hM,hM'⟩ := always_positive (Contact.width_large h.large (add_pos hx hy))
  have ht := ratio_congr (Contact.width_ratio h.large (add_pos hx hy)) hM'
  obtain ⟨p,hp⟩ := Dilation.mark_ratio h.large ht (show y ∈ Set.Ioo 0 (x+y) from
    ⟨hy,by linarith⟩)
  have hh : ∃ q : ∀ i, Fin (N i), Ratio v (fun i => (q i).val) N (θ/(2*π)) := by
    rcases hs.1.eq_or_lt with he|he
    · refine ⟨fun i => 0,?_⟩
      rw [← he,Ratio]
      simp
    exact Dilation.mark_ratio h.large (ratio_self h.large) ⟨he,hs.2⟩
  obtain ⟨q,hq⟩ := hh
  have hu : Continuous (fun z => 2*(exp (-((x+y)*D₀))-z) * (exteriorPair w x y θ).re) :=
    by fun_prop
  have h₀ := (hu.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [sub_zero] at h₀
  refine le_of_tendsto h₀ ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact finite_charge_bound h hx hy ht hp hq hε

end Quench.Potts.Three.Magnetic
