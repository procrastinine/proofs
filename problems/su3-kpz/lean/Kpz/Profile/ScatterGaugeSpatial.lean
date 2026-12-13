import Kpz.Profile.ScatterGaugeAllocation
import Kpz.Profile.ScatterGaugeAccuracy

/-!
# Uniform approximation of translations by finite products

The same collection of widths and multiplicities works for all
small positive rapidities, all colours and every change of spectral
origin in the specified interval. The error controls the full cut
norm rather than a single momentum or a bounded momentum range.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily
open scoped ProbabilityTheory
namespace Kpz.Profile.Gauge
open Scatter Cut Cut.Contact Cut.Contact.Scales Optical

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {n d m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {α : Type} [Fintype α] {N δ t Z H T : ℝ}

namespace Ruler.Sample

variable {P : Ruler d m Z δ} (A : P.Sample α) (ht : t ∈ Icc (0:ℝ) 1)
  (hn : 0 < N) (hs : ∀ i, 1 ≤ δ*(N*P.width i))

include ht hn hs

lemma amount_error (hd : 2 ≤ d) :
    |amount (A.marks hd N t) A.exponent - Z*N^2| ≤ ((d:ℝ)+4)*δ*Z*N^2 := by
  have hm : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := P.levels;omega)
  have he : Z*N^2 = ∑ _i : Fin m, Z*N^2/m := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ hm]
  unfold amount
  nth_rw 1 [he]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ => (A.mass_level ht hn hs hd i).2).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

lemma approximation (hd : 2 ≤ d) (hT : 0 < T) (hT' : T ≤ N^2)
    (k : Fin n) (J : JointRows hS (S.V.T k) (normalizedProbe (S.V.T k)) κ) :
    let F := multiplier J (A.marks hd N t) A.exponent
    let G := Gauge.offset (Ω := Ω) (Z*N^2)
    Integrable (cutDensity F G) (brillouin ⊗ₘ κ) ∧
    cutVariance N κ F G ≤ spatialError d n Z T δ (1/m) (1/N^2) := by
  have h := A.widths ht hn hs
  have he := h.scales hd P.levels (fun i => (A.mass_level ht hn hs hd i).1)
  have hi := cut_translation P.levels hn hT hT' he (by positivity : 0 ≤ 2*(N*δ)^2)
    (h.bound hd) (A.amount_error ht hn hs hd) k J
  rw [show 2*(N*δ)^2/N^2 = 2*δ^2 by field_simp] at hi
  exact hi

end Ruler.Sample

theorem spatial_increment (d n : ℕ) [NeZero d] (hd : 2 ≤ d)
    {η ε : ℝ} (hz : 0 < Z) (hη : 0 < η) (he : 0 < ε) :
    ∃ (m : ℕ) (δ : ℝ) (P : Ruler d m Z δ), δ ≤ η ∧ ∀ᶠ N : ℝ in atTop,
      ∀ {α : Type} [Fintype α] (A : P.Sample α) (t : ℝ), t ∈ Icc (0:ℝ) 1 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
        {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S} (k : Fin n)
        (J : JointRows hS (S.V.T k) (normalizedProbe (S.V.T k)) κ),
      let F := multiplier J (A.marks hd N t) A.exponent
      let G := Gauge.offset (Ω := Ω) (Z*N^2)
      Integrable (cutDensity F G) (brillouin ⊗ₘ κ) ∧ cutVariance N κ F G < ε := by
  obtain ⟨m,δ,T,hm,hδ,hh,hs,ht,hu⟩ := spatial_parameters d n Z he hη
  obtain ⟨P⟩ := Ruler.exists_ruler d hm hz hδ hs
  refine ⟨m,δ,P,hh,?_⟩
  filter_upwards [hu,P.eventually,eventually_gt_atTop (0:ℝ)] with N hN hs' hn
  intro α _ A t h₀ Ω _ κ _ S hS k J
  obtain ⟨hi,hv⟩ := A.approximation h₀ hn hs' hd ht hN.1 k J
  exact ⟨hi,hv.trans_lt hN.2⟩

end Kpz.Profile.Gauge
