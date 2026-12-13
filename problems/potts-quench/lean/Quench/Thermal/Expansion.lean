module

public import Quench.Thermal.MidpointCriterion

/-!
# Positive spatial transfers on the lattice

The pair at zero angle controls every spatial Laplace transform.
At distance s choose the last lattice point no farther than s. Once
that point has positive index, the lattice regularization gives the
same order s⁻ᵇ uniformly over finer lattices.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real

namespace Quench.Thermal

structure Expansion (ν : ℕ → Measure Lab) (ρ : ℕ → Measure Transfer) (N : ℕ → ℝ) : Prop where
  finite : ∀ i, ∀ j : ℤ, 0 < j → Integrable (transferHeat (j/N i)) (ρ i)
  represents : ∀ i, ∀ j : ℤ, 0 < j → ∀ θ ∈ Icc 0 (2*π),
    spatial (ρ i) θ ↑((j:ℝ)/N i) = ↑(pair (ν i) (j/N i) θ)

def NormalizedModes (σ : ℕ → ℝ → FiniteMeasure ℝ) :=
  ∀ i, (σ i 0 : Measure ℝ).real univ = 1

variable {ν : ℕ → Measure Lab} {σ : ℕ → ℝ → FiniteMeasure ℝ}
    {N : ℕ → ℝ} {A c b s t : ℝ} {ρ : ℕ → Measure Transfer} {τ : Measure Transfer}

theorem Expansion.subsequence (h : Expansion ν ρ N) (φ : ℕ → ℕ) :
    Expansion (ν ∘ φ) (ρ ∘ φ) (N ∘ φ) :=
  ⟨fun i => h.finite (φ i),fun i => h.represents (φ i)⟩

theorem transferHeat_positive (s : ℝ) : PositiveWeight (transferHeat s) :=
  ⟨by unfold transferHeat decay;fun_prop,fun _ => decay_pos _ _⟩

theorem transferHeat_anti (h : s ≤ t) (p : Transfer) :
    transferHeat t p ≤ transferHeat s p := by
  unfold transferHeat decay
  rw [Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (neg_le_neg h) p.1.coe_nonneg

theorem transferHeat_integrable (h : s ≤ t) (hi : Integrable (transferHeat s) τ) :
    Integrable (transferHeat t) τ := by
  refine hi.mono' (transferHeat_positive t).continuous.aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_of_nonneg ((transferHeat_positive t).pos p).le]
  exact transferHeat_anti h p

theorem spatial_zero (τ : Measure Transfer) (s : ℝ) :
    spatial τ 0 s = ↑(∫ p, transferHeat s p ∂τ) := by
  rw [spatial,← integral_complex_ofReal]
  simp [transferHeat,transferWave,decay]

theorem Expansion.heat (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hs : 0 < s) (i : ℕ) (hi : 1 ≤ s * N i) :
    Integrable (transferHeat s) (ρ i) ∧
      (∫ p, transferHeat s p ∂ρ i) ≤ A * (min 1 s) ^ (-b) := by
  let j := site (N i) s
  have hj : 0 < j := Int.floor_pos.mpr hi
  have hn := h.pos i
  have hr : 0 < sitePoint (N i) s := div_pos (Int.cast_pos.mpr hj) hn
  have hu := sitePoint_le hn s
  have ht : Integrable (transferHeat (sitePoint (N i) s)) (ρ i) := e.finite i j hj
  have hm := transferHeat_integrable hu ht
  have he : (∫ p, transferHeat (sitePoint (N i) s) p ∂ρ i) =
      pair (ν i) (sitePoint (N i) s) 0 :=
    ofReal_injective ((spatial_zero _ _).symm.trans
      (e.represents i j hj 0 ⟨le_rfl,by positivity⟩))
  refine ⟨hm,(integral_mono hm ht (transferHeat_anti hu)).trans ?_⟩
  rw [he]
  refine (le_abs_self _).trans ((h.bound i j 0 ⟨le_rfl,by positivity⟩).trans ?_)
  change envelope A c b (N i) (sitePoint (N i) s) 0 ≤ _
  rw [envelope,width_left Real.pi_pos.le,abs_of_pos hr,add_zero]
  have hp := h.amplitude
  have hl : Real.exp (-c*sitePoint (N i) s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.rate.le) hr.le)
  exact mul_le_mul (mul_le_of_le_one_right hp.le hl)
    (Real.rpow_le_rpow_of_nonpos (lt_min one_pos hs)
      (min_le_min le_rfl (lt_sitePoint hn s).le) (neg_nonpos.mpr h.exponent))
    (by positivity) hp.le

theorem Expansion.eventually_heat (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (hs : 0 < s) :
    ∀ᶠ i in atTop, Integrable (transferHeat s) (ρ i) ∧
      (∫ p, transferHeat s p ∂ρ i) ≤ A * (min 1 s) ^ (-b) := by
  filter_upwards [h.diverges.eventually (eventually_ge_atTop (1/s))] with i hi
  exact e.heat h hs i (by rw [mul_comm];exact (div_le_iff₀ hs).mp hi)

theorem Expansion.limit_growth (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    [IsFiniteMeasureOnCompacts τ] (hl : CompactLimit ρ atTop τ) : TransferGrowth τ b := by
  have hh (s : ℝ) (hs : 0 < s) :=
    hl.bound 0 (transferHeat_positive s).continuous (fun p => (decay_pos _ _).le)
      (e.eventually_heat h hs)
  refine ⟨fun s hs => (hh s hs).1,A,h.amplitude.le,fun s hs hu => ?_⟩
  have hv := (hh s hs).2
  rw [min_eq_right hu,Real.rpow_neg hs.le] at hv
  rw [← div_eq_mul_inv] at hv
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hs b)).mp hv

theorem Expansion.compacts (e : Expansion ν ρ N) (h : Chain ν σ N A c b)
    (i : ℕ) : IsFiniteMeasureOnCompacts (ρ i) :=
  (transferHeat_positive _).finiteOnCompacts (e.heat h one_pos i (by simpa using h.scale i)).1

theorem Expansion.extract (e : Expansion ν ρ N) (h : Chain ν σ N A c b) :
    ∃ τ : Measure Transfer, IsFiniteMeasureOnCompacts τ ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ CompactLimit (ρ ∘ φ) atTop τ := by
  have hh (i : ℕ) := e.heat h one_pos i (by simpa using h.scale i)
  exact (transferHeat_positive 1).extract 0 (fun i => (hh i).1) h.amplitude
    (fun i => by simpa using (hh i).2)

end Quench.Thermal
end
