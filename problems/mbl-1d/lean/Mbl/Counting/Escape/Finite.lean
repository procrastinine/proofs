module

public import Mbl.Counting.Escape.Law

/-!
# Fixed ranges of the transfer distribution

The limiting coefficients form a subprobability law. Vanishing of
the conserved projection of the zero label is equivalent to escape
from every finite set. A positive lower bound along arbitrarily late
observation windows already implies that the zero label itself has
positive limiting weight.
-/

@[expose] public section

noncomputable section

namespace Mbl.Counting.Escape

open Finset MeasureTheory Filter Mbl.Limits
open Mbl.LateTime (mean mean_finsetSum)
open scoped Topology InnerProductSpace

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [AddGroup G] {D : Dynamics E} {e : G → E} {p : ℝ → G → ℝ}

/-- The probability of a finite range at time t. -/
def event (p : ℝ → G → ℝ) (S : Finset G) (t : ℝ) := ∑ k ∈ S, p t k

/-- Total weight left on the group after averaging in time. -/
def mass (D : Dynamics E) (e : G → E) := ∑' k, g D e k

/-- Positive mass in some fixed finite range along arbitrarily late
windows of the indicated type. -/
def Retains (W : (ℝ → ℝ) → ℝ → ℝ) (p : ℝ → G → ℝ) : Prop :=
  ∃ S : Finset G, ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ T in atTop, δ ≤ W (event p S) T

/-- Vanishing of the probability of each fixed finite range. -/
def Escapes (W : (ℝ → ℝ) → ℝ → ℝ) (p : ℝ → G → ℝ) : Prop :=
  ∀ S : Finset G, Tendsto (W (event p S)) atTop (𝓝 0)

namespace Law

variable (h : Law D e p)

include h

theorem mean_event (S : Finset G) :
    Tendsto (mean (event p S)) atTop (𝓝 (∑ k ∈ S, g D e k)) := by
  have hs := tendsto_finsetSum S (fun k _ => h.mean_limit k)
  exact hs.congr' (Eventually.of_forall fun T =>
    (mean_finsetSum (f := fun k t => p t k) S h.continuous T).symm)

theorem triangular_event (S : Finset G) :
    Tendsto (triangular (event p S)) atTop (𝓝 (∑ k ∈ S, g D e k)) :=
  triangular_of_mean (h.continuous_sum S) (h.mean_event S)

/-- Bounds on the same event are inherited by its limiting weight. -/
theorem event_lower (S : Finset G) {b : ℝ} (hb : ∀ t : ℝ, b ≤ event p S t) :
    b ≤ ∑ k ∈ S, g D e k := by
  refine ge_of_tendsto (h.mean_event S) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  rw [mean,smul_eq_mul,le_inv_mul_iff₀ ht]
  have he := intervalIntegral.integral_mono (μ := volume) (f := fun _ => b) ht.le
    intervalIntegrable_const
    ((h.continuous_sum S).intervalIntegrable 0 T) hb
  rwa [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at he

theorem sum_le_one (S : Finset G) : ∑ k ∈ S, g D e k ≤ 1 := by
  refine le_of_tendsto (h.mean_event S) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T ht
  rw [mean,smul_eq_mul,inv_mul_le_iff₀ ht]
  have he := intervalIntegral.integral_mono (μ := volume) (g := fun _ => 1) ht.le
    ((h.continuous_sum S).intervalIntegrable 0 T)
    intervalIntegrable_const (fun t => h.bound t S)
  rwa [intervalIntegral.integral_const,smul_eq_mul,sub_zero] at he

theorem summable : Summable (g D e) := summable_of_sum_le h.g_nonneg h.sum_le_one

theorem sum_le_mass (S : Finset G) : ∑ k ∈ S, g D e k ≤ mass D e :=
  h.summable.sum_le_tsum S (fun k _ => h.g_nonneg k)

theorem mass_le_one : mass D e ≤ 1 := h.summable.tsum_le_of_sum_le h.sum_le_one

/-- A finite range of r possible transfers captures at most r times
the limiting probability of zero transfer. -/
theorem sum_le_return (S : Finset G) : ∑ k ∈ S, g D e k ≤ S.card * g D e 0 := by
  simpa only [sum_const,nsmul_eq_mul] using
    sum_le_sum (s := S) (fun k _ => h.g_le_return k)

theorem mass_zero_iff : mass D e = 0 ↔ g D e 0 = 0 := by
  constructor
  · intro hm
    have hh := h.sum_le_mass {0}
    rw [hm,sum_singleton] at hh
    exact le_antisymm hh (h.g_nonneg _)
  · intro hg
    have hz : g D e = 0 := funext fun k =>
      le_antisymm ((h.g_le_return k).trans_eq hg) (h.g_nonneg k)
    rw [mass,hz]
    simp

theorem mass_pos_iff : 0 < mass D e ↔ 0 < g D e 0 := by
  have hh := h.sum_le_mass {0}
  rw [sum_singleton] at hh
  exact ⟨fun ha => (h.g_nonneg _).lt_of_ne
    (fun he => ha.ne' (h.mass_zero_iff.mpr he.symm)),fun ha => ha.trans_le hh⟩

variable {W : (ℝ → ℝ) → ℝ → ℝ}

private theorem retains_iff
    (hw : ∀ S : Finset G, Tendsto (W (event p S)) atTop (𝓝 (∑ k ∈ S, g D e k))) :
    Retains W p ↔ 0 < g D e 0 := by
  constructor
  · rintro ⟨S,δ,hδ,ht⟩
    have hg := ge_of_tendsto_of_frequently (hw S) ht
    exact h.mass_pos_iff.mp (hδ.trans_le (hg.trans (h.sum_le_mass S)))
  · intro hg
    have ht := hw {0}
    rw [sum_singleton] at ht
    exact ⟨{0},_,half_pos hg,(ht.eventually_const_lt (half_lt_self hg)).frequently.mono
      (fun _ h => h.le)⟩

private theorem escapes_iff
    (hw : ∀ S : Finset G, Tendsto (W (event p S)) atTop (𝓝 (∑ k ∈ S, g D e k))) :
    Escapes W p ↔ g D e 0 = 0 := by
  constructor
  · intro he
    simpa only [sum_singleton] using tendsto_nhds_unique (hw {0}) (he {0})
  · intro hg S
    have ht := h.sum_le_return S
    rw [hg,mul_zero] at ht
    simpa only [le_antisymm ht (sum_nonneg (fun k _ => h.g_nonneg k))] using hw S

theorem mean_retains_iff : Retains mean p ↔ 0 < g D e 0 := h.retains_iff h.mean_event

theorem triangular_retains_iff : Retains triangular p ↔ 0 < g D e 0 :=
  h.retains_iff h.triangular_event

theorem mean_escapes_iff : Escapes mean p ↔ g D e 0 = 0 := h.escapes_iff h.mean_event

theorem triangular_escapes_iff : Escapes triangular p ↔ g D e 0 = 0 :=
  h.escapes_iff h.triangular_event

end Law

end Mbl.Counting.Escape
