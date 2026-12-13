module

public import Quench.Potts.Marks.Tails
public import Quench.Three.Spin.TableLimit

/-!
# Uniform bounds on vertical spin correlations

The finite pointwise estimate yields a bound for the positive
trace in the direction of time. It grows at most exponentially
when the larger side increases with the smaller scales fixed.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus FK Spectral RowSpectrum

variable {f : Colour → ℝ} {γ ζ r B : ℝ} {ι : Type*}
  {l : Filter ι} {N n : ι → ℕ} [∀ i, NeZero (n i)]

def verticalBound (U u c b : ℝ) := U * exp (4*b) * exp (4*b/c) * (1/c)^u

theorem verticalBound_pos {U c : ℝ} (hU : 0 < U) (hc : 0 < c) (u b : ℝ) :
    0 < verticalBound U u c b := by unfold verticalBound; positivity

theorem Reference.axis (h : Reference f γ ζ) :
    ∃ U : ℝ, 0 < U ∧ ∀ (N n t s : ℕ) [NeZero n] (c b : ℝ), 0 < N → 0 < c → 0 < b →
      c*N ≤ n → c*N ≤ t → c*N ≤ s → (n:ℝ) ≤ b*N → (t:ℝ)+s ≤ b*N →
        SpinTorus.axis normalization f n t s ≤ verticalBound U (ζ+γ) c b * ceiling f γ N := by
  obtain ⟨U,hU,hp⟩ := ceiling_point h.record_exp h.decay_exp h.subcritical
  refine ⟨U,hU,fun N n t s _ c b hN hc hb hn ht hs hu hv => ?_⟩
  have hs' : 0 < s := by exact_mod_cast (show 0 < c*N by positivity).trans_le hs
  let : NeZero (t+s) := ⟨by omega⟩
  let i : Fin (t+s) := ⟨t,by omega⟩
  have h₁ : c*N ≤ (↑(min n (t+s)):ℝ) := by
    rw [Nat.cast_min,Nat.cast_add]
    exact le_min hn (by linarith)
  have h₂ : (↑(max n (t+s)):ℝ) ≤ b*N := by
    rw [Nat.cast_max,Nat.cast_add]
    exact max_le hu hv
  have hx := hp f h.centred h.unit N hN n (t+s) c b hc hb h₁ h₂ i (0:Fin n)
  rw [correlation,axis_point,show i.val = t by rfl,Nat.add_sub_cancel_left] at hx
  have h₃ : c*N ≤ (↑(max (span i) (span (0:Fin n))+1:ℕ):ℝ) := by
    have hl : c*N ≤ (span i:ℝ) := by
      rw [span,show i.val=t by rfl,Nat.add_sub_cancel_left,Nat.cast_min]
      exact le_min ht hs
    exact hl.trans (Nat.cast_le.mpr (by omega))
  have h₄ := ceiling_pos h.centred h.unit γ hN
  have h₅ : (N:ℝ)/(max (span i) (span (0:Fin n))+1:ℕ) ≤ 1/c := by
    rw [div_le_div_iff₀ (by positivity) hc,one_mul,mul_comm]
    exact h₃
  exact (le_abs_self _).trans (hx.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) h₅ h.positive)
      (by positivity)) h₄.le))

theorem Reference.axisBound (h : Reference f γ ζ)
    (hN : Tendsto N l atTop) (hr : 0 < r) (hB : 0 < B)
    (hr' : ∀ᶠ i in l, r*N i ≤ n i) (hB' : ∀ᶠ i in l, (n i:ℝ) ≤ B*N i) :
    AxisBound l normalization f n (fun i => ceiling f γ (N i)) := by
  obtain ⟨U,hU,hp⟩ := h.axis
  intro c b hc hb
  have hl : 0 < min r (c*r) := by positivity
  have hu : 0 < max B (b*B) := by positivity
  refine ⟨_,verticalBound_pos hU hl (ζ+γ) (max B (b*B)),?_⟩
  filter_upwards [hN.eventually (eventually_gt_atTop 0),hr',hB'] with i hi hx hy
  intro t s ht hs hm
  have h₁ : min r (c*r) * N i ≤ r*N i := by gcongr;exact min_le_left _ _
  have h₂ : min r (c*r) * N i ≤ c*n i :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hx hc.le)
  have h₃ : B*N i ≤ max B (b*B) * N i := by gcongr;exact le_max_left _ _
  have h₄ : b*n i ≤ max B (b*B) * N i := by
    refine (mul_le_mul_of_nonneg_left hy hb.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)
  exact hp _ _ _ _ _ _ hi hl hu (h₁.trans hx) (h₂.trans ht) (h₂.trans hs)
    (hy.trans h₃) (hm.trans h₄)

end Quench.Potts.Three.Magnetic
