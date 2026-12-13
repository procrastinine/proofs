module

public import Quench.Three.Spin.Exchange

/-!
# Damping the two-spin spectral measure on wider tori

A single positive axial trace bounds the exponentially damped sum
of the limiting table. When the circumference grows by the factor
j+1 but the propagation time remains fixed in the original units,
the bound grows at most exponentially in j.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Magnetic

open Real Filter Topology SpinTorus Spectral RowSpectrum Modular

variable {ι : Type*} {l : Filter ι} {N n t : ι → ℕ} [∀ i, NeZero (n i)]
  {A : ι → ℝ} {f : Colour → ℝ} {S : ∀ i, RowSpectrum Colour (n i)}
  {γ ζ r B a U b c u : ℝ} {w : Weights}

theorem damping_factor (w : Weights) (a : ℝ) (p : Label × Label) :
    w p * (exp (-(a/(2*π)*p.1.rate)) * exp (-(a/(2*π)*p.2.rate))) =
      exp (2*a/15) * damping w a p := by
  rw [bare_exponential,bare_exponential,damping,mul_add,exp_add,
    show 2*a/15=a/15+a/15 by ring,exp_add]
  ring

theorem HasTable.damping_limit [l.NeBot] (h : HasTable l S f A w)
    (hn : Tendsto n l atTop) (ho : ∀ i, (S i).Orthonormal) (hA : ∀ᶠ i in l, 0 < A i)
    (ha : AxisBound l normalization f n A)
    (ht : Tendsto (fun i => (t i:ℝ)/n i) l (𝓝 (a/(2*π)))) (hp : 0 < a) :
    Summable (damping w a) ∧ Tendsto
      (fun i => SpinTorus.axis normalization f (n i) (t i) (t i) / A i) l
      (𝓝 (exp (2*a/15) * ∑' p, damping w a p)) := by
  have hv := h.trace_limit hn ho hA ha ht (by positivity) ht (by positivity)
  simp only [damping_factor,tsum_mul_left] at hv
  refine ⟨?_,hv.2⟩
  simpa only [← mul_assoc,inv_mul_cancel₀ (exp_pos _).ne',one_mul]
    using hv.1.mul_left (exp (2*a/15))⁻¹

theorem vertical_exponential (hU : 0 < U) (hc : 0 < c) (u b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, verticalBound U u c (b*(j+1)) ≤ C * exp (C*j) := by
  let d := 4*b + 4*b/c
  have hp := verticalBound_pos hU hc u b
  refine ⟨max (verticalBound U u c b) d,hp.trans_le (le_max_left _ _),fun j => ?_⟩
  have he : verticalBound U u c (b*(j+1)) = verticalBound U u c b * exp (d*j) := by
    have ht : exp (4*(b*(j+1))) * exp (4*(b*(j+1))/c) =
        exp (4*b) * exp (4*b/c) * exp (d*j) := by
      rw [← exp_add,← exp_add,← exp_add]
      unfold d
      congr 1
      ring
    unfold verticalBound
    rw [mul_assoc U,ht]
    ring
  rw [he]
  exact mul_le_mul (le_max_left _ _)
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _)))
    (exp_pos _).le (hp.le.trans (le_max_left _ _))

theorem Reference.stretched_axis (h : Reference f γ ζ)
    (hN : Tendsto N l atTop) (hr : 0 < r) (hB : 0 < B)
    (hr' : ∀ᶠ i in l, r*N i ≤ n i) (hB' : ∀ᶠ i in l, (n i:ℝ) ≤ B*N i)
    (hp : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ t : ι → ℕ,
      Tendsto (fun i => (t i:ℝ)/n i) l (𝓝 a) →
        ∀ᶠ i in l, SpinTorus.axis normalization f (stretch j (n i)) (t i) (t i) ≤
          C * exp (C*j) * ceiling f γ (N i) := by
  obtain ⟨V,hV,hv⟩ := h.axis
  let c := min r (a/2*r)
  let b := max B (2*(a+1)*B)
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨D,hD,hE⟩ := vertical_exponential hV hc (ζ+γ) b
  refine ⟨D,hD,fun j t ht => ?_⟩
  filter_upwards [hN.eventually (eventually_gt_atTop 0),hr',hB',
    ht.eventually (lt_mem_nhds (show a/2 < a by linarith)),
    ht.eventually (gt_mem_nhds (show a < a+1 by linarith))] with i hi hl hu ht₁ ht₂
  have hn : 0 < (n i:ℝ) := by exact_mod_cast NeZero.pos _
  rw [lt_div_iff₀ hn] at ht₁
  rw [div_lt_iff₀ hn] at ht₂
  have h₁ : c*N i ≤ t i := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans ht₁.le
  have h₂ : c*N i ≤ stretch j (n i) :=
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)).trans hl).trans
      (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have h₃ : (stretch j (n i):ℝ) ≤ b*(j+1)*N i := by
    rw [stretch_cast,mul_comm b,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.trans (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (Nat.cast_nonneg _))) (by positivity)
  have h₄ : (t i:ℝ) + t i ≤ b*(j+1)*N i := by
    have hx : 2*(a+1)*B ≤ b*(j+1) :=
      (le_max_right _ _).trans (le_mul_of_one_le_right hb.le (by simp))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
    rw [mul_assoc (2*(a+1))]
    exact (show (t i:ℝ) + t i ≤ 2*(a+1)*n i by linarith).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))
  exact (hv _ _ _ _ _ _ hi hc (by positivity) h₂ h₁ h₁ h₃ h₄).trans
    (mul_le_mul_of_nonneg_right (hE j) (ceiling_pos h.centred h.unit γ hi).le)

end Quench.Potts.Three.Magnetic
