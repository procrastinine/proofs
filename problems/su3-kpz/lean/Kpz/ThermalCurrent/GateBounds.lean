import Kpz.ThermalCurrent.PacketPrefix
import Kpz.ThermalCurrent.SpinInput
import Kpz.ThermalTransport.UniformSteps
import Kpz.ThermalTransport.RowProduct

/-!
# Passage from estimates for finite gates to thermal cuts

No special form of the scattering matrix is required. A quantitative
bound on the propagation of the register implies summability at a
fixed width and hence the existence of the thermal cut. Multiplying
the end cost by the width makes its dependence on the family explicit.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Filter Topology Kpz.ThermalTransport

namespace GateBounds

variable [NeZero d] {η : Bond d} {β : ℝ} {R : Gate α d} {A : Rep G α}

omit [NeZero d] in
theorem charge (h : Rotates R A V) (v : Fin N → ℝ) :
    Commute R.R (auxHom α (Fin d) (A.act v) + siteHom α (Fin d) (V.act v)) := by
  simp only [Rep.act,map_sum,map_smul,← sum_add_distrib,← smul_add]
  exact Commute.sum_right _ _ _ fun i _ => (h i).smul_right _

theorem fresh (hs : Summable (weightedStep η β R)) : Fresh η β R := by
  intro a b
  have hc := one_le_correctionBound η (β/2)
  have hc' : 1 ≤ correctionBound η (β/2)^4 := one_le_pow₀ hc
  have he : 1 ≤ stepCost η β := by
    unfold stepCost
    exact one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (localityFactor_pos ..).le)) hc'
  let e := fun (k : ℕ) (a b : α) => thermal η β
    (residual (registerSweep R (Matrix.single a b 1) (k+1)))
  have hn (k : ℕ) (a b : α) : 0 ≤ e k a b := thermal_nonneg ..
  refine hs.of_nonneg_of_le (fun k => hn k a b) fun k => ?_
  unfold weightedStep registerStep
  have h : e k a b ≤ correctionBound η (β/2)^4 * e k a b :=
    le_mul_of_one_le_left (hn ..) hc'
  have h' : e k a b ≤ ∑ i, ∑ j, correctionBound η (β/2)^4 * e k i j := by
    have h₀ (i j : α) := mul_nonneg (zero_le_one.trans hc') (hn k i j)
    exact h.trans ((single_le_sum (f := fun j => correctionBound η (β/2)^4 * e k a j)
      (fun _ _ => h₀ a _) (mem_univ b)).trans (single_le_sum
        (f := fun i => ∑ j, correctionBound η (β/2)^4 * e k i j)
        (fun _ _ => sum_nonneg fun _ _ => h₀ _ _) (mem_univ a)))
  exact h'.trans ((le_mul_of_one_le_left ((hn k a b).trans h') he).trans
    (le_mul_of_one_le_left (registerStep_nonneg η β R k)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))))

theorem enlarge {K K' : ℝ} {s P : ℕ} {f : ℕ → ℝ}
    (h : BufferDecay K P s f) (hs : 1 ≤ s) (hk : 0 < K) (hle : K ≤ K') :
    BufferDecay K' P s f := by
  intro k
  have h₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hl := Real.log_pos (show 1 < 2*(s:ℝ) by linarith)
  have he := zero_lt_one.trans_le h₁
  have hk' := hk.trans_le hle
  refine (h k).trans ?_
  gcongr

theorem price {B : ℝ} (T : Train η R) {s : ℕ} (hs : 1 ≤ s)
    (hb : 0 ≤ B) (he : T.B * s ≤ B) (β : ℝ) :
    T.price β ≤ correctionBound η (β/2)^8 * Real.exp (trainRate η (β/2)*B) := by
  have h₁ : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hu : T.B ≤ B := by
    by_cases h : T.B ≤ 0
    · exact h.trans hb
    exact (le_mul_of_one_le_right (not_le.mp h).le h₁).trans he
  have hr := trainRate_nonneg η (β/2)
  unfold Train.price
  gcongr

/-- An eventual estimate at large widths suffices when the finite
initial segment has a bound at each width. -/
theorem uniform_cost {a : ℕ → ℝ} (h : ∃ B, ∀ᶠ s : ℕ in atTop, a s ≤ B) :
    ∃ C, 0 < C ∧ ∀ s, a s ≤ C := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 hB
  refine ⟨max 1 (max B (∑ s ∈ range s₀, |a s|)),zero_lt_one.trans_le (le_max_left ..),fun s => ?_⟩
  by_cases hs : s₀ ≤ s
  · exact (hs₀ s hs).trans ((le_max_left ..).trans (le_max_right ..))
  have hsum := single_le_sum (f := fun j => |a j|) (fun _ _ => abs_nonneg _)
    (mem_range.mpr (lt_of_not_ge hs))
  exact (le_abs_self _).trans (hsum.trans ((le_max_right ..).trans (le_max_right ..)))

/-- Finite exceptions to a uniform cost estimate can be absorbed
whenever some realization is available at every width. -/
theorem of_eventually {P : ℕ → ℝ → Prop} {b : ℝ}
    (h : ∀ᶠ s in atTop, P s b) (ha : ∀ s, ∃ c, P s c)
    (hm : ∀ s, Monotone (P s)) : ∃ C, 0 < C ∧ ∀ s, P s C := by
  have step (s : ℕ) : ∃ c, P s c ∧ (P s b → c ≤ b) := by
    by_cases hs : P s b
    · exact ⟨b,hs,fun _ => le_rfl⟩
    obtain ⟨c,hc⟩ := ha s
    exact ⟨c,hc,fun hb => (hs hb).elim⟩
  choose a h₁ h₂ using step
  obtain ⟨C,hC,h'⟩ := uniform_cost (a := a) ⟨b,h.mono h₂⟩
  exact ⟨C,hC,fun s => hm s (h' s) (h₁ s)⟩

end GateBounds
end Kpz.ThermalCurrent
