module

public import Mbl.Heisenberg.Rotation.Preparation
public import Mbl.Heisenberg.Control

/-!
# Converting a bound on grid intervals to physical lengths

For each length l, take the largest whole number of cells fitting in l.
As this uses at least half of l, a rate of four in physical sites still
leaves a factor for exponential weighting and a factor for the time bound.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

/-- Quantitative conclusion needed from rotations of prepared data.
Lengths in the two exponentials count physical spins. -/
def Estimate (C : ℝ) : Prop :=
  ∀ (b : Grid) (d : Data b) (W T K Q : ℝ), 0 < W → 1 ≤ T → C ≤ b.n →
    b.B ≤ T → T ≤ K → C*K ≤ Q → Prepared d W T K Q →
      ∃ G : Set Sample, MeasurableSet[localSpace field b.volume] G ∧
        Real.exp (-(Real.exp (-T)*b.length)) ≤ disorder.real G ∧
        ∀ ω ∈ G, ∀ Λ : Finset ℤ, b.volume ⊆ Λ →
          Insulating Λ W ω b.x b.length ((W+1)*Real.exp (-4*b.length))

/-- One choice of a cell size and initial energy scales for a fixed W.
It must work independently of the number and position of the cells. -/
def Starts (C W T : ℝ) : Prop :=
  ∃ (B : ℕ) (K Q : ℝ), 1 ≤ B ∧ B ≤ T ∧ T ≤ K ∧ C*K ≤ Q ∧
    ∀ b : Grid, b.B = B → C ≤ b.n → ∃ d : Data b, Prepared d W T K Q

variable {W C T ζ : ℝ}

private theorem padded (hb : 0 < W) (hrot : Estimate C) {B : ℕ} {K Q : ℝ}
    (hB : 1 ≤ B) (hBT : B ≤ T) (hTK : T ≤ K) (hQ : C*K ≤ Q)
    (hinit : ∀ b : Grid, b.B = B → C ≤ b.n → ∃ d : Data b, Prepared d W T K Q)
    {l : ℕ} (hl : B ≤ l) (hn : C ≤ (↑(l/B):ℝ)) :
    BlockEstimate W l (Real.exp (-Real.exp (-T)*l)) ((W+1)*Real.exp (-(1+1)*(l:ℝ))) := by
  intro x
  let b : Grid := ⟨x,B,l/B,hB, (Nat.le_div_iff_mul_le hB).mpr (by simpa)⟩
  have h₁ : b.length ≤ l := Nat.mul_div_le _ _
  have h₂ : l ≤ 2*b.length := by
    have h : B ≤ b.length := Nat.le_mul_of_pos_right B b.npos
    have h' : l < b.length + B := by
      change l < B * (l/B) + B
      have := Nat.mod_add_div l B
      have := Nat.mod_lt l hB
      omega
    omega
  have hs : b.volume ⊆ Ioc x (x+l) := Ioc_subset_Ioc le_rfl
    (add_le_add_right (Int.ofNat_le.mpr h₁) x)
  obtain ⟨d,hd⟩ := hinit b rfl hn
  have hT : 1 ≤ T := le_trans (by exact_mod_cast hB : (1:ℝ) ≤ B) hBT
  obtain ⟨G,hm,hp,hG⟩ := hrot b d W T K Q hb hT hn hBT hTK hQ hd
  have hμ : MeasurableSet[localSpace field ↑(Ioc x (x+l))] G :=
    localSpace_mono (coe_subset.mpr hs) _ hm
  refine ⟨G,hμ,LocalLower.of_independent field_le fields_independent hμ (le_trans ?_ hp),?_⟩
  · rw [neg_mul,Real.exp_le_exp,neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₁) (Real.exp_pos _).le
  intro ω hω Λ hΛ
  obtain ⟨D,hD,hS,hN,hJ⟩ := hG ω hω Λ (hs.trans hΛ)
  refine ⟨D,hD,hS.mono hs,hN.trans (Nat.cast_le.mpr h₁),hJ.trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith [show (l:ℝ) ≤ 2*b.length by exact_mod_cast h₂]

theorem Estimate.intervals (hrot : Estimate C) (hW : 0 < W)
    (hs : Starts C W T) (hz : 3 * Real.exp (-T) < ζ) : HasIntervals W ζ := by
  obtain ⟨B,K,Q,hB,hBT,hTK,hQ,hinit⟩ := hs
  let L := ⌈C⌉₊ + 1
  have hL : 0 < L := Nat.succ_pos _
  have h₀ : 0 < L*B := Nat.mul_pos hL hB
  refine ⟨Real.exp (-T),1,W+1,L*B,h₀,Real.exp_pos _,zero_lt_one,by positivity,
    by rwa [div_one],fun l hl => ?_⟩
  have hn : L ≤ l / B := (Nat.le_div_iff_mul_le hB).mpr hl
  refine padded hW hrot hB hBT hTK hQ hinit
    ((Nat.le_mul_of_pos_left B hL).trans hl) ?_
  exact (Nat.le_ceil C).trans (Nat.cast_le.mpr ((Nat.le_succ _).trans hn))

end Rotation

end Mbl.Heisenberg
