module

public import Squeezing.ProductEnergyGibbs

@[expose] public section

/-!
# Uniform Gibbs comparison above the inverse temperature

The coefficient of the logarithmic discrepancy in its own estimate
is $\beta/s$. Every $\beta<s<\lambda$ therefore gives simultaneous
bounds on the log partition ratio, both discrepancy norms and the
perturbation in both ensembles.
-/

noncomputable section
namespace Squeezing.ProductEnergy

open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise Ward Velocity
open Velocity.Pointer

variable {N : ℕ} {η ρ A B T H : Op N} {β c l M s u C : ℝ}

def middle (β l : ℝ) := (β+l)/2

theorem middle_between (h : β < l) : β < middle β l ∧ middle β l < l := by
  unfold middle
  constructor <;> linarith only [h]

def bound (β s C : ℝ) := C*s/(s-β)

theorem absorb (hβ : 0 ≤ β) (hs : β < s) (hu : u ≤ β*(u/s)+C) : u ≤ bound β s C := by
  have hp := hβ.trans_lt hs
  rw [bound,le_div_iff₀ (sub_pos.mpr hs)]
  have hh := mul_le_mul_of_nonneg_right hu hp.le
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hp.ne'] at hh
  linarith only [hh]

theorem Frame.reference (b : Frame ρ B) (hs : 0 < s) (hl : s < l)
    (hm : Exponential ρ T l M) : rms ρ T ≤ offset l s M := by
  have he : D₂ ρ B B = 0 := by
    simp [D₂,rms,Ward.prepared,mean,basisTrace]
  simpa only [he,zero_div,zero_add] using b.moment b hs hl hm

def equilibriumBound (β s l M : ℝ) := bound β s (2*β*offset l s M)

structure Equilibrium (η ρ A B T : Op N) (β c l M s : ℝ) : Prop where
  reference : rms ρ T ≤ offset l s M
  perturbed : rms η T ≤ equilibriumBound β s l M / s + offset l s M
  ratio : |c| ≤ equilibriumBound β s l M
  forward : D₂ η A B ≤ equilibriumBound β s l M
  reverse : D₂ ρ B A ≤ β*offset l s M + equilibriumBound β s l M
  sharp : 0 ≤ c → D₂ η A B^2 ≤ β^2*rms η T^2-c^2

theorem LogShift.equilibrium (h : LogShift A B T β c) (hT : T.toLinearMap.IsSymmetric)
    (a : Frame η A) (b : Frame ρ B) (hβ : 0 ≤ β) (hs : β < s) (hl : s < l)
    (hm : Exponential ρ T l M) : Equilibrium η ρ A B T β c l M s := by
  have hp := hβ.trans_lt hs
  have h₁ := b.reference hp hl hm
  have h₂ := a.moment b hp hl hm
  obtain ⟨h₃,h₄⟩ := h.bounds hT a b hβ
  have he : β*rms η T + β*rms ρ T ≤ equilibriumBound β s l M := by
    apply absorb hβ hs
    have hv := div_le_div_of_nonneg_right h₃ hp.le
    linarith only [mul_le_mul_of_nonneg_left h₁ hβ,mul_le_mul_of_nonneg_left h₂ hβ,
      mul_le_mul_of_nonneg_left hv hβ]
  have hu := h₃.trans he
  exact ⟨h₁,h₂.trans (add_le_add_left (div_le_div_of_nonneg_right hu hp.le) _),
    h₄.trans he,hu,(h.reverse b hβ).trans (add_le_add
      (mul_le_mul_of_nonneg_left h₁ hβ) (h₄.trans he)),h.sharp hT a b⟩

theorem gibbs_comparison (hH : H.toLinearMap.IsSymmetric) (hT : T.toLinearMap.IsSymmetric)
    (hβ : 0 ≤ β) (hl : β < l) (hm : Exponential (base H β) T l M) :
    Equilibrium (base (H+T) β) (base H β) (gibbsLog (H+T) β) (gibbsLog H β) T β
      (logZ (H+T) β-logZ H β) l M (middle β l) :=
  LogShift.equilibrium (shift H T β) hT (gibbsFrame (H:=H+T) (hH.add hT) β)
    (gibbsFrame hH β) hβ (middle_between hl).1 (middle_between hl).2 hm

end Squeezing.ProductEnergy
