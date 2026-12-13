module

public import Quench.Potts.Contact.Upper
public import Quench.Three.Contact.Primary

/-!
# The three-state magnetic weight on all sufficiently large rings
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Three.Magnetic

open Modular
open scoped Real

variable {w : ℕ → Weights} {u C a r θ t : ℝ} {j : ℕ} {z : ℂ}

open SpinTorus FK Spectral

variable {f : Colour → ℝ}
local notation "γ₀" => (26/25:ℝ)

/-- The running maximum differs from the full square average by at most a
fixed factor. No subsequence restriction is imposed. -/
theorem all_lengths (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ceiling f γ₀ n ≤ C * meanSpin normalization f n :=
  Contact.comparable (Contact.advances hf hv 1 one_pos) hf hv

theorem all_scales (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hr : 29/30 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n m : ℕ, 0 < n → n ≤ m →
      meanSpin normalization f n ≤ C*((m:ℝ)/n)^r*meanSpin normalization f m :=
  Contact.exponent (Contact.advances hf hv) hf hv hr

theorem spin_lower (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hr : 29/30 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c / (n:ℝ)^r ≤ meanSpin normalization f n :=
  Contact.lower (Contact.advances hf hv) hf hv hr

/-- Every joint eigenbasis gives the same lower bound for the total weight
from the vacuum to the lowest spin doublet, in the common normalization. -/
theorem magnetic_weight (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ [NeZero n] (S : RowSpectrum Colour n),
      S.Orthonormal → c ≤ table S f (ceiling f γ₀ n) (origin,⟨2,0,0⟩) := by
  obtain ⟨C,hC,h⟩ := all_lengths hf hv
  exact primary_lower hf hv hC ((eventually_gt_atTop 0).mono h)

theorem HasTable.magnetic {ι : Type*} {l : Filter ι} [l.NeBot]
    {N : ι → ℕ} [∀ i, NeZero (N i)] {S : ∀ i, RowSpectrum Colour (N i)} {W : Weights}
    (ht : HasTable l S f (fun i => ceiling f γ₀ (N i)) W)
    (hf : ∑ i, f i = 0) (hv : spinVariance f = 1)
    (hn : Tendsto N l atTop) (ho : ∀ i, (S i).Orthonormal) :
    0 < W (origin,⟨2,0,0⟩) := by
  obtain ⟨C,hC,h⟩ := all_lengths hf hv
  exact ht.primary_pos hf hv hC ((eventually_gt_atTop 0).mono h) hn ho

end Quench.Potts.Three.Magnetic
end
