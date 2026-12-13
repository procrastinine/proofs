module

public import Quench.Potts.Contact.Between
public import Quench.Three.Contact.Upper
public import Quench.Three.Contact.Start

/-!
# Block control from the two-spin estimates on finite rings
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Contact

open Real ThermalTest

variable {a b d r x y : ℝ}

open SpinTorus Three Three.Magnetic FK
open scoped Classical

variable {n m j : ℕ} {α γ δ K U c c₀ p q σ : ℝ} {N : ℕ → ℕ} {f : Colour → ℝ}

local notation "η" => (4/15:ℝ)
local notation "γ₀" => (26/25:ℝ)
local notation "ρ" => (29/30:ℝ)
local notation "κ" => (58/75:ℝ)
local notation "k" => (4/3:ℝ)

theorem short (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∃ U : ℝ, 0 < U ∧ Short f U := by
  obtain ⟨U,hU,hu⟩ := upper_contact hf hv
  exact ⟨U,hU,fun z hz _ _ hn hj hJ => hu z hz hn hj hJ⟩

theorem starts (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) (hc : 0 < c₀) : Starts f c₀ := by
  obtain ⟨p,hp,c,hc,h⟩ := start_contact hf hv hc
  refine ⟨p,hp,c,hc,fun N hn hm δ hδ => ?_⟩
  exact h δ hδ hn (width_ratio hn hδ.1) (width_ratio hn hp.1)
    (.of_forall fun i => width_le (show p ≤ p*k by linarith [hp.1]) (N i)) hm

theorem advances (hf : ∑ i, f i = 0) (hv : spinVariance f = 1) :
    ∀ c₀, 0 < c₀ → Advances f c₀ := by
  obtain ⟨U,hU,hu⟩ := short hf hv
  exact fun _ hc => advance hf hv hU hu (starts hf hv hc)

end Quench.Potts.Contact
end
