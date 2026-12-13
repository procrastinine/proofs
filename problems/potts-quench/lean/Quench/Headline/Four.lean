module

public import Quench.Headline.Network
public import Quench.Pairings.Endpoint

/-!
# From the real periodic matrix to the four-colour energy limits
-/

@[expose] public section
noncomputable section

open Filter Topology Matrix Real

namespace Quench.Headline

open FK.Network.Fourier Bethe

theorem ringGround_eq (q n : ℕ) [NeZero q] :
    ringGround q n = (Potts.ringVacuum (Fin q) n).energy := by
  rw [ringGround,periodic_eq]
  exact (Four.ring_least (Fin q) n).csInf_eq

theorem ringExcited_eq (q n : ℕ) [NeZero q] :
    ringExcited q n = Potts.ringFirst (Fin q) n := by
  rw [ringExcited,ringGround_eq,periodic_eq]
  rfl

end Quench.Headline
end
