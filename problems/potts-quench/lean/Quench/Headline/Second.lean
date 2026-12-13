module

public import Quench.Headline.Energy
public import Quench.Three.SecondNeutral

/-!
# The neutral momentum-zero eigenvector at the second excitation
-/

@[expose] public section
noncomputable section

open Filter Topology Matrix Real

namespace Quench.Headline

open Potts Potts.Three Potts.Three.Spectral

theorem above_eq (n : ℕ) :
    {E | firstEnergy n < E ∧ isEnergy n E} = Second.above n := by
  simp only [Second.above,first_eq,energy_iff]

theorem second_eq (n : ℕ) : secondEnergy n = Second.energy n := by
  rw [secondEnergy,above_eq,Second.energy]

theorem neutral_vector {n : ℕ} (L : Level n) (hc : L.Neutral) (hp : L.momentum = 0)
    (a : Config n) : L.v (fun i => a i + 1) = L.v a ∧ L.v (a ∘ finRotate n) = L.v a := by
  constructor
  · have h := L.cycle
    change colourShift n 1 *ᵥ L.v = L.charge • L.v at h
    rw [show L.charge = 1 from hc,one_smul] at h
    have hs (b : Config n) : ((fun i => b i + 1) = (fun i => a i + 1)) ↔ b = a := by
      simp only [funext_iff,add_left_inj]
    symm
    simpa only [Matrix.mulVec,dotProduct,colourShift,Matrix.of_apply,hs,ite_mul,
      one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] using
      congrFun h (fun i => a i + 1)
  have h := L.shift_eigen
  rw [L.shift_exp,hp,Complex.ofReal_zero,zero_mul,neg_zero,Complex.exp_zero,one_smul] at h
  exact (Potts.shift_apply _ _ a).symm.trans (congrFun h a)

end Quench.Headline
end
