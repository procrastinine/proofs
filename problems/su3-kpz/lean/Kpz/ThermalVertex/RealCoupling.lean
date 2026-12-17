import Kpz.ThermalVertex.RealSpin
import Kpz.ThermalCurrent.VertexPowerTransfer

/-!
# A common conjugation on two different representations

The quadratic Casimir of the joint action is a sum of products
of real root operators. Subtracting its one-site terms gives
the split coupling, which is therefore real in the same bases.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Rows Kpz.Yangian
open Kpz.ThermalRegister
open scoped Kronecker

namespace Kpz.ThermalVertex

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {A : Rep G (Fin n)}
    {I J : Type} [Fintype I] [Fintype J]
    {R : RootBasis V I J} {B : RootBasis A I J} {W : One d} {U : One n}

namespace RealSpin

open Kpz.Yangian.PairSpectrum Kpz.ThermalCurrent.PowerPair

lemma joint_fixed (h : RealSpin R W) (g : RealSpin B U)
    {X : One n} {Y : One d} (hx : twist U X = X) (hy : twist W Y = Y) :
    twist (U ⊗ₖ W) (joint X Y) = joint X Y := by
  rw [joint, map_add, twist_kron, twist_kron, hx, hy, twist_one h.unitary, twist_one g.unitary]

variable [NeZero n] [NeZero d] {F : Type} [Fintype F] {P : PairSpectrum A V F}
    {μ : F → I → ℝ}

theorem pair (h : RealSpin R W) (g : RealSpin B U) (ha : A.cT ≠ 0)
    (D : P.HighestSectors B R.H R.E μ) :
    twist (U ⊗ₖ W) (pairX A V) = pairX A V := by
  obtain ⟨L, hl, hb, _⟩ := action A V ha
  have hc (a : I) : twist (U ⊗ₖ W) (L (B.H a)) = L (B.H a) := by
    obtain ⟨z,hz,hz'⟩ := D.cartan a
    rw [← hz, hl, hz, hz']
    exact h.joint_fixed g (g.cartan a) (h.cartan a)
  have he (j : J) : twist (U ⊗ₖ W) (L (B.E j)) = L (B.E j) := by
    obtain ⟨z,hz,hz'⟩ := D.positive j
    rw [← hz, hl, hz, hz']
    exact h.joint_fixed g (g.root j) (h.root j)
  have hf (j : J) : twist (U ⊗ₖ W) (L (B.F j)) = L (B.F j) := by
    obtain ⟨z,hz,hz'⟩ := D.positive j
    rw [RootBrackets.F, ← hz, A.lc_conjTranspose, hl, ← A.lc_conjTranspose,
      ← V.lc_conjTranspose, hz, hz']
    exact h.joint_fixed g (g.lower j) (h.lower j)
  have hu := unitary_prod g.unitary h.unitary
  have ht := joint_squared A V
  simp only [← hb] at ht
  rw [split B L] at ht
  have ht' := congrArg (twist (U ⊗ₖ W)) ht
  simp only [map_add, map_sum, twist_mul hu, he, hf, hc, twist_smul, twist_one hu,
    Complex.star_def, Complex.conj_ofReal, map_ofNat] at ht'
  have hr := add_left_cancel (ht'.symm.trans ht)
  rw [← sub_eq_zero, ← smul_sub] at hr
  exact sub_eq_zero.mp ((smul_eq_zero.mp hr).resolve_left (by norm_num))

end RealSpin

end Kpz.ThermalVertex
