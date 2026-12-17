import Kpz.ThermalCurrent.VertexTrain
import Kpz.ThermalRegister.SpectralGate
import Kpz.Yangian.DirectSutherland

/-!
# A train for every rational pair at every rapidity

The physical bond is specified only by the one-direction test.
Its coefficient determines the endpoint cost for every differentiable
spectral gate.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.ThermalRegister

variable {J : Type} [Fintype J] {S : PairSpectrum A V J}
    {root : J} {z : ℝ → J → ℂ} [Nonempty α] [NeZero d]
    {η : Bond d} {H : Two d} {τ : ℝ} {y : Fin N → ℝ}

namespace TraceTrain

theorem physical (hi : Invariant V H) (hy : y ≠ 0) (ht : Test V H τ (V.act y))
    (h : S.Labels root z) (u : ℝ) :
    Relation H (spectralGate h u)
      (((τ/2:ℝ):ℂ) • Complex.I • S.op (fun j => deriv (fun v => z v j) u)) := by
  have hp := ht.sutherland hi hy h.gate h.op_hasDerivAt h.tangent_continuous u
  rw [Relation]
  simp only [spectralGate, emb12_smul, emb13_smul, Complex.ofReal_div, Complex.ofReal_ofNat,
    smul_mul_assoc, mul_smul_comm, map_smul]
  linear_combination (norm := module) (Complex.I*Complex.I) • hp

end TraceTrain

/-- The exact normalization uses the gap convention of `Yangian.Test`. -/
theorem spectral_train_exact (he : η.h = toCfg H)
    (hi : Invariant V H) (hy : y ≠ 0) (ht : Test V H τ (V.act y))
    (h : S.Labels root z) (u : ℝ) :
    ∃ T : Train η (spectralGate h u),
      T.B = |τ|/2 * ‖S.op (fun j => deriv (fun v => z v j) u)‖ := by
  obtain ⟨T,hT⟩ := (TraceTrain.physical hi hy ht h u).train he
  refine ⟨T,?_⟩
  rw [hT,norm_smul,norm_smul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem spectral_train_of_test (he : η.h = toCfg H)
    (hi : Invariant V H) (hy : y ≠ 0) (ht : Test V H τ (V.act y))
    (h : S.Labels root z) (u : ℝ) : Nonempty (Train η (spectralGate h u)) :=
  (spectral_train_exact he hi hy ht h u).nonempty

end Kpz.ThermalCurrent
