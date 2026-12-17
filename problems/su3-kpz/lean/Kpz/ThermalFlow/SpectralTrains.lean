import Kpz.ThermalFlow.LabelJets
import Kpz.ThermalCurrent.VertexSpectrum
import Kpz.ThermalCells.EndpointRotation
import Kpz.ThermalCells.EndpointBound
import Kpz.ThermalRegister.SpectralGate

/-!
# Physical trains at every spectral level

A rational solution on the auxiliary graph crosses every hierarchy
flow through the same physical row. At zero rapidity the endpoint
interaction is small to first order in the inverse minimum gap,
uniformly in the size of the auxiliary Hilbert space.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open Kpz.Yangian.Cells Kpz.Yangian.Cells.Displacement Kpz.ThermalCurrent
open Kpz.ThermalHierarchy Kpz.ThermalTransport
open scoped Kronecker ContDiff

namespace Kpz.ThermalRegister

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {N d m : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {P : PairSpectrum A V J}
    {root : J} {z : ℝ → J → ℂ} (h : P.Labels root z)

section Differential
open scoped Matrix.Norms.Operator

theorem gate_smooth : Periodic.Smooth (fun u => (spectralGate h u).R) :=
  (contDiff_const (c := Complex.I)).smul h.smooth_operator

theorem gate_jet (n : ℕ) :
    BoundaryRow.jet (fun t => (spectralGate h (0-t)).R) n =
      (-1:ℝ)^n • Complex.I • P.op (fun j => iteratedDeriv n (fun u => z u j) 0) := by
  simp only [zero_sub,BoundaryRow.jet]
  rw [iteratedDeriv_comp_neg n (fun u => (spectralGate h u).R),neg_zero]
  change _ • iteratedDeriv n (fun u => Complex.I • P.op (z u)) 0 = _
  rw [iteratedDeriv_fun_const_smul (contDiff_infty.mp h.smooth_operator n).contDiffAt,
    h.op_iterated]

end Differential

section Bound
open scoped Matrix.Norms.L2Operator

theorem gate_jet_bound {L : ℕ} {σ : ℝ} (hs : Fintype.card J ≤ L) (hσ : 1 ≤ σ)
    (hg : ∀ ⦃i j⦄, P.graph.Adj i j → σ/2 ≤ |P.x i - P.x j|)
    {i : ℕ} (hi : i ≤ m) :
    ‖BoundaryRow.jet (fun t => (spectralGate h (0-t)).R) (i+1)‖ ≤
      ((m+1).factorial : ℝ) * (8*(L:ℝ))^(m+1) / σ := by
  have hσ' := zero_lt_one.trans_le hσ
  have hL : 1 ≤ (L:ℝ) := by
    have : Nonempty J := ⟨root⟩
    exact_mod_cast (Fintype.card_pos (α:=J)).trans_le hs
  rw [gate_jet,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul,norm_smul,
    Complex.norm_I,one_mul]
  apply Sparse.spectral_norm P (by positivity)
  intro j
  refine (h.iterated_bound hs hσ' hg (i+1) j).trans ?_
  rw [div_pow,← mul_div_assoc]
  have hfac := Nat.factorial_le (Nat.add_le_add_right hi 1)
  have hp : 1 ≤ 8*(L:ℝ) := by linarith
  have he : σ ≤ σ^(i+1) := le_self_pow₀ hσ (by omega)
  gcongr

end Bound

open scoped Matrix.Norms.Operator
variable [NeZero d]

theorem gate_intertwines (Q : RationalSquare V) (u : ℝ) :
    Intertwines Q (spectralGate h u) (fun t => (spectralGate h (u-t)).R) where
  smooth := (gate_smooth h).comp (contDiff_const.sub contDiff_id)
  unitary t := (spectralGate h (u-t)).unit_left
  braid t := by
    have hh := yang_baxter (gate_smooth h).continuous (gate_smooth h).continuous
      Q.labels.continuous_op (spectral_intertwines h) (spectral_intertwines h) Q.labels.gate u t 0
    simpa only [sub_zero] using! hh

theorem gate_tangent [NeZero m] (Q : RationalSquare V) {c : Flows} (hc : Periodic.width c ≤ m)
    (u : ℝ) (i : Fin N) : Commute
      (endpointTangent Q (spectralGate h u) (fun t => (spectralGate h (u-t)).R) m c)
      (auxHom α _ (A.T i) + siteHom α _ (cellSpin (V.T i) m)) :=
  (gate_intertwines h Q u).endpoint_rotates hc (fun t => ((Q.labels.gate t).total i).symm)
    (spectral_rotates h u i) (fun t => spectral_rotates h (u-t) i)

end Kpz.ThermalRegister
