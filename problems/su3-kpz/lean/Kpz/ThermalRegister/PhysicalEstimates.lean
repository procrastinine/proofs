import Kpz.ThermalRegister.PhysicalError
import Kpz.ThermalCurrent.VertexQuadraticResolvent
import Kpz.ThermalState.MarkVariance

/-!
# The averaged adjoint action of a quadratic gate

The constant is independent of the register space, its dimension
and the invariant block state. The error is cubic in the block
length and in the ratio of the width parameter to the rapidity.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}

open ResponsePair

variable {s : ℕ} {h₀ u C : ℝ} {W : Obs d n} (P : Quadratic V α s h₀)

omit [NeZero d] in
lemma rotate_generator (u : ℝ) (v : Fin N → ℝ) :
    Commute (P.gate u).R
      (auxHom α (Fin d) (generator P v) + siteHom α (Fin d) (V.act v)) := by
  rw [generator,Rep.act,map_sum,map_sum,← Finset.sum_add_distrib]
  refine Commute.sum_right _ _ _ fun a _ => ?_
  rw [map_smul,map_smul,← smul_add]
  exact (P.rotate u a).smul_right _

omit [NeZero d] in
lemma spread_real (hp : 0 ≤ W) (q : One d) (hq : qᴴ = q) :
    ((spread W q).re:ℂ) = spread W q := by
  have hw : Wᴴ = W := IsSelfAdjoint.of_nonneg hp
  have hq' : (sumSpin q n)ᴴ = sumSpin q n := by
    simp only [sumSpin,conjTranspose_sum,conjTranspose_loc,hq]
  apply Complex.conj_eq_iff_re.mp
  rw [Complex.star_def.symm,spread,← ntr_conjTranspose,conjTranspose_mul,
    conjTranspose_mul,hw,hq',ntr_mul_comm]

variable [Nonempty α]

theorem transfer_estimate (hs : 1 ≤ s)
    (hex : Expansion (alphabet P) (s:ℝ)⁻¹ ((s:ℝ)/u) C (P.gate u) (leading P))
    (hp : 0 ≤ W) (hn : ntr W = 1) (hw : SpinInvariant V W) (c : Fin N) (v : Fin N → ℝ) :
    ‖generator P v - contract W (registerSweep (P.gate u) (generator P v) n) -
      ((G.Cadj:ℂ) / (2*(u:ℂ)^2) * spread W (V.T c)) • generator P v‖ ≤
      ResponsePair.cost d C (V.act v) * (s:ℝ)⁻¹ * ((s:ℝ)/u)^3 * (n:ℝ)^3 := by
  have he := estimate hex hp hn hw (rotate_generator P u v)
  rw [summed P hs u hw c v,neg_div,neg_mul,neg_smul,sub_neg_eq_add] at he
  rw [← norm_neg,neg_sub,sub_eq_add_neg,neg_sub,add_comm]
  exact he

theorem transfer_estimates (hv : 0 < V.cT) (hh : 0 < h₀) (v : Fin N → ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
      {s : ℕ} (P : Quadratic V α s h₀), 1 ≤ s → ∀ u : ℝ, (s:ℝ) ≤ u →
      ∀ {n : ℕ} {W : Obs d n}, 0 ≤ W → ntr W = 1 → SpinInvariant V W → ∀ c : Fin N,
      ‖generator P v - contract W (registerSweep (P.gate u) (generator P v) n) -
        ((G.Cadj:ℂ) / (2*(u:ℂ)^2) * spread W (V.T c)) • generator P v‖ ≤
        D * (s:ℝ)⁻¹ * ((s:ℝ)/u)^3 * (n:ℝ)^3 := by
  obtain ⟨D,hD,hx⟩ := expansions hv hh
  refine ⟨ResponsePair.cost d D (V.act v),ResponsePair.cost_nonneg d
    (zero_le_one.trans hD) _,?_⟩
  intro α _ _ _ s P hs u hu n W hp hn hw c
  exact transfer_estimate P hs (hx P hs u hu) hp hn hw c v

theorem block_estimate (hs : 1 ≤ s)
    (hex : Expansion (alphabet P) (s:ℝ)⁻¹ ((s:ℝ)/u) C (P.gate u) (leading P))
    (he : η.h = toCfg h) (hi : Invariant V h) (β : ℝ) (c : Fin N) (v : Fin N → ℝ) (j : ℕ) :
    ‖generator P v - P.blockMap η β u j (generator P v) -
      ((G.Cadj:ℂ) / (2*(u:ℂ)^2) * (blockVariance η β (V.T c) j:ℂ)) • generator P v‖ ≤
      ResponsePair.cost d C (V.act v) * (s:ℝ)⁻¹ * ((s:ℝ)/u)^3 * ((j+1:ℕ):ℝ)^3 := by
  have hp := state_positive η β j
  have hn := state_normalized η β j
  have hw : SpinInvariant V (state η β j) := fun a =>
    state_invariant η β (invariant_conserves_basis he hi a) j
  have hh := transfer_estimate P hs hex hp hn hw c v
  rw [← spread_real hp _ (V.herm c)] at hh
  exact hh

end Kpz.ThermalRegister.Response

