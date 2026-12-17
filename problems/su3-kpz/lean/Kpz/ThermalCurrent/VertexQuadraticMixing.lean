import Kpz.ThermalCurrent.VertexQuadraticReturn

/-!
# Exponential convergence of a free Gibbs sweep

For every fixed auxiliary width and sufficiently large rapidity,
the physical Gibbs contraction converges to the stationary scalar.
Both the decay rate and the prefactor may depend on the width. The
bound is simultaneous for all register observables.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s p : ℕ} {G : LieAlg N} {V : Rep G (Fin p)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Mixing Filter Topology
section
variable [Nonempty α] {P} {W : P.Register d u} {S : Scale (Z η β)}
    (H : W.Equilibrium η β (law η β S) ρ)
include H

theorem Register.Equilibrium.decay_of_strict (ht : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
    ∀ X : Mat α, ntr X = 0 → hn (singleton W.R X) ≤ θ*hn X) (hn : ntr ρ = 1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ n (X : Mat α),
      ‖contract (freeState η β n) (registerSweep W.R X n) - ntr (ρ*X) • 1‖ ≤
        K * Real.exp (-c*n) * ‖X‖ := by
  obtain ⟨θ,hp,hq,hs⟩ := ht
  obtain ⟨c,C,hc,hC,hb⟩ := quotient η β W.R S hq hp hs
  obtain ⟨r,K,hr,hK,hd⟩ := decay H hn hb hc hC
  obtain ⟨b,hb',hl⟩ := (law η β S).lower
  have hr' := zero_lt_one.trans hr
  refine ⟨Real.log r,6*K/b,Real.log_pos hr,by positivity,fun n X => ?_⟩
  have he : freeMap η β W.R n (remainder ρ X) =
      contract (freeState η β n) (registerSweep W.R X n) - ntr (ρ*X) • 1 := by
    rw [remainder_apply,map_sub,map_smul,freeMap_one,expectation_apply]
    rfl
  have hu' := hd (expectation_remainder hn X) n
  rw [scaled_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos ((law η β S).upos _)] at hu'
  have hq' := (remainder_bound H.bounds hn X).trans
    (mul_le_mul_of_nonneg_left (small X) (by norm_num))
  rw [← he,neg_mul,Real.exp_neg,mul_comm (Real.log r),Real.exp_nat_mul,Real.exp_log hr']
  apply le_of_mul_le_mul_left _ hb'
  apply le_of_mul_le_mul_right _ (pow_pos hr' n)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hl n)
    (norm_nonneg _)) (pow_pos hr' n).le).trans ?_
  refine (hu'.trans (mul_le_mul_of_nonneg_left hq' hK.le)).trans_eq ?_
  field_simp
  ring

theorem Register.Equilibrium.limit_of_strict (ht : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
    ∀ X : Mat α, ntr X = 0 → hn (singleton W.R X) ≤ θ*hn X) (hn : ntr ρ = 1) (X : Mat α) :
    Tendsto (fun n => contract (freeState η β n) (registerSweep W.R X n))
      atTop (𝓝 (ntr (ρ*X) • 1)) := by
  obtain ⟨c,K,hc,_,he⟩ := H.decay_of_strict ht hn
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).const_mul K |>.mul_const ‖X‖
  rw [mul_zero,zero_mul] at hz
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ?_) hz)
  simpa only [Real.exp_nat_mul,mul_comm (-c)] using he n X

end

section
variable [Nonempty α] {V : Rep G (Fin d)} {P : Quadratic V α s h} {S : Scale (Z η β)}
    (H : P.Equilibrium η β (law η β S) u ρ)
include H

theorem Equilibrium.free_decay (hv : 0 < V.cT)
    (hu : 32 * width s h ≤ u) (hn : ntr ρ = 1) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ n (X : Mat α),
      ‖contract (freeState η β n) (registerSweep (P.gate u) X n) - ntr (ρ*X) • 1‖ ≤
        K * Real.exp (-c*n) * ‖X‖ := by
  exact H.decay_of_strict (P.strict hv hu) hn

theorem Equilibrium.free_limit (hv : 0 < V.cT)
    (hu : 32 * width s h ≤ u) (hn : ntr ρ = 1) (X : Mat α) :
    Tendsto (fun n => contract (freeState η β n) (registerSweep (P.gate u) X n))
      atTop (𝓝 (ntr (ρ*X) • 1)) := by
  exact H.limit_of_strict (P.strict hv hu) hn X

end

end Quadratic
end Kpz.ThermalCurrent
