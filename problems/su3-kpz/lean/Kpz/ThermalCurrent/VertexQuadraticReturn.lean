import Kpz.ThermalCurrent.VertexQuadraticFunctional

/-!
# Decay of the unconditioned transfer at a renewal time

The scalar contribution is determined by the centered component at
each earlier time. Each such source has zero average for the ordinary
block law. This removes the non-decaying term in the scalar renewal
equation.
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

open Kpz.Profile.Scatter.Gap Kpz.ThermalState.Block.Segment
open Filter Topology
namespace Mixing

variable [Nonempty α] {n m : ℕ} {R : Gate α d} {j : ℕ} {θ : ℝ}

variable {P} {W : P.Register d u} {S : Scale (Z η β)}

omit [Nonempty α] in
lemma split (W : P.Register d u) (η : Bond d) (β : ℝ) (j : ℕ)
    (hn : ntr ρ = 1) (X : Mat α) :
    expectation ρ (transfer W.R (interval η β j) X) =
      expectation ρ X + expectation ρ (W.blockMap η β j (remainder ρ X)) := by
  change expectation ρ (W.blockMap η β j X) = _
  rw [remainder_apply,map_sub,map_smul,Register.block_one,map_sub,map_smul,
    expectation_one hn,smul_eq_mul,mul_one,add_sub_cancel]

def correction (W : P.Register d u) (η : Bond d) (β : ℝ)
    (S : Scale (Z η β)) (ρ X : Mat α) (k i : ℕ) :=
  expectation ρ (W.blockMap η β i
    (remainder ρ (scaled η β S W.R k X)))

lemma returns (W : P.Register d u) (S : Scale (Z η β))
    (hn : ntr ρ = 1) (hx : expectation ρ X = 0) (n : ℕ) :
    expectation ρ (scaled η β S W.R n X) =
      ∑ i ∈ range n, ((law η β S).w i:ℂ) *
        (expectation ρ (scaled η β S W.R (n-i-1) X) +
          correction W η β S ρ X (n-i-1) i) := by
  rw [series,map_add,map_sum]
  have he : expectation ρ (if n = 0 then X else 0) = 0 := by
    split <;> simp [hx]
  rw [he,zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,smul_eq_mul,split W _ _ _ hn]
  rfl

variable {c K : ℝ} (H : W.Equilibrium η β (law η β S) ρ)
    (hn : ntr ρ = 1)
    (hb : ∀ n (X : Mat α),
      ‖remove (freeMap η β W.R n X)‖ ≤ K * Real.exp (-c*n) * ‖X‖)

include H hn hb

private lemma error_norm (k : ℕ) (X : Mat α) :
    ‖remainder ρ (scaled η β S W.R k X)‖ ≤
      (3*((law η β S).c+(law η β S).K)*K*‖X‖) * Real.exp (-c*k) := by
  let L := law η β S
  have hv := hb k X
  refine (remainder_bound H.bounds hn _).trans ?_
  rw [scaled_apply,map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Law.upos _ _)]
  have hu := add_nonneg L.cpos.le L.bound
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (L.upper k) hv (norm_nonneg _) hu)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq ?_
  unfold L
  ring

theorem decay (hc : 0 < c) (hK : 0 < K) :
    ∃ r C : ℝ, 1 < r ∧ 0 < C ∧
      ∀ {X : Mat α}, expectation ρ X = 0 → ∀ n : ℕ,
        ‖scaled η β S W.R n X‖ * r^n ≤ C * ‖X‖ := by
  let L := law η β S
  let M := 3*(L.c+L.K)*K
  have hM : 0 < M := mul_pos (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg L.cpos L.bound)) hK
  obtain ⟨r,D,hr,hr',hD,hd⟩ := scalar_decay L hc
  have hp := zero_lt_one.trans hr
  refine ⟨r,(1 + 2*D)*M,hr,by positivity,?_⟩
  intro X hx n
  let Y (k : ℕ) := scaled η β S W.R k X
  have hy (k : ℕ) : ‖remainder ρ (Y k)‖ ≤ M*‖X‖*Real.exp (-c*k) :=
    error_norm H hn hb k X
  have hz (k i : ℕ) : ‖correction W η β S ρ X k i‖ ≤
      (2*M*‖X‖)*Real.exp (-c*k) := by
    refine (expectation_bound H.bounds _).trans
      ((mul_le_mul_of_nonneg_left ((W.block_bound η β i _).trans (hy k))
        (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
    ring
  have hg := hd (g:=fun k => expectation ρ (Y k)) (x:=correction W η β S ρ X)
    (by positivity : 0 ≤ 2*M*‖X‖) (fun k => zero_average H hn (Y k)) hz
    (returns W S hn hx) n
  have hm : ‖remainder ρ (Y n)‖ * r^n ≤ M * ‖X‖ := by
    refine (mul_le_mul_of_nonneg_right (hy n) (by positivity : 0 ≤ r^n)).trans ?_
    rw [mul_assoc,mul_comm (-c),Real.exp_nat_mul,← mul_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hr'.le)
  have hu := norm_le_norm_sub_add (Y n) (expectation ρ (Y n) • 1)
  rw [norm_smul,norm_one,mul_one,← remainder_apply] at hu
  refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ r^n)).trans ?_
  rw [add_mul]
  exact (add_le_add hm hg).trans_eq (by ring)

end Mixing
end Quadratic
end Kpz.ThermalCurrent
