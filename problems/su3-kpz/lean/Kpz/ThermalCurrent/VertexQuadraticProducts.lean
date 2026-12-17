import Kpz.ThermalCurrent.VertexQuadraticMix

/-!
# The renewal representation of a finite free sweep

A finite interval conditioned to end at a renewal gives the channel
as a convex combination of products. Removing the conditioning factor
yields the exact convolution recurrence.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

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

variable (η : Bond d) (β : ℝ) (S : Scale (Z η β)) (R : Gate α d)

def freeMap (n : ℕ) : Module.End ℂ (Mat α) :=
  channel R.Ug (freeState η β n)

omit [Nonempty α] in
lemma freeMap_apply (n : ℕ) (X : Mat α) :
    freeMap η β R n X = contract (freeState η β n) (registerSweep R X n) := rfl

omit [Nonempty α] in
lemma freeMap_one (n : ℕ) : freeMap η β R n 1 = 1 :=
  channel_one _ R.Ug_unitary.1 (freeState_normalized _ _ _)

lemma freeMap_bound (n : ℕ) (X : Mat α) : ‖freeMap η β R n X‖ ≤ ‖X‖ :=
  (contract_norm (freeState_nonnegative η β n) (freeState_normalized η β n) _).trans
    (norm_spin R X _)

omit [Nonempty α] in
lemma freeMap_initial (X : Mat α) : freeMap η β R 0 X = X := by
  rw [freeMap_apply,registerSweep,← R.Uk_eq_Ug,Gate.Uk,conjTranspose_one,one_mul,mul_one,
    contract_aux,freeState_normalized,one_smul]

omit [Nonempty α] in
theorem product (n : ℕ) (X : Mat α) :
    freeMap η β R n X =
      ∑ js ∈ pieces n, ((law η β S).conditioned n js:ℂ) • transfer R (chain η β js) X := by
  rw [freeMap_apply,free_pieces η β S,map_sum,LinearMap.sum_apply]
  refine sum_congr rfl fun js hjs => ?_
  rw [← Complex.coe_smul,map_smul,LinearMap.smul_apply]
  congr 1
  have hl := chain_length_of_mem η β hjs
  subst n
  simp only [Segment.atLength,dite_true]
  rfl

def scaled (n : ℕ) : Module.End ℂ (Mat α) :=
  ((law η β S).u n : ℂ) • freeMap η β R n

omit [Nonempty α] in
lemma scaled_apply (n : ℕ) (X : Mat α) :
    scaled η β S R n X = ((law η β S).u n:ℂ) • freeMap η β R n X := rfl

omit [Nonempty α] in
lemma scaled_initial (X : Mat α) : scaled η β S R 0 X = X := by
  rw [scaled_apply,Law.start,Complex.ofReal_one,one_smul,freeMap_initial]

omit [Nonempty α] in
lemma weighted_product (n : ℕ) (X : Mat α) :
    scaled η β S R n X =
      ∑ js ∈ pieces n, ((law η β S).product js:ℂ) • transfer R (chain η β js) X := by
  rw [scaled_apply,product η β S,Finset.smul_sum]
  refine sum_congr rfl fun js _ => ?_
  rw [smul_smul,← Complex.ofReal_mul,Law.conditioned,mul_div_cancel₀ _
    ((law η β S).upos _).ne']

theorem recurrence (n : ℕ) (X : Mat α) :
    scaled η β S R (n+1) X =
      ∑ i ∈ range (n+1), ((law η β S).w i:ℂ) •
        transfer R (interval η β i) (scaled η β S R (n-i) X) := by
  rw [weighted_product,sum_pieces]
  refine sum_congr rfl fun i _ => ?_
  rw [weighted_product,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun js _ => ?_
  rw [Block.chain,transfer_join,Law.product_cons,Complex.ofReal_mul,map_smul,smul_smul]

theorem series (n : ℕ) (X : Mat α) :
    scaled η β S R n X =
      (if n = 0 then X else 0) +
        ∑ i ∈ range n, ((law η β S).w i:ℂ) •
          transfer R (interval η β i) (scaled η β S R (n-i-1) X) := by
  cases n with
  | zero => simp [scaled_initial]
  | succ n =>
    rw [recurrence,ite_eq_right (by omega),zero_add]
    refine sum_congr rfl fun i _ => ?_
    rw [show n+1-i-1 = n-i by omega]

/-- Away from constants the free transfer tends exponentially to zero.
Only the existence of a strictly contracting singleton channel is used. -/
theorem quotient (S : Scale (Z η β)) (hq : θ < 1) (hp : 0 ≤ θ)
    (hs : ∀ X, ntr X = 0 → hn (singleton R X) ≤ θ * hn X) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ n (X : Mat α),
      ‖remove (freeMap η β R n X)‖ ≤ K * Real.exp (-c * n) * ‖X‖ := by
  obtain ⟨k,hk,h₁⟩ := fresh_window hq hp hs
  let L := law η β S
  obtain ⟨c,K,hc,hK,hd⟩ := L.conditioned_discount (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hk
  refine ⟨c,4*K,hc,by positivity,fun n X => ?_⟩
  by_cases hx : X = 0
  · simp [hx]
  let G (B : Segment d) := ‖remove (transfer R B X)‖
  have hm : 0 < 2*‖X‖ := mul_pos (by norm_num) (norm_pos_iff.mpr hx)
  have hG (js : List ℕ) : G (Block.chain η β js) ≤
      2 * (2*‖X‖) * (1/2)^hits k k js := by
    refine chain_discount η β G (by norm_num) hk hm (fun B => ?_) (fun B D => ?_)
      (fun B => ?_) js
    · exact (small _).trans (mul_le_mul_of_nonneg_left (transfer_bound B X) (by norm_num))
    · unfold G
      rw [transfer_join,reduce]
      exact (small _).trans (mul_le_mul_of_nonneg_left (transfer_bound B _) (by norm_num))
    · unfold G
      rw [transfer_join]
      exact h₁ _
  rw [product η β S,map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ js ∈ pieces n, L.conditioned n js * (2 * (2*‖X‖) * (1/2)^hits k k js) := by
      refine sum_le_sum fun js _ => ?_
      rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Law.conditioned_pos _ _ _)]
      exact mul_le_mul_of_nonneg_left (hG js) (L.conditioned_pos _ _).le
    _ = 2*(2*‖X‖)*(∑ js ∈ pieces n, L.conditioned n js * (1/2)^hits k k js) := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hd n) (by positivity : 0 ≤ 2*(2*‖X‖))).trans_eq
      (by ring)

end Mixing
end Quadratic
end Kpz.ThermalCurrent
