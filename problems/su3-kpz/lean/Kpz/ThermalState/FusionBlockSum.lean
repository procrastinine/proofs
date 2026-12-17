import Kpz.ThermalState.FusionSlotModule

/-!
# Symmetric and alternating sums over the fibres of a partition

For a partition of the tensor positions the same construction
symmetrizes a row or alternates a column. Both operators commute
with the diagonal spin.
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d n b m : ℕ} {ψ : Cfg d n → ℂ}

variable {c : ℕ} {y : Cfg c n} {p q : Fin n}

def blockPerms (y : Cfg c n) : Finset (Perm (Fin n)) :=
  univ.filter fun σ => ∀ p, y (σ p) = y p

lemma mem_blockPerms {σ : Perm (Fin n)} :
    σ ∈ blockPerms y ↔ ∀ p, y (σ p) = y p := by simp [blockPerms]

lemma swap_mem (he : y p = y q) : swap p q ∈ blockPerms y := by
  apply mem_blockPerms.mpr
  intro j
  by_cases hp : j = p
  · simp [hp,he]
  by_cases hq : j = q
  · simp [hq,he]
  rw [Equiv.swap_apply_of_ne_of_ne hp hq]

lemma block_mul {σ τ : Perm (Fin n)} (h : σ ∈ blockPerms y) (h' : τ ∈ blockPerms y) :
    σ*τ ∈ blockPerms y :=
  mem_blockPerms.mpr fun j => (mem_blockPerms.mp h (τ j)).trans (mem_blockPerms.mp h' j)

def parityWeight (alt : Bool) (σ : Perm (Fin n)) : ℂ :=
  if alt then (↑(↑(Perm.sign σ) : ℤ) : ℂ) else 1

lemma parity_mul (alt : Bool) (σ τ : Perm (Fin n)) :
    parityWeight alt (σ*τ) = parityWeight alt σ * parityWeight alt τ := by
  cases alt <;> simp [parityWeight]

lemma parity_swap (hp : p ≠ q) : parityWeight true (swap p q) = -1 := by
  simp [parityWeight,Perm.sign_swap hp]

def blockSum (alt : Bool) (y : Cfg c n) :
    (Cfg d n → ℂ) →ₗ[ℂ] (Cfg d n → ℂ) :=
  ∑ σ ∈ blockPerms y, parityWeight alt σ • relabel σ

lemma block_apply (alt : Bool) (y : Cfg c n) (ψ : Cfg d n → ℂ) :
    blockSum alt y ψ = ∑ σ ∈ blockPerms y, parityWeight alt σ • relabel σ ψ := by
  simp only [blockSum,LinearMap.sum_apply,LinearMap.smul_apply]

lemma block_unit (alt : Bool) (y : Cfg c n) (ψ : Cfg d n → ℂ) (a e : Fin d) :
    Gfull d n a e *ᵥ blockSum alt y ψ = blockSum alt y (Gfull d n a e *ᵥ ψ) := by
  simp only [block_apply,Matrix.mulVec_sum,Matrix.mulVec_smul,relabel_unit]

lemma parity_double (alt : Bool) (p q : Fin n) :
    parityWeight alt (swap p q) * parityWeight alt (swap p q) = 1 := by
  rw [← parity_mul,Equiv.swap_mul_self]
  cases alt <;> simp [parityWeight]

lemma block_left (he : y p = y q) (alt : Bool) (ψ : Cfg d n → ℂ) :
    relabel (swap p q) (blockSum alt y ψ) =
    parityWeight alt (swap p q) • blockSum alt y ψ := by
  simp only [block_apply,map_sum,map_smul,Finset.smul_sum]
  refine sum_bij' (fun σ _ => swap p q * σ) (fun σ _ => swap p q * σ)
    (fun _ h => block_mul (swap_mem he) h) (fun _ h => block_mul (swap_mem he) h) ?_ ?_ ?_
  · intro σ _
    rw [← mul_assoc,Equiv.swap_mul_self,one_mul]
  · intro σ _
    rw [← mul_assoc,Equiv.swap_mul_self,one_mul]
  · intro σ _
    rw [parity_mul,relabel_mul,smul_smul,← mul_assoc,parity_double,one_mul]

lemma block_right (he : y p = y q) (alt : Bool) (ψ : Cfg d n → ℂ) :
    blockSum alt y (relabel (swap p q) ψ) =
    parityWeight alt (swap p q) • blockSum alt y ψ := by
  simp only [block_apply,Finset.smul_sum]
  refine sum_bij' (fun σ _ => σ * swap p q) (fun σ _ => σ * swap p q)
    (fun _ h => block_mul h (swap_mem he)) (fun _ h => block_mul h (swap_mem he)) ?_ ?_ ?_
  · intro σ _
    rw [mul_assoc,Equiv.swap_mul_self,mul_one]
  · intro σ _
    rw [mul_assoc,Equiv.swap_mul_self,mul_one]
  · intro σ _
    rw [parity_mul,relabel_mul,smul_smul,mul_comm (parityWeight alt σ),← mul_assoc,
      parity_double,one_mul]

lemma alternating_zero (he : y p = y q) (hp : p ≠ q)
    (hf : relabel (swap p q) ψ = ψ) : blockSum true y ψ = 0 := by
  have hx := block_right he true ψ
  rw [hf,parity_swap hp,neg_smul,one_smul] at hx
  funext w
  have heq : blockSum true y ψ w = -blockSum true y ψ w := congrFun hx w
  change blockSum true y ψ w = 0
  linear_combination heq / 2

end Kpz.ThermalState.Fusion
