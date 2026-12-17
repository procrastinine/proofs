import Kpz.ThermalCorrected.CorrectedLine

/-!
# Absolute weights of lists of connected blocks

The transfer of a complete unmarked block is a scalar. Its sign
may vary from block to block. Once the sum of absolute weights is
less than one, the entire list expansion can be estimated directly,
including the first moment of its physical duration.
-/

noncomputable section

open Finset Filter MeasureTheory
open scoped Topology

namespace Kpz.ThermalTransport.FiniteRow.Renewal

variable {I J : Type} {n : ℕ} {ρ σ : ℝ}

def weight {R : Type} [Monoid R] (p : I → R) (w : List I) := (w.map p).prod

def duration (l : I → ℕ) (w : List I) := (w.map l).sum

variable {p : I → ℝ} {l : I → ℕ}

lemma weight_nonneg (hp : ∀ i, 0 ≤ p i) (w : List I) : 0 ≤ weight p w := by
  induction w with
  | nil => simp [weight]
  | cons i w ih =>
    rw [show weight p (i::w) = p i*weight p w by simp [weight]]
    exact mul_nonneg (hp i) ih

lemma independent {q : J → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (hs : HasSum p ρ) (ht : HasSum q σ) :
    HasSum (fun z : I × J => p z.1 * q z.2) (ρ * σ) :=
  hs.mul ht (hs.summable.mul_of_nonneg ht.summable hp hq)

lemma fixed_mass (hp : ∀ i, 0 ≤ p i) (hs : HasSum p ρ) (n : ℕ) :
    HasSum (fun u : Fin n → I => weight p (List.ofFn u)) (ρ^n) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [pow_succ']
    apply (Fin.consEquiv (fun _ : Fin (n+1) => I)).hasSum_iff.mp
    refine (independent hp (fun u => weight_nonneg hp (List.ofFn u)) hs ih).congr_fun ?_
    intro z
    simp [Function.comp_def,Fin.consEquiv_apply,weight]

lemma fixed_moment (hp : ∀ i, 0 ≤ p i) (hs : HasSum p ρ)
    (hl : HasSum (fun i => p i * (l i:ℝ)) σ) (n : ℕ) :
    HasSum (fun u : Fin n → I =>
      weight p (List.ofFn u) * (duration l (List.ofFn u):ℝ)) ((n:ℝ)*ρ^(n-1)*σ) := by
  induction n with
  | zero => simp [duration]
  | succ n ih =>
    have hm := fixed_mass hp hs n
    have h₁ := independent (q:=fun u : Fin n → I => weight p (List.ofFn u))
      (p:=fun i => p i*(l i:ℝ))
      (fun i => mul_nonneg (hp i) (by positivity))
      (fun u => weight_nonneg hp (List.ofFn u)) hl hm
    have h₂ := independent (q:=fun u : Fin n → I =>
        weight p (List.ofFn u)*(duration l (List.ofFn u):ℝ))
      hp (fun u => mul_nonneg (weight_nonneg hp _) (by positivity)) hs ih
    apply (Fin.consEquiv (fun _ : Fin (n+1) => I)).hasSum_iff.mp
    have hv : ((n+1:ℕ):ℝ)*ρ^(n+1-1)*σ =
        σ*ρ^n + ρ*((n:ℝ)*ρ^(n-1)*σ) := by
      cases n with
      | zero => simp [mul_comm]
      | succ n => simp [pow_succ]; ring
    rw [hv]
    refine (h₁.add h₂).congr_fun ?_
    intro z
    simp only [Function.comp_def,Fin.consEquiv_apply,List.ofFn_cons,weight,duration,
      List.map_cons,List.prod_cons,List.sum_cons,Nat.cast_add]
    ring

lemma sum_by_length {f : List I → ℝ} {b : ℕ → ℝ} {s : ℝ} (hf : ∀ w, 0 ≤ f w)
    (hb : ∀ n, HasSum (fun u : Fin n → I => f (List.ofFn u)) (b n))
    (hs : HasSum b s) : HasSum f s := by
  let e := (List.equivSigmaTuple (α:=I)).symm
  apply e.hasSum_iff.mp
  have ha : Summable (f ∘ e) := by
    apply (summable_sigma_of_nonneg (f:=f ∘ e) (fun w => hf (e w))).mpr
    exact ⟨fun n => (hb n).summable,hs.summable.congr fun n => (hb n).tsum_eq.symm⟩
  have ht : HasSum b (∑' i, (f ∘ e) i) := ha.hasSum.sigma hb
  exact ha.hasSum_iff.mpr (ht.unique hs)

theorem list_mass (hp : ∀ i, 0 ≤ p i) (hs : HasSum p ρ) (hρ : ρ < 1) :
    HasSum (weight p) (1-ρ)⁻¹ :=
  sum_by_length (weight_nonneg hp) (fixed_mass hp hs)
    (hasSum_geometric_of_lt_one ((tsum_nonneg hp).trans_eq hs.tsum_eq) hρ)

private lemma weighted_geometric (h₀ : 0 ≤ ρ) (hρ : ρ < 1) :
    HasSum (fun n : ℕ => (n:ℝ)*ρ^(n-1)*σ) (σ/(1-ρ)^2) := by
  have hu := hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_of_nonneg h₀] : ‖ρ‖ < 1)
  have hv := hasSum_geometric_of_lt_one h₀ hρ
  rw [← hasSum_nat_add_iff' 1]
  have he : σ/(1-ρ)^2 - ∑ i ∈ range 1, (i:ℝ)*ρ^(i-1)*σ =
      (ρ/(1-ρ)^2+(1-ρ)⁻¹)*σ := by
    simp only [sum_range_one,Nat.cast_zero,zero_mul,sub_zero]
    have hz := (sub_pos.mpr hρ).ne'
    field_simp
    ring
  rw [he]
  exact ((hu.add hv).mul_right σ).congr_fun fun n => by simp [add_mul]

theorem list_moment (hp : ∀ i, 0 ≤ p i) (hs : HasSum p ρ)
    (hl : HasSum (fun i => p i * (l i:ℝ)) σ) (hρ : ρ < 1) :
    HasSum (fun w => weight p w * (duration l w:ℝ)) (σ/(1-ρ)^2) :=
  sum_by_length (fun w => mul_nonneg (weight_nonneg hp w) (by positivity))
    (fixed_moment hp hs hl) (weighted_geometric ((tsum_nonneg hp).trans_eq hs.tsum_eq) hρ)

end Kpz.ThermalTransport.FiniteRow.Renewal

