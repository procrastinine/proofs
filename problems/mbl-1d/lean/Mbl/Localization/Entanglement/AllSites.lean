module

public import Mbl.Localization.Entanglement.AllCuts

/-!
# Simultaneous entropy and rank bounds for every subset of a spin system

Sites can have different Hilbert space dimensions. With a common
dimension bound and at most n+1 sectors, the loss in effective dimension
is at most a constant times n+u outside a set of upper density exp(−u).
The Hamiltonian need not have any particular geometry.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Entanglement

open Matrix Finset Mbl.Memory Mbl.LateTime
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker ComplexConjugate


/-- Dimension-dependent constant for the common-time estimate. -/
def siteConstant (d : ℕ) : ℝ := (4 * Real.exp 1 + 2) * (3 + 2 * Real.log d)

/-- A moment order which suffices for every cut at once. -/
def siteOrder (n d : ℕ) (u : ℝ) : ℕ :=
  ⌈u + 1 + (n:ℝ) * (1 + 2 * Real.log d)⌉₊

lemma site_order {n d : ℕ} {u : ℝ} (hn : 0 < n) (hd : 0 < d) (hu : 0 ≤ u) :
    n + 1 ≤ siteOrder n d u ∧
    cutCost (siteOrder n d u) ≤ siteConstant d * ((n:ℝ)+u) := by
  let x := u + 1 + (n:ℝ) * (1 + 2 * Real.log d)
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.log_nonneg hd'
  have hx : 0 ≤ x := by unfold x; positivity
  constructor
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add,Nat.cast_one]
    refine le_trans ?_ (Nat.le_ceil x)
    unfold x
    nlinarith
  · rw [siteConstant, cutCost, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (Nat.ceil_lt_add_one hx).le.trans ?_
    unfold x
    nlinarith

lemma site_dimension {n d D : ℕ} (hd : 0 < d) (hD : D ≤ d^n) (u : ℝ) :
    ((2:ℝ)^n) * (2*(D:ℝ)^2) ≤ Real.exp ((siteOrder n d u:ℝ) - u) := by
  have hD' : (D:ℝ) ≤ (d:ℝ)^n := by exact_mod_cast hD
  have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have he : ((d:ℝ)^n)^2 = Real.exp (2*((n:ℝ)*Real.log d)) := by
    rw [two_mul, Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity), sq]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (by norm_num) h2 n)
    (mul_le_mul h2 (pow_le_pow_left₀ (by positivity) hD' 2) (sq_nonneg _) (Real.exp_pos _).le)
    (by positivity) (by positivity)) ?_
  rw [he, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  unfold siteOrder
  linarith [Nat.le_ceil (u + 1 + (n:ℝ)*(1+2*Real.log d))]

variable {N κ : Type*} [Fintype N] [DecidableEq N] [Fintype κ]
    {X : N → Type*} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Nonempty (X i)]

/-- Group the indices of a tensor-product basis according to a subset of sites. -/
def siteCut (X : N → Type*) (S : Finset N) :
    ((i : N) → X i) ≃ ((i : S) → X i.val) × ((i : {j // j ∉ S}) → X i.val) :=
  Equiv.piEquivPiSubtypeProd (· ∈ S) X

/-- A single set of times works for every spatial partition, including
disconnected subsets. The estimate is uniform in the eigenbasis. -/
theorem choi_all_sites [Nonempty N] {s : ((i : N) → X i) → κ}
    {E : ((i : N) → X i) → ℝ} {H U : Matrix ((i : N) → X i) ((i : N) → X i) ℂ}
    (hu : U ∈ unitary (Matrix ((i : N) → X i) ((i : N) → X i) ℂ))
    (he : coords U H = realDiag E) (h : Nonresonance.TraceRelations s E)
    (hk : Fintype.card κ ≤ Fintype.card N + 1)
    {d : ℕ} (hd : ∀ i, Fintype.card (X i) ≤ d) {u : ℝ} (hpos : 0 ≤ u) :
    upperDensity {t | ¬ ∀ S, Spread
      (reindex (siteCut X S) (siteCut X S) (propagator H (-t)))
      (siteConstant d * ((Fintype.card N : ℝ)+u))} ≤ Real.exp (-u) := by
  have hd' := Fintype.card_pos.trans_le (hd (Classical.arbitrary N))
  obtain ⟨horder,hcost⟩ := site_order (n := Fintype.card N) Fintype.card_pos hd' hpos
  have hD : Fintype.card ((i : N) → X i) ≤ d^(Fintype.card N) := by
    rw [Fintype.card_pi]
    refine (Finset.prod_le_prod (fun i _ => hd i)).trans_eq ?_
    rw [prod_const, card_univ]
  refine choi_common (siteCut X) hu he h (Nat.succ_pos _ |>.trans_le horder)
    (hk.trans horder) hcost ?_
  rw [Fintype.card_finset, Nat.cast_pow, Nat.cast_ofNat]
  exact site_dimension hd' hD u

end Mbl.Localization.Entanglement
