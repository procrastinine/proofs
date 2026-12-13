import Kpz.Profile.ScatterRational

/-!
# A polynomial bound on the orbit of a vector

Once a denominator is fixed, the vectors on which it clears the
matrix entries form a linear subspace. An intertwining relation for
one generator raises the denominator power by one.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {m n k : ℕ}
  {I : Set ℝ} {D : ℝ → ℂ} {V : ℝ → Matrix ι ι ℂ} {v : ι → ℂ}

def polynomialOrbit (I : Set ℝ) (D : ℝ → ℂ) (V : ℝ → Matrix ι ι ℂ) (k n : ℕ) :
    Submodule ℂ (ι → ℂ) where
  carrier := {v | ∃ P : ℝ → ι → ℂ, (∀ i, PolyBound (n*k) (fun t => P t i)) ∧
    ∀ t ∈ I, P t = D t ^ n • (V t *ᵥ v)}
  zero_mem' := ⟨fun _ => 0, fun _ => PolyBound.const _, by simp⟩
  add_mem' := by
    rintro x y ⟨P,hP,hx⟩ ⟨Q,hQ,hy⟩
    exact ⟨fun t => P t + Q t, fun i => (hP i).add (hQ i), fun t ht => by
      dsimp only; rw [hx t ht, hy t ht, mulVec_add, smul_add]⟩
  smul_mem' := by
    rintro c x ⟨P,hP,hx⟩
    exact ⟨fun t => c • P t, fun i => (hP i).const_mul c, fun t ht => by
      dsimp only; rw [hx t ht, mulVec_smul, smul_comm]⟩

lemma polynomialOrbit_top (h : ∀ t ∈ I, V t *ᵥ v = v) :
    v ∈ polynomialOrbit I D V k 0 :=
  ⟨fun _ => v, fun _ => PolyBound.const _, fun t ht => by rw [h t ht,pow_zero,one_smul]⟩

lemma polynomialOrbit_step {A : Matrix ι ι ℂ} {G : ℝ → Matrix ι ι ℂ}
    (hG : MatrixBound k G) (ht : ∀ t ∈ I, V t * (D t • A) = G t * V t)
    (h : v ∈ polynomialOrbit I D V k n) : A *ᵥ v ∈ polynomialOrbit I D V k (n+1) := by
  obtain ⟨P,hP,hx⟩ := h
  refine ⟨fun t => G t *ᵥ P t, ?_, ?_⟩
  · rw [Nat.succ_mul, Nat.add_comm]
    exact hG.mulVec hP
  intro t hi
  dsimp only; rw [hx t hi, mulVec_smul, mulVec_mulVec, ← ht t hi, ← mulVec_mulVec, smul_mulVec,
    mulVec_smul, smul_smul, pow_succ]

lemma polynomialOrbit_mono (hD : PolyBound k D) (h : v ∈ polynomialOrbit I D V k m) (hm : m ≤ n) :
    v ∈ polynomialOrbit I D V k n := by
  induction n,hm using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    obtain ⟨P,hP,hx⟩ := ih
    refine ⟨fun t => D t • P t, ?_, fun t hi => by dsimp only; rw [hx t hi, smul_smul, pow_succ']⟩
    rw [Nat.succ_mul, Nat.add_comm]
    exact fun i => hD.mul (hP i)

lemma polynomialOrbit_matrix (h : ∀ v, v ∈ polynomialOrbit I D V k n) :
    ∃ A : ℝ → Matrix ι ι ℂ, MatrixBound (n*k) A ∧ ∀ t ∈ I, A t = D t ^ n • V t := by
  have hi (j : ι) : ∃ P : ℝ → ι → ℂ, (∀ i, PolyBound (n*k) (fun t => P t i)) ∧
      ∀ t ∈ I, P t = D t ^ n • (V t *ᵥ Pi.single j 1) := h _
  choose P hP he using hi
  refine ⟨fun t => Matrix.of fun i j => P j t i, fun i j => hP j i, ?_⟩
  intro t ht
  ext i j
  simpa only [mulVec_single_one,Matrix.of_apply,Pi.smul_apply,Matrix.smul_apply,Matrix.col_apply] using congrFun (he j t ht) i

end Kpz.Profile.Scatter
