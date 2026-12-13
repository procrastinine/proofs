import Kpz.Profile.ScatterOrbitEmbedding

/-!
# Removing one invariant summand

Subtracting the projection of an isometric pencil embedding preserves
all reduction conditions. The fixed space of the resulting projection
has strictly smaller dimension.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix

namespace Kpz.Profile.Scatter.Pencil

variable {ι κ d : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Fintype d] [LinearOrder d]
  {P : Pencil d (Matrix ι ι ℂ)} {Q : Pencil d (Matrix κ κ ℂ)}
  {T : Matrix κ κ ℂ} {U : Matrix κ ι ℂ}

def fixed (T : Matrix κ κ ℂ) : Submodule ℂ (κ → ℂ) where
  carrier := {v | T *ᵥ v = v}
  zero_mem' := mulVec_zero _
  add_mem' := by
    intro x y hx hy
    exact (mulVec_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' := by
    intro c x hx
    exact (mulVec_smul _ _ _).trans (congrArg (c • ·) hx)

lemma fixed_mul (h : ∀ v, U *ᵥ v ∈ fixed T) : T * U = U := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec]
  exact h _

structure Reduces (Q : Pencil d (Matrix κ κ ℂ)) (T : Matrix κ κ ℂ) : Prop where
  proj : T * T = T
  adj : Tᴴ = T
  linear : ∀ i j, Commute T (Q.S i j)
  constant : ∀ i j, Commute T (Q.C i j)

lemma Reduces.one : Q.Reduces 1 :=
  ⟨one_mul _, conjTranspose_one, fun _ _ => Commute.one_left _, fun _ _ => Commute.one_left _⟩

lemma Reduces.zero_of_fixed (ht : Q.Reduces T) (h : fixed T = ⊥) : T = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [zero_mulVec]
  apply (Submodule.eq_bot_iff _).mp h
  change T *ᵥ (T *ᵥ _) = _
  rw [mulVec_mulVec, ht.proj]

lemma stable_fixed {A : Matrix d d (Matrix κ κ ℂ)} (h : ∀ i j, Commute T (A i j)) :
    Stable (fixed T) A := by
  intro i j v hv
  change T *ᵥ v = v at hv
  change T *ᵥ A i j *ᵥ v = _
  rw [mulVec_mulVec, (h i j).eq, ← mulVec_mulVec, hv]

lemma Reduces.remove (ht : Q.Reduces T) (hu : P.Embeds Q U)
    (hf : ∀ v, U *ᵥ v ∈ fixed T) : Q.Reduces (T - U * Uᴴ) := by
  have h₁ := fixed_mul hf
  have h₂ := congrArg Matrix.conjTranspose h₁
  rw [conjTranspose_mul, ht.adj] at h₂
  constructor
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, ht.proj, ← Matrix.mul_assoc T, h₁,
      Matrix.mul_assoc U Uᴴ T, h₂, Matrix.mul_assoc U Uᴴ, ← Matrix.mul_assoc Uᴴ,
      hu.isometry, Matrix.one_mul, sub_self, sub_zero]
  · rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, ht.adj]
  · intro i j
    apply (ht.linear i j).sub_left
    show _ * _ = _ * _
    rw [Matrix.mul_assoc, hu.linear_adj, ← Matrix.mul_assoc, hu.linear, Matrix.mul_assoc]
  intro i j
  apply (ht.constant i j).sub_left
  show _ * _ = _ * _
  rw [Matrix.mul_assoc, hu.constant_adj, ← Matrix.mul_assoc, hu.constant, Matrix.mul_assoc]

lemma Reduces.dimension (ht : Q.Reduces T) (hu : P.Embeds Q U)
    (hf : ∀ v, U *ᵥ v ∈ fixed T) :
    Module.finrank ℂ (fixed (T - U * Uᴴ)) < Module.finrank ℂ (fixed T) := by
  have h₁ := fixed_mul hf
  apply Submodule.finrank_lt_finrank_of_lt
  constructor
  · intro z hz
    change (T - U * Uᴴ) *ᵥ z = z at hz
    change T *ᵥ z = z
    rw [← hz, mulVec_mulVec, Matrix.mul_sub, ht.proj, ← Matrix.mul_assoc T, h₁]
  intro h
  have h₂ := fixed_mul (T := T - U * Uᴴ) (U := U) (fun v => h (hf v))
  rw [Matrix.sub_mul, h₁, Matrix.mul_assoc, hu.isometry, Matrix.mul_one, sub_self] at h₂
  have h₃ := hu.isometry
  rw [← h₂, Matrix.mul_zero] at h₃
  exact zero_ne_one h₃

def Consistent (P : Pencil d (Matrix ι ι ℂ)) (Q : Pencil d (Matrix κ κ ℂ))
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) : Prop :=
  ∀ U, P.Embeds Q U → U * A = B * U

lemma Consistent.trace_projection {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hc : P.Consistent Q A B) (hu : P.Embeds Q U) :
    trace (U * Uᴴ * B) = trace A := by
  rw [trace_mul_cycle, ← hc U hu, trace_mul_comm, ← Matrix.mul_assoc, hu.isometry, Matrix.one_mul]

end Kpz.Profile.Scatter.Pencil
