import Kpz.Profile.LimitEmbedding

/-!
# Normalized traces under changes of register

Every unital representation of a finite matrix algebra preserves
its normalized trace. In particular adjoining spectator registers
preserves the norm of every finite row error.
-/
noncomputable section

open Filter Topology Matrix Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.Profile.Cut

variable {α β : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β] {d : ℕ} [NeZero d]


variable (f : Matrix α α ℂ →ₐ[ℂ] Matrix β β ℂ)

omit [Nonempty α] [Nonempty β] in
private lemma trace_diagonal (A : Matrix α α ℂ) (j : α) :
    (Fintype.card α : ℂ) * trace (f (Matrix.single j j (1:ℂ) * A)) =
      A j j * (Fintype.card β : ℂ) := by
  have eq (i : α) : trace (f (Matrix.single j j (1:ℂ) * A)) =
      trace (f (A j j • Matrix.single i i (1:ℂ))) := by
    have hs : Matrix.single i j (1:ℂ) * A * Matrix.single j i (1:ℂ) =
        A j j • Matrix.single i i (1:ℂ) := by
      rw [single_mul_mul_single,Matrix.smul_single,smul_eq_mul,one_mul]
    conv_rhs =>
      rw [← hs,map_mul,map_mul,trace_mul_cycle,← map_mul,← map_mul,
        single_mul_single_same,one_mul]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => eq i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← trace_sum,← map_sum,
    ← Finset.smul_sum,Matrix.sum_single_one,map_smul,map_one,trace_smul,trace_one,
    smul_eq_mul] at h
  exact h

theorem trace_representation (A : Matrix α α ℂ) : tauA (f A) = tauA A := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => trace_diagonal f A j)
  rw [← Finset.mul_sum,← trace_sum,← map_sum,← Finset.sum_mul,Matrix.sum_single_one,
    Matrix.one_mul,← Finset.sum_mul] at h
  have ha : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hb : (Fintype.card β : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [tauA,tauA]
  field_simp
  rw [mul_comm (trace (f A)),mul_comm _ (trace A)]
  exact h

lemma norm_representation (hf : ∀ A, (f A)ᴴ = f Aᴴ) (A : Matrix α α ℂ) :
    normalizedHS (f A) = normalizedHS A := by
  apply (sq_eq_sq₀ (normalizedHS_nonneg _) (normalizedHS_nonneg _)).mp
  rw [normalizedHS_sq,normalizedHS_sq,hf,← map_mul,trace_representation]

end Kpz.Profile.Cut
