import Kpz.ThermalCurrent.VertexRayJump

/-!
# Parity from the allowable transitions

The length bound on every spin edge in the two-column graph is two.
An edge of unchanged parity would therefore leave both columns fixed
or lengthen just one by two. Multiplicity one excludes the former, and
the commutator obstruction excludes the latter.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open Kpz.ThermalRegister.Casimir Kpz.Yangian.Columns
open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

namespace SymplecticFrame

variable {i j a b : Fin n} {k l p : J} {y z : Matrix (Fin d) Unit ℂ}
    (D : SymplecticFrame U δ) (H : RootFrame U ρ)
    (hx : U.HighestColumn (fundamental n δ r) x)

variable {F : Type} [Fintype F] {T : TensorSquare V F} {wt : F → Fin n → ℝ}
    (P : T.pair.HighestSectors U U.H U.E wt)

variable {s t : F} {u v w z' : ℕ}

lemma as_columns (n : ℕ) (δ : ℝ) (u v : ℕ) :
    Columns.weight n δ u v =
      fundamental n δ (u-v) + fundamental n δ (u+v) := by
  funext t
  rw [Columns.weight,Columns.row,Pi.add_apply,fundamental,fundamental,Nat.cast_add,mul_add]

private lemma same_parity (hu : v ≤ u) (hw : z' ≤ w) (h₁ : u ≤ r) (h₂ : w ≤ r)
    (he : (r-u+v)%2 = (r-w+z')%2) :
    (u-v)%2 = (w-z')%2 ∧ (u+v)%2 = (w+z')%2 := by omega

private lemma column_alternatives {a b c d : ℕ}
    (h₁ : a%2 = b%2) (h₂ : c%2 = d%2) (hd : distance a b + distance c d ≤ 2) :
    (a = b ∧ c = d) ∨ (a = b+2 ∧ c = d) ∨ (b = a+2 ∧ c = d) ∨
    (a = b ∧ c = d+2) ∨ (a = b ∧ d = c+2) := by
  have l {m n : ℕ} (h : m%2 = n%2) : m = n ∨ m ≥ n + 2 ∨ n ≥ m + 2 := by omega
  unfold distance at hd
  rcases l h₁ with h|h|h <;> rcases l h₂ with h'|h'|h' <;> omega

include D H P

lemma distance_bound [Nonempty J] (e : T.pair.graph.Adj s t)
    (hs : wt s = Columns.weight n δ u v) (ht : wt t = Columns.weight n δ w z') :
    ∑ i ∈ Finset.range n, distance (Columns.row u v i) (Columns.row w z' i) ≤ 2 := by
  have h : ∑ i, |(wt s - wt t) i| ≤ 2*δ := by
    obtain ⟨a,ha⟩ := H.chamber
    rcases P.selection H.positive.ne' ha e with he|⟨k,he⟩|⟨k,he⟩
    · rw [he]
      simp only [Pi.zero_apply,abs_zero,Finset.sum_const_zero]
      exact mul_nonneg (by norm_num) D.pos.le
    · rw [he]
      exact Columns.root_bound D.pos (D.roots k)
    rw [he]
    simpa only [Pi.neg_apply,abs_neg] using Columns.root_bound D.pos (D.roots k)
  rw [hs,ht,Columns.sum_weight D.pos,mul_comm 2,mul_le_mul_iff_right₀ D.pos] at h
  exact_mod_cast h

theorem parity_step [Nonempty J] (e : T.pair.graph.Adj s t)
    (hi : Function.Injective wt)
    (hs : wt s = Columns.weight n δ u v) (ht : wt t = Columns.weight n δ w z')
    (hs₁ : v ≤ u) (ht₁ : z' ≤ w) (hs₂ : u+v ≤ n) (ht₂ : w+z' ≤ n)
    (hs₃ : u ≤ r) (ht₃ : w ≤ r) :
    (r-u+v)%2 ≠ (r-w+z')%2 := by
  intro he
  have hd := D.distance_bound H P e hs ht
  rw [Columns.total_distance hs₂ ht₂] at hd
  obtain ⟨hp,hq⟩ := same_parity hs₁ ht₁ hs₃ ht₃ he
  have h := column_alternatives hp hq hd
  rw [as_columns] at hs ht
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact e.ne (hi (by rw [hs,ht,h₁,h₂]))
  · rw [h₁,h₂] at hs
    exact D.no_jump H P e (by omega) hs ht (by omega)
  · rw [h₁,← h₂] at ht
    exact D.no_jump H P e.symm (by omega) ht hs (by omega)
  · rw [h₁,h₂,add_comm (fundamental _ _ _)] at hs
    rw [add_comm (fundamental _ _ _)] at ht
    exact D.no_jump H P e (by omega) hs ht (by omega)
  rw [← h₁,h₂,add_comm (fundamental _ _ _)] at ht
  rw [add_comm (fundamental _ _ _)] at hs
  exact D.no_jump H P e.symm (by omega) ht hs (by omega)

end SymplecticFrame
end Kpz.ThermalCurrent
