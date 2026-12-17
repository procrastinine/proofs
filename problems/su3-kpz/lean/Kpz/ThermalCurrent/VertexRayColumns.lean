import Kpz.ThermalCurrent.VertexRayShape
import Kpz.ThermalCurrent.VertexPowerLevi

/-!
# Determining the coordinates of every sector

Subtracting the highest weight of the first factor leaves a weight
of the second. Its grading and
dominance give the two-column description without a separate tensor
product decomposition.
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

include D H P

lemma nonnegative (j : F) (a : Fin n) : 0 ≤ wt j a := by
  obtain ⟨k,hk⟩ := D.long a
  have : Nonempty J := ⟨k⟩
  obtain ⟨X,hX,hj,he⟩ := P.source j
  have h := RootBasis.dominant_pairing H.positive hX he (P.weight j X hj he) (H.faithful k)
  rw [hk,add_dotProduct,single_dotProduct] at h
  exact nonneg_of_mul_nonneg_right (by linarith) D.pos

include hx

theorem columns [NeZero n] (hr : r ≤ n) (j : F) :
    ∃ u v, v ≤ u ∧ u ≤ r ∧ u+v ≤ n ∧ wt j = Columns.weight n δ u v := by
  have : Nonempty J := ⟨(D.long 0).choose⟩
  have ha := RootBasis.ordered_coordinates P H.positive D.pos (by
    intro a b hab
    obtain ⟨k,hk⟩ := D.differences a b hab
    exact ⟨k,H.faithful k,hk⟩) j
  obtain ⟨y,hy,hn⟩ := Branching.nonzero (PowerPair.levi H hx P j)
  have hy' := of_row hy hn
  apply D.shape ha
  · intro a
    have h := D.ternary H hx hy'.square hy'.square_ne a
    have h₀ := D.nonnegative H P j a
    simp only [Pi.sub_apply,fundamental,Columns.box] at h
    split at h <;> norm_num at h <;> rcases h with h|h|h <;> first
      | exact Or.inl (by linarith [D.pos])
      | exact Or.inr (Or.inl (by linarith [D.pos]))
      | exact Or.inr (Or.inr (by linarith [D.pos]))
  obtain ⟨m,hm⟩ := D.grading_weight H hx hr hy'.square hy'.square_ne
  rw [dotProduct_sub,grade D.norm hr] at hm
  exact ⟨m,by linarith⟩

end SymplecticFrame
end Kpz.ThermalCurrent
