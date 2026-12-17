import Kpz.ThermalCurrent.VertexRayAxisC

/-!
# Excluding simultaneous coordinate changes

If one of two ordered columns lengthens by two while the other stays
fixed, the new rows have equal lengths. Their difference therefore
pairs trivially with the target weight. Yet the transition would be
a root operator obtained by bracketing that difference with a doubled
axis. This contradicts the highest-sector obstruction.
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

variable {j' s : F} {A B : ℕ}

lemma two_rows (δ : ℝ) (hi : i.val = A) (hj : j.val = A+1) :
    fundamental n δ (A+2) - fundamental n δ A = Pi.single i δ + Pi.single j δ := by
  funext t
  simp only [Pi.sub_apply,fundamental,Columns.box,Pi.add_apply,Pi.single_apply]
  split_ifs <;> first | omega | norm_num

include D H P

lemma no_jump (e : T.pair.graph.Adj j' s) (hn : A+2 ≤ n)
    (h₁ : wt j' = fundamental n δ (A+2) + fundamental n δ B)
    (h₂ : wt s = fundamental n δ A + fundamental n δ B)
    (hs : A + 2 ≤ B ∨ B ≤ A) : False := by
  let a : Fin n := ⟨A,by omega⟩
  let b : Fin n := ⟨A+1,by omega⟩
  have ha : a.val = A := rfl
  have hb : b.val = A+1 := rfl
  have hab : a < b := by omega
  obtain ⟨k,hk⟩ := D.sums H hab
  obtain ⟨l,hl⟩ := D.differences _ _ hab
  obtain ⟨p,hp⟩ := D.long b
  have he : wt j' - wt s = U.rootWeight k := by
    rw [h₁,h₂,add_sub_add_right_eq_sub,two_rows δ ha hb,hk]
  apply Reduction.edge_pairing H P e he (D.bracket_plus H hab hl hp hk)
  rw [hl,sub_dotProduct,single_dotProduct,single_dotProduct,h₁,
    Pi.add_apply,Pi.add_apply]
  simp only [fundamental,Columns.box,ha,hb]
  split_ifs <;> first | omega | ring

end SymplecticFrame
end Kpz.ThermalCurrent
