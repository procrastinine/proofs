import Kpz.ThermalCurrent.VertexRayDegree

/-!
# The missing short edges on a spinor square

Only the final pair of consecutive exterior degrees can be joined
by a short-root edge. At lower degrees the short root is a sum of
a difference and the next short root. The latter pairs trivially
with the target column, violating the edge obstruction.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


open Kpz.ThermalRegister.Casimir
open scoped ComplexOrder

variable {N d n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {J : Type} [Fintype J] {U : RootBasis V (Fin n) J}
    {ρ μ η ξ : Fin n → ℝ} {δ : ℝ} {X Y : One d}
    {x : Matrix (Fin d) Unit ℂ}

namespace OddFrame

variable (D : OddFrame U) (H : RootFrame U ρ)
    (hx : U.HighestColumn (fun _ => 1/2) x)


variable {F : Type} [Fintype F] {Q : PairSpectrum V V F} {wt : F → Fin n → ℝ}
    {k : F ↪ Fin (n+1)} {i j : F} (P : Q.HighestSectors U U.H U.E wt)
    (hk : ∀ l, wt l = column (k l))

include D H P hk

private lemma last_step {a : Fin n} {q : J}
    (e : Q.graph.Adj j i) (hs : wt j - wt i = U.rootWeight q)
    (ha : U.rootWeight q = Pi.single a 1) : (k j).val = n := by
  have : Nonempty J := ⟨q⟩
  by_contra h
  let b : Fin n := ⟨(k j).val,by omega⟩
  have hab : a < b := by
    have ht := congrFun (hs.trans ha) a
    rw [Pi.sub_apply,hk,hk,Pi.single_eq_same,column,column] at ht
    change a.val < (k j).val
    split at ht
    · assumption
    split at ht <;> norm_num at ht
  obtain ⟨p,hp⟩ := D.short b
  obtain ⟨r,hr⟩ := D.differences _ _ hab
  have he : U.rootWeight q = U.rootWeight p + U.rootWeight r := by rw [ha,hp,hr]; abel
  have hn : U.values (U.rootWeight p) r < 0 := by
    change U.rootWeight p ⬝ᵥ U.rootWeight r < 0
    rw [hp,hr,single_dotProduct,Pi.sub_apply,Pi.single_eq_same,Pi.single_eq_of_ne hab.ne.symm]
    norm_num
  have hc := RootBasis.add_at H.positive H.distinct (H.faithful p) (H.faithful r) hn he
  apply Reduction.edge_pairing H P e hs hc
  simp [hp,hk,single_dotProduct,column,b]

private lemma increasing [Nonempty J] (e : Q.graph.Adj j i) (hlt : k i < k j) :
    (k j).val = (k i).val + 2 ∨ ((k j).val = n ∧ (k i).val+1 = n) := by
  obtain ⟨u,hu⟩ := H.chamber
  have hp : (k i).val < ((k j).val:ℝ) := by exact_mod_cast hlt
  have hg : (fun _ => 1) ⬝ᵥ (wt j - wt i) = ((k j).val:ℝ) - (k i).val := by
    rw [dotProduct_sub,hk,hk,column_sum,column_sum]
  rcases P.selection H.positive.ne' hu e with hz|⟨q,hq⟩|⟨q,hq⟩
  · rw [hz,dotProduct_zero] at hg
    linarith
  · rw [hq] at hg
    rcases D.roots q with ⟨a,ha⟩|⟨a,b,_,ha|ha⟩
    · have hm := D.last_step H P hk e hq ha
      rw [ha,dotProduct_single] at hg
      have hh : ((k i).val:ℝ) + 1 = n := by rw [hm] at hg; linarith
      exact Or.inr ⟨hm,by exact_mod_cast hh⟩
    · rw [ha,dotProduct_add,dotProduct_single,dotProduct_single] at hg
      have hh : ((k j).val:ℝ) = (k i).val + 2 := by linarith
      exact Or.inl (by exact_mod_cast hh)
    rw [ha,dotProduct_sub,dotProduct_single,dotProduct_single] at hg
    linarith
  rw [hq,dotProduct_neg] at hg
  rcases D.roots q with ⟨a,ha⟩|⟨a,b,_,ha|ha⟩ <;>
    simp only [ha,dotProduct_add,dotProduct_sub,dotProduct_single] at hg <;> linarith

theorem step [Nonempty J] (e : Q.graph.Adj j i) :
    (k j).val = (k i).val+2 ∨ (k i).val = (k j).val+2 ∨
    ((k j).val = n ∧ (k i).val+1 = n) ∨ ((k i).val = n ∧ (k j).val+1 = n) := by
  rcases lt_or_gt_of_ne (k.injective.ne e.ne) with h|h
  · rcases D.increasing H P hk e.symm h with h|h
    · exact Or.inr (Or.inl h)
    exact Or.inr (Or.inr (Or.inr h))
  rcases D.increasing H P hk e h with h|h
  · exact Or.inl h
  exact Or.inr (Or.inr (Or.inl h))

end OddFrame
end Kpz.ThermalCurrent
