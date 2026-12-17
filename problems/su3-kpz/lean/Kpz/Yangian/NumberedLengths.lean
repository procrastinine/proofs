import Kpz.Yangian.DiagramRule
import Kpz.Yangian.Necessity

/-!
# Lengths of the numbered simple roots

The symmetrizer of the Cartan matrix determines all simple lengths
up to one common factor by connectedness. Both the site and the
numbered diagram use longest roots of squared length two.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent
open Kpz.ThermalRegister.Casimir
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type} [Fintype I] [Fintype J] {R : RootBasis V I J}
    {ρ : I → ℝ} {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {T : Dynkin} {D : DiagramData R T} {f : Fin T.rank → ℕ}


namespace Dynkin

def squareLength : Dynkin → ℕ → ℝ
  | B r, i => if i = r then 1 else 2
  | C r, i => if i = r then 2 else 1
  | F4, i => if i = 3 ∨ i = 4 then 1 else 2
  | G2, i => if i = 1 then 2/3 else 2
  | _, _ => 2

lemma squareLength_bounds (T : Dynkin) (i : ℕ) :
    0 < T.squareLength i ∧ T.squareLength i ≤ 2 := by
  cases T <;> simp only [squareLength] <;> (try split_ifs) <;> norm_num

lemma exists_long (hv : T.Valid) : ∃ i : Fin T.rank, T.squareLength (i.val+1) = 2 := by
  cases T with
  | B r =>
    have hv' : 2 ≤ r := hv
    exact ⟨⟨0,by simp [rank]; omega⟩,by simp [squareLength,show 1 ≠ r by omega]⟩
  | C r =>
    have : 2 ≤ r := hv
    exact ⟨⟨r-1,by simp [rank]; omega⟩,by simp [squareLength,Nat.sub_add_cancel (by omega : 1 ≤ r)]⟩
  | G2 => exact ⟨⟨1,by decide⟩,by norm_num [squareLength]⟩
  | _ =>
    refine ⟨⟨0,by simp only [rank]; simp only [Valid] at hv; omega⟩,?_⟩
    rfl

set_option maxHeartbeats 600000 in
lemma symmetrizer (i j : Fin T.rank) :
    T.squareLength (i.val+1) * (T.cartan (i.val+1) (j.val+1) : ℝ) =
    T.squareLength (j.val+1) * (T.cartan (j.val+1) (i.val+1) : ℝ) := by
  have h₁ := i.isLt
  have h₂ := j.isLt
  cases T <;> simp only [rank,squareLength,cartan,Bool.or_comm] at * <;> split_ifs <;>
    first | rfl | omega | norm_num

end Dynkin

namespace DiagramData

lemma gram (D : DiagramData R T) (i j : Fin T.rank) :
    2 * (D.node i ⬝ᵥ D.node j) = D.sq i * (T.cartan (i.val+1) (j.val+1) : ℝ) := by
  have he := D.entries i j
  rw [R.values_swap] at he
  change D.node i ⬝ᵥ D.node j = D.sq i / 2 * _ at he
  rw [he]
  ring

lemma ratio_edge (D : DiagramData R T) {i j : Fin T.rank} (h : D.Edge i j) :
    D.sq i / T.squareLength (i.val+1) = D.sq j / T.squareLength (j.val+1) := by
  have he := Dynkin.symmetrizer i j
  have hi := D.gram i j
  have hj := D.gram j i
  rw [dotProduct_comm] at hj
  have hn : (T.cartan (i.val+1) (j.val+1) : ℝ) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at hi
    exact (mul_neg_of_pos_of_neg zero_lt_two h).ne hi
  rw [div_eq_div_iff (T.squareLength_bounds _).1.ne' (T.squareLength_bounds _).1.ne']
  apply mul_right_cancel₀ hn
  linear_combination T.squareLength (j.val+1) * (hj - hi) - D.sq j * he

lemma ratio (D : DiagramData R T) (i j : Fin T.rank) :
    D.sq i / T.squareLength (i.val+1) = D.sq j / T.squareLength (j.val+1) := by
  classical
  let S := univ.filter (fun k : Fin T.rank =>
    D.sq k / T.squareLength (k.val+1) = D.sq i / T.squareLength (i.val+1))
  by_contra hn
  have hs : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hu : S ≠ univ := fun h => hn (mem_filter.mp
    (show j ∈ S by rw [h]; exact mem_univ j)).2.symm
  obtain ⟨p,hp,q,hq,he⟩ := D.connected S hs hu
  exact hq (mem_filter.mpr ⟨mem_univ _,(D.ratio_edge (i:=p) (j:=q) he).symm.trans
    (mem_filter.mp hp).2⟩)

theorem lengths (D : DiagramData R T) (fr : RootFrame R ρ) (i : Fin T.rank) :
    D.sq i = T.squareLength (i.val+1) := by
  obtain ⟨p,hp⟩ := D.long_simple fr
  change D.sq p = 2 at hp
  obtain ⟨q,hq⟩ := Dynkin.exists_long D.valid
  have hu : D.sq i / T.squareLength (i.val+1) = 1 := by
    apply le_antisymm
    · rw [D.ratio i q,hq,div_le_iff₀ zero_lt_two,one_mul]
      exact fr.short _
    rw [D.ratio i p,hp,le_div_iff₀ (T.squareLength_bounds _).1,one_mul]
    exact (T.squareLength_bounds _).2
  exact (div_eq_one_iff_eq (T.squareLength_bounds _).1.ne').mp hu

end DiagramData
end Kpz.Yangian
