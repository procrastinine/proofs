import Kpz.ThermalCurrent.VertexRayTerminal

/-!
# Joining the two zero blocks

Choose the last zero in the first block and the first zero in the
second block. A vector killed by their difference is killed by
every difference on zero coordinates. Indeed the bracket along two
successive differences recovers their sum.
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

structure Bridge (η : Fin n → ℝ) (r : ℕ) (i j : Fin n) : Prop where
  left : i.val < r
  right : r ≤ j.val
  zi : η i = 0
  zj : η j = 0
  last : ∀ a : Fin n, a.val < r → η a = 0 → a ≤ i
  first : ∀ b : Fin n, r ≤ b.val → η b = 0 → j ≤ b

lemma Bridge.lt (h : Bridge η r i j) : i < j := h.left.trans_le h.right

lemma bridge (hy : FixedColumn U δ r η y) (ht : ¬ AllZeros U δ η y) :
    ∃ i j, Bridge η r i j := by
  classical
  unfold AllZeros at ht
  push Not at ht
  obtain ⟨a,b,k,hab,ha,hb,hk,hn⟩ := ht
  have hs : ¬sameBlock r a b := fun hs => hn (hy.killed hab ha hb hs hk)
  unfold sameBlock at hs
  let L := univ.filter fun z : Fin n => z.val < r ∧ η z = 0
  let R := univ.filter fun z : Fin n => r ≤ z.val ∧ η z = 0
  have hL : L.Nonempty := ⟨a,mem_filter.mpr ⟨mem_univ _,by omega,ha⟩⟩
  have hR : R.Nonempty := ⟨b,mem_filter.mpr ⟨mem_univ _,by omega,hb⟩⟩
  obtain ⟨i,hi,hi'⟩ := exists_max_image L id hL
  obtain ⟨j,hj,hj'⟩ := exists_min_image R id hR
  obtain ⟨hl,hi⟩ := (mem_filter.mp hi).2
  obtain ⟨hr,hj⟩ := (mem_filter.mp hj).2
  exact ⟨i,j,hl,hr,hi,hj,fun a h h' => hi' _ (mem_filter.mpr ⟨mem_univ _,h,h'⟩),
    fun b h h' => hj' _ (mem_filter.mpr ⟨mem_univ _,h,h'⟩)⟩

include D H

lemma through {c : Fin n} (hab : a < b) (hbc : b < c)
    (hk : U.rootWeight k = Pi.single a δ - Pi.single b δ)
    (hl : U.rootWeight l = Pi.single b δ - Pi.single c δ)
    (hp : U.rootWeight p = Pi.single a δ - Pi.single c δ)
    (he : U.E k*y = 0) (hf : U.E l*y = 0) : U.E p*y = 0 := by
  have : Nonempty J := ⟨k⟩
  have hn : U.values (U.rootWeight k) l < 0 := by
    change U.rootWeight k ⬝ᵥ U.rootWeight l < 0
    rw [hk,hl,sub_dotProduct,single_dotProduct,single_dotProduct,Pi.sub_apply,Pi.sub_apply,
      Pi.single_eq_of_ne hab.ne,Pi.single_eq_of_ne (hab.trans hbc).ne,Pi.single_eq_same,
      Pi.single_eq_of_ne hbc.ne]
    nlinarith [D.norm]
  exact bracket_zero H (RootBasis.add_at H.positive H.distinct (H.faithful k) (H.faithful l)
    hn (by rw [hk,hl,hp]; abel)) he hf

lemma joined (hy : FixedColumn U δ r η y) (h : Bridge η r i j)
    (hk : U.rootWeight k = Pi.single i δ - Pi.single j δ) (he : U.E k*y = 0) :
    AllZeros U δ η y := by
  intro a b p hab ha hb hp
  by_cases hs : sameBlock r a b
  · exact hy.killed hab ha hb hs hp
  unfold sameBlock at hs
  have ha' : a.val < r := by omega
  have hb' : r ≤ b.val := by omega
  have hai := h.last _ ha' ha
  have hjb := h.first _ hb' hb
  have hij := h.lt
  obtain ⟨l,hl⟩ := D.differences a j (hai.trans_lt hij)
  have hz : U.E l*y = 0 := by
    rcases hai.eq_or_lt with rfl|hi
    · rwa [H.distinct (hl.trans hk.symm)]
    obtain ⟨q,hq⟩ := D.differences _ _ hi
    exact D.through H hi hij hq hk hl
      (hy.killed hi ha h.zi (iff_of_true ha' h.left) hq) he
  rcases hjb.eq_or_lt with rfl|hj
  · rwa [H.distinct (hp.trans hl.symm)]
  obtain ⟨q,hq⟩ := D.differences _ _ hj
  exact D.through H (hai.trans_lt hij) hj hl hq hp hz
    (hy.killed hj h.zj hb (iff_of_false (not_lt.mpr h.right) (not_lt.mpr hb')) hq)

end SymplecticFrame
end Kpz.ThermalCurrent
