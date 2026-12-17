import Kpz.ThermalCurrent.VertexRayBridge

/-!
# Reducing the number of zero coordinates

When the difference across the two zero blocks has trivial kernel,
its action embeds the space into the analogous space with two fewer
zeros. The generators supported on the remaining zero coordinates
commute with this difference, since a root has at most two nonzero
coordinates.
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

lemma zeros {t : Fin n} (h : Bridge η r i j)
    (hk : U.rootWeight k = Pi.single i δ - Pi.single j δ) (hd : 0 < δ)
    (ht : (η + U.rootWeight k) t = 0) : η t = 0 ∧ t ≠ i ∧ t ≠ j := by
  have hn := h.lt.ne
  rw [Pi.add_apply,hk,Pi.sub_apply] at ht
  by_cases hi : t = i
  · rw [hi,h.zi,Pi.single_eq_same,Pi.single_eq_of_ne hn] at ht
    linarith
  by_cases hj : t = j
  · rw [hj,h.zj,Pi.single_eq_same,Pi.single_eq_of_ne hn.symm] at ht
    linarith
  exact ⟨by simpa [hi,hj] using ht,hi,hj⟩

lemma decrease (h : Bridge η r i j)
    (hk : U.rootWeight k = Pi.single i δ - Pi.single j δ) (hd : 0 < δ) :
    (univ.filter fun a => (η + U.rootWeight k) a = 0).card <
      (univ.filter fun a => η a = 0).card := by
  apply card_lt_card
  refine ⟨fun t ht => mem_filter.mpr ⟨mem_univ _,(zeros h hk hd (mem_filter.mp ht).2).1⟩,?_⟩
  intro hs
  have hi := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ _,h.zi⟩))).2
  exact (zeros h hk hd hi).2.1 rfl

include D

lemma disjoint (hij : i < j) (hab : a < b)
    (hai : a ≠ i) (haj : a ≠ j) (hbi : b ≠ i) (hbj : b ≠ j)
    (hk : U.rootWeight k = Pi.single i δ - Pi.single j δ)
    (hl : U.rootWeight l = Pi.single a δ - Pi.single b δ) :
    Commute (U.E l) (U.E k) := by
  have hh (p : J) : U.N l k p = 0 := by
    by_contra hn
    have hw := RootBasis.weight_add hn
    rw [hk,hl] at hw
    obtain ⟨s,t,h⟩ := D.roots p
    have hst (u : Fin n) (hu : U.rootWeight p u ≠ 0) : u = s ∨ u = t := by
      by_contra! h'
      rcases h with h|h <;> simp [h,h'.1,h'.2] at hu
    have h₁ := hst i (by simp [hw,hij.ne,hai.symm,hbi.symm,D.pos.ne'])
    have h₂ := hst j (by simp [hw,hij.ne.symm,haj.symm,hbj.symm,D.pos.ne'])
    have h₃ := hst a (by simp [hw,hab.ne,hai,haj,D.pos.ne'])
    omega
  apply sub_eq_zero.mp
  rw [← ad_apply,U.raise]
  simp [hh]

lemma shift (h : Bridge η r i j)
    (hk : U.rootWeight k = Pi.single i δ - Pi.single j δ)
    (hy : FixedColumn U δ r η y) (hne : U.E k * y ≠ 0) :
    FixedColumn U δ r (η + U.rootWeight k) (U.E k * y) := by
  refine ⟨hne,fun a => ?_,?_⟩
  · have he := U.eig a k
    rw [ad_apply,sub_eq_iff_eq_add] at he
    rw [← Matrix.mul_assoc,he,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,hy.eigen,
      Matrix.mul_smul,Pi.add_apply,Complex.ofReal_add,add_smul,add_comm]
    rfl
  intro a b l hab ha hb hs hl
  obtain ⟨ha,h₂,h₃⟩ := zeros h hk D.pos ha
  obtain ⟨hb,h₄,h₅⟩ := zeros h hk D.pos hb
  have he := D.disjoint h.lt hab h₂ h₃ h₄ h₅ hk hl
  rw [← Matrix.mul_assoc,he.eq,Matrix.mul_assoc,hy.killed hab ha hb hs hl,Matrix.mul_zero]

end SymplecticFrame
end Kpz.ThermalCurrent
