import Kpz.Yangian.DiagramTable

/-!
# Reconstructing the root enumeration

Generation realizes each row on a positive root. For the converse
use descent at an arbitrary simple root with positive pairing. The
second table check then puts the original root on the list as well.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Kronecker ComplexConjugate

namespace Kpz.Yangian.SimpleRoots

variable {N d r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Kpz.ThermalCurrent

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : RootBasis V I J} {D : SimpleRoots R K} {ρ ν : I → ℝ}
    {v : One d} {x : Matrix (Fin d) Unit ℂ}
    {f : K → ℕ} {a b c γ : J} {i j : K}

variable {p q k l : K} {u w : I → ℝ}

open Kpz.ThermalRegister.Casimir

variable {h l t : ℕ} {g : Fin h → Fin h → ℤ} {s : Fin l → Fin h}
    {e : Fin l → K} {i₀ j₀ : Fin h} {a₀ : Fin l}

namespace Based

variable (B : D.Based e t g s)
include B

lemma realize (fr : RootFrame R ρ) (i : Fin h) :
    ∃ b, Row D e t g s i (R.rootWeight b) := by
  obtain ⟨u,hu⟩ := B.table.generates
  induction i using WellFounded.induction (measure u).wf with
  | h i ih =>
    rcases hu i with ⟨a,rfl⟩ | ⟨j,a,n,hl,hn,hr⟩
    · exact ⟨D.α (e a),B.simple_row _⟩
    obtain ⟨b,hb⟩ := ih j hl
    have hm := B.row_match hb
    have hne : b ≠ D.α (e a) := by
      intro h
      subst b
      exact hn (B.same_index hm (B.simple_match a))
    obtain ⟨k,hk,hw⟩ := reflect_root fr (D.α (e a)) b
    obtain ⟨c,hc⟩ := D.reflect_other fr hne hw
    have he := B.shift hm hr hk
    rw [he] at hc
    exact ⟨c,hc.symm ▸ B.reflected_row hb hr⟩

lemma enumerate (fr : RootFrame R ρ) (a : J) :
    ∃ i, Match D e t g s i (R.rootWeight a) := by
  by_cases h : ∃ j, a = D.α j
  · obtain ⟨j,rfl⟩ := h
    obtain ⟨k,rfl⟩ := B.covers j
    exact ⟨s k,B.simple_match k⟩
  obtain ⟨j,n,b,hp,hl,hn,hb⟩ := D.descend fr a (not_exists.mp h)
  obtain ⟨i,hi⟩ := enumerate fr b
  obtain ⟨k,rfl⟩ := B.covers j
  change 2 * (D.node (e k) ⬝ᵥ R.rootWeight a) = (n:ℝ) * D.sq (e k) at hn
  change R.rootWeight b = R.rootWeight a - (n:ℝ) • D.node (e k) at hb
  have he : 2 * (D.node (e k) ⬝ᵥ R.rootWeight b) = -(n:ℝ) * D.sq (e k) := by
    rw [hb,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    unfold sq at *
    linarith
  have hne : i ≠ s k := by
    rintro rfl
    have hh : (t:ℝ) * (R.rootWeight b ⬝ᵥ D.node (e k)) = (t:ℝ) * D.sq (e k) :=
      (hi k).trans (B.simple k k).symm
    rw [dotProduct_comm] at hh
    have hh' := mul_left_cancel₀ (Nat.cast_ne_zero.mpr B.pos.ne') hh
    rw [hh'] at he
    have h₁ : 0 < (n:ℝ) := by exact_mod_cast hp
    nlinarith [D.sq_pos (e k)]
  obtain ⟨j,l,hr⟩ := B.table.closed i k hne
  have h' := B.reflected_match hi hr
  rw [← B.shift hi hr he,hb,neg_smul,sub_neg_eq_add,sub_add_cancel] at h'
  exact ⟨j,h'⟩
termination_by D.height a

theorem equivalence (fr : RootFrame R ρ) (hf : FullRank R.rootWeight) :
    ∃ E : Fin h ≃ J, (∀ i j, (t:ℝ) * (R.rootWeight (E i) ⬝ᵥ R.rootWeight (E j)) = g i j) ∧
      ∀ a, E (s a) = D.α (e a) := by
  choose f hrow using B.realize fr
  have hm (i) := B.row_match (hrow i)
  have hinj : Function.Injective f := by
    intro i j hij
    exact B.same_index (hm i) (by rw [hij]; exact hm j)
  have hsurj : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := B.enumerate fr j
    exact ⟨i,D.distinct (B.same_vector hf (hm i) hi)⟩
  exact ⟨Equiv.ofBijective f ⟨hinj,hsurj⟩,fun i j => hrow i _ _ (hm j),
    fun a => D.distinct (B.same_vector hf (hm _) (B.simple_match a))⟩

end Based

end Kpz.Yangian.SimpleRoots

