import Kpz.Yangian.DiagramRealization
import Kpz.Yangian.DiagramClassical

/-!
# Recover the highest weight from the integer table

A proposed vector of the fundamental representation has to have
simple coroot pairings zero except for one unit entry. This condition
is checked on one row of the table or a sum of rows.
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

variable (B : D.Based e t g s) {E : Fin h ≃ J}

include B

lemma seed_injective (hs : Function.Injective s) : Function.Injective e := by
  intro a b he
  exact hs (B.same_index (B.simple_match a) (by rw [he]; exact B.simple_match b))

variable [DecidableEq K]

lemma label (hf : FullRank R.rootWeight) (hs : Function.Injective s)
    (H : D.HighestWeight (Pi.single (e a₀) 1) v) (z : I → ℝ)
    (hz : ∀ a, 2 * ((t:ℝ) * (z ⬝ᵥ D.node (e a))) =
      if a = a₀ then (g (s a) (s a):ℝ) else 0) : H.ν = z := by
  have he (i : K) : (H.ν-z) ⬝ᵥ D.node i = 0 := by
    obtain ⟨a,rfl⟩ := B.covers i
    rw [sub_dotProduct,dotProduct_comm H.ν,H.simple_eval,sub_eq_zero]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr B.pos.ne' : (t:ℝ) ≠ 0)
    have h := hz a
    by_cases ha : a = a₀
    · subst a
      rw [ite_eq_left rfl,← B.simple] at h
      rw [Pi.single_eq_same,Nat.cast_one,one_mul,sq]
      linarith
    rw [ite_eq_right ha] at h
    rw [Pi.single_eq_of_ne ((B.seed_injective hs).ne ha),Nat.cast_zero,zero_mul,mul_zero]
    linarith
  apply sub_eq_zero.mp
  refine hf _ fun j => ?_
  rw [D.coordinates,dotProduct_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [dotProduct_smul]
  exact smul_eq_zero_of_right _ (he i)

variable (hf : FullRank R.rootWeight) (hs : Function.Injective s)
    (hg : ∀ i j, (t:ℝ) * (R.rootWeight (E i) ⬝ᵥ R.rootWeight (E j)) = g i j)
    (he : ∀ a, E (s a) = D.α (e a))

include hf hs hg he

lemma single (H : D.HighestWeight (Pi.single (e a₀) 1) v)
    (hh : ∀ a, 2 * g i₀ (s a) = if a = a₀ then g (s a) (s a) else 0) :
    H.ν = R.rootWeight (E i₀) := by
  apply B.label hf hs H
  intro a
  rw [node,← he,hg]
  exact_mod_cast hh a

lemma sum_pair (H : D.HighestWeight (Pi.single (e a₀) 1) v)
    (hh : ∀ a, 2 * (g i₀ (s a) + g j₀ (s a)) = if a = a₀ then g (s a) (s a) else 0) :
    H.ν = R.rootWeight (E i₀) + R.rootWeight (E j₀) := by
  apply B.label hf hs H
  intro a
  rw [node,← he,add_dotProduct,mul_add,hg,hg]
  exact_mod_cast hh a

end Based

end Kpz.Yangian.SimpleRoots

