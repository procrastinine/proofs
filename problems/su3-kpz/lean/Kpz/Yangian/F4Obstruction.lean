import Kpz.Yangian.LongSigns
import Kpz.ThermalCurrent.VertexRayF4

/-!
# The third fundamental weight of F₄

The long roots e₁−e₃ and e₂+e₃ add to the highest root e₁+e₂.
Both have pairing one with the third fundamental weight
e₁+(e₁+e₂+e₃+e₄)/2. The sign argument for this splitting
excludes the weight in the original representation.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.ThermalCurrent
namespace Kpz.Yangian.RootBasis.LongSplit

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type} [Fintype I] [Fintype J]
    {R : RootBasis V I J} {ρ ν w : I → ℝ}
    {θ a b j k : J} {v : One d}
    {x : Matrix (Fin d) Unit ℂ}

open Kpz.ThermalCurrent.ShortRoot.F4Table

variable {e : Fin 24 ≃ J} (h : data.Realized R e)
include h

private lemma gram4 (i j : Fin 24) :
    4 * (R.rootWeight (e i) ⬝ᵥ R.rootWeight (e j)) = (gram i j:ℝ) := by
  simpa only [data,Int.cast_ofNat,Nat.cast_ofNat] using h i j

private lemma value (i j : Fin 24) (n : ℤ) (hn : gram i j = n) :
    R.rootWeight (e i) ⬝ᵥ R.rootWeight (e j) = (n:ℝ)/4 := by
  rw [← hn,← gram4 h]
  ring

private lemma grade : R.Grading (e 10) (R.values (R.rootWeight (e 10))) := by
  refine ⟨R.values_add _,?_,?_⟩
  · change R.rootWeight (e 10) ⬝ᵥ R.rootWeight (e 10) = 2
    rw [value h 10 10 8 (by decide)]
    norm_num
  intro i hi
  obtain ⟨i,rfl⟩ := e.surjective i
  change R.rootWeight (e 10) ⬝ᵥ R.rootWeight (e i) = 0 ∨
    R.rootWeight (e 10) ⬝ᵥ R.rootWeight (e i) = 1
  have h' : ∀ i : Fin 24, i = 10 ∨ gram 10 i = 0 ∨ gram 10 i = 4 := by decide
  rcases h' i with h'|h'|h'
  · exact (hi (congrArg e h')).elim
  · left
    rw [value h 10 i 0 h']
    norm_num
  right
  rw [value h 10 i 4 h']
  norm_num

private lemma root_sum :
    R.rootWeight (e 10) = R.rootWeight (e 5) + R.rootWeight (e 13) := by
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  simp only [sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add]
  rw [value h 10 10 8 (by decide),value h 10 5 4 (by decide),value h 10 13 4 (by decide),
    value h 5 10 4 (by decide),value h 5 5 8 (by decide),value h 5 13 (-4) (by decide),
    value h 13 10 4 (by decide),value h 13 5 (-4) (by decide),value h 13 13 8 (by decide)]
  norm_num

private lemma long_pair (fr : RootFrame R ρ) : Pair R (e 10) (e 5) (e 13) := by
  have : Nonempty J := ⟨e 10⟩
  refine ⟨grade h,?_,?_,add_at fr.positive fr.distinct (fr.faithful _) (fr.faithful _)
    ?_ (root_sum h),?_⟩
  · rw [value h 5 5 8 (by decide)]
    norm_num
  · rw [value h 13 13 8 (by decide)]
    norm_num
  · change R.rootWeight (e 5) ⬝ᵥ R.rootWeight (e 13) < 0
    rw [value h 5 13 (-4) (by decide)]
    norm_num
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  have h' : ∀ i : Fin 24, 4 ≤ gram i i := by decide
  have hi : (4:ℝ) ≤ (gram i i:ℝ) := by exact_mod_cast h' i
  linarith [gram4 h i i]

theorem f4_obstruction (fr : RootFrame R ρ)
    (hx : R.HighestColumn (R.rootWeight (e 0) + R.rootWeight (e 23)) x) :
    ¬ R.Commuting := by
  have h₁ : R.values (R.rootWeight (e 0) + R.rootWeight (e 23)) (e 5) = 1 := by
    change (_ + _) ⬝ᵥ R.rootWeight (e 5) = 1
    rw [add_dotProduct,value h 0 5 4 (by decide),value h 23 5 0 (by decide)]
    norm_num
  have h₂ : R.values (R.rootWeight (e 0) + R.rootWeight (e 23)) (e 13) = 1 := by
    change (_ + _) ⬝ᵥ R.rootWeight (e 13) = 1
    rw [add_dotProduct,value h 0 13 0 (by decide),value h 23 13 4 (by decide)]
    norm_num
  exact (long_pair h fr).obstructs fr hx (h₁.trans h₂.symm) (zero_lt_one.trans_eq h₁.symm)

end Kpz.Yangian.RootBasis.LongSplit

