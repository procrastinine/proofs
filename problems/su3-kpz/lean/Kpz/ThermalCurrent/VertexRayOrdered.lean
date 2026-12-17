import Kpz.ThermalCurrent.VertexRayCoordinatesC
import Kpz.ThermalCurrent.VertexRayOverlap

/-!
# Comparing ordered ternary weights

If two weakly decreasing ternary sequences have the same sum, then
the sums of two corresponding entries cannot be strictly opposite
in sign. Indeed, strict opposition would force one sequence to
dominate the other everywhere.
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

private lemma positive_pair {i j : Fin n} (hd : 0 < δ) (h : i ≤ j)
    (ha : Antitone η) (ht : ∀ k, η k = -δ ∨ η k = 0 ∨ η k = δ)
    (hs : 0 < η i + η j) : η i = δ ∧ 0 ≤ η j := by
  have h₀ := ha h
  have h₁ : η i = δ := by rcases ht i with e|e|e <;> linarith
  exact ⟨h₁,by rcases ht j with e|e|e <;> linarith⟩

private lemma separated {i j : Fin n} (hd : 0 < δ) (h : i ≤ j)
    (ha : Antitone η) (hb : Antitone ξ)
    (ht : ∀ k, η k = -δ ∨ η k = 0 ∨ η k = δ)
    (ht' : ∀ k, ξ k = -δ ∨ ξ k = 0 ∨ ξ k = δ)
    (hs : 0 < η i + η j) (hs' : ξ i + ξ j < 0) :
    (fun _ => δ) ⬝ᵥ ξ < (fun _ => δ) ⬝ᵥ η := by
  obtain ⟨hp,h₀⟩ := positive_pair hd h ha ht hs
  have hq : ξ j = -δ := by rcases ht' j with e|e|e <;> linarith [hb h]
  have h₁ : ξ i ≤ 0 := by rcases ht' i with e|e|e <;> linarith
  refine sum_lt_sum (fun k _ => mul_le_mul_of_nonneg_left ?_ hd.le)
    ⟨i,mem_univ _,mul_lt_mul_of_pos_left (by linarith : ξ i < η i) hd⟩
  rcases le_total k i with hk|hk
  · rcases ht' k with e|e|e <;> linarith [ha hk]
  rcases le_total j k with hl|hl
  · rcases ht k with e|e|e <;> linarith [hb hl]
  exact (hb hk).trans (h₁.trans (h₀.trans (ha hl)))

lemma signs (hd : 0 < δ) (ha : Antitone η) (hb : Antitone ξ)
    (ht : ∀ k, η k = -δ ∨ η k = 0 ∨ η k = δ)
    (ht' : ∀ k, ξ k = -δ ∨ ξ k = 0 ∨ ξ k = δ)
    (he : (fun _ => δ) ⬝ᵥ η = (fun _ => δ) ⬝ᵥ ξ) (i j : Fin n) :
    (0 ≤ η i + η j ∧ 0 ≤ ξ i + ξ j) ∨ (η i + η j ≤ 0 ∧ ξ i + ξ j ≤ 0) := by
  wlog hij : i ≤ j generalizing i j
  · simpa only [add_comm (η j) (η i),add_comm (ξ j) (ξ i)] using
      this j i (le_of_not_ge hij)
  by_cases h₀ : 0 ≤ η i + η j ∧ 0 ≤ ξ i + ξ j
  · exact Or.inl h₀
  refine Or.inr ⟨?_,?_⟩
  · by_contra! hp
    have hn := lt_of_not_ge fun h => h₀ ⟨hp.le,h⟩
    exact (separated hd hij ha hb ht ht' hp hn).ne he.symm
  by_contra! hp
  have hn := lt_of_not_ge fun h => h₀ ⟨h,hp.le⟩
  exact (separated hd hij hb ha ht' ht hp hn).ne he

lemma antitone [NeZero n] (D : SymplecticFrame U δ) (H : RootFrame U ρ)
    (hx : SiteRay.LeviMatrix U (fun _ => δ) η X) : Antitone η := by
  have : Nonempty J := ⟨D.normal.choose⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl|hl
  · exact le_rfl
  obtain ⟨k,hk⟩ := D.differences _ _ hl
  have he : U.values (fun _ => δ) k = 0 := (show (fun _ => δ) ⬝ᵥ U.rootWeight k = 0 by
    rw [hk,grade_minus])
  have hh := (StringWeight.dominant H hx.weight hx.ne (hx.killed k he)).1
  rw [hk,sub_dotProduct,single_dotProduct,single_dotProduct,← mul_sub,
    mul_nonneg_iff_of_pos_left D.pos,sub_nonneg] at hh
  exact hh

end SymplecticFrame
end Kpz.ThermalCurrent
