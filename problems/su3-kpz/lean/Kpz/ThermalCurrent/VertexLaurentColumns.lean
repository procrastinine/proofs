import Kpz.ThermalCurrent.VertexLaurentSolo
import Kpz.ThermalCurrent.VertexLaurentSlide
import Kpz.ThermalRegister.CutPower

/-!
# All copies of a level in the stack register
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable [NeZero d] {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot (T.rows Q) α)} {i j r : Slot (T.rows Q) α}


namespace Network

variable {W : Network (T.rows Q)}

open Dressing Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport Kpz.Setting

variable {c : Flows} [NeZero m] {η : Bond (d^m)} {R : Gate α (d^m)} {S : Gate β (d^m)}
    {U : Train η R} {U₁ : Train η S}


def columns {C : ℝ} (F : RowFamily V C) (s : ℕ) : ∀ n : ℕ, List (Slot F (Regs (F.Carrier s) n))
  | 0 => []
  | n+1 => (columns F s n).map (Slot.map (siteStar _ _)) ++
    [(bare F s).map (auxStar _ _)]

lemma columns_length {C : ℝ} (F : RowFamily V C) (s n : ℕ) : (columns F s n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((columns F s n).map (Slot.map (siteStar (F.Carrier s) _)) ++
      [(bare F s).map (auxStar _ _)]).length = _
    rw [List.length_append,List.length_map,ih,List.length_singleton]

lemma columns_level {C : ℝ} (F : RowFamily V C) (s n : ℕ) : AtLevel (columns F s n) s := by
  induction n with
  | zero => exact fun i hi => (List.not_mem_nil hi).elim
  | succ n ih =>
    rw [columns]
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hi
      exact ih a ha
    · obtain rfl := List.mem_singleton.mp hi
      rfl

lemma Coherent.stackTrain {F : Gate ((T.rows Q).Carrier s) (d^m)} {U : Train η F}
    (h : W.Coherent [bare (T.rows Q) s] c U) (n : ℕ) :
    W.Coherent (columns (T.rows Q) s n) c (U.stackTrain n) := by
  induction n with
  | zero => exact Coherent.empty W η h.width_le
  | succ n ih =>
    rw [columns,Train.stackTrain]
    exact h.combine ih

lemma product_commute (f : Emb α γ) (g : Emb β γ) (hc : ∀ X Y, Commute (f X) (g Y))
    {Y : Mat γ} (h₀ : ∀ X, Commute (f X) Y) (h₁ : ∀ X, Commute (g X) Y)
    (X : Mat (α × β)) : Commute (productStar f g hc X) Y := by
  rw [productStar_apply,insertPair]
  repeat' refine Commute.sum_left _ _ _ fun _ _ => ?_
  exact ((h₀ _).mul_left (h₁ _)).smul_left _

lemma realize_level (h : Separated A) (ht : AtLevel A s) (hn : A.length = n) :
    ∃ f : Emb (Regs ((T.rows Q).Carrier s) n) α, A = (columns (T.rows Q) s n).map (Slot.map f) ∧
      ∀ Y : Mat α, (∀ i ∈ A, i.Orthogonal Y) → ∀ X, Commute (f X) Y := by
  induction A using List.reverseRecOn generalizing n with
  | nil =>
    obtain rfl := hn.symm
    exact ⟨vacuum α,rfl,fun Y _ X => vacuum_commute X Y⟩
  | append_singleton A i ih =>
    rw [List.length_append,List.length_singleton] at hn
    subst n
    have ht' := ht i (by simp)
    rcases i with ⟨l,a⟩
    change l = s at ht'
    subst l
    let j : Slot (T.rows Q) α := ⟨s,a⟩
    obtain ⟨ha,_,hi⟩ := List.pairwise_append.mp h
    obtain ⟨f,hf,he⟩ := ih ha (fun i hi => ht i (List.mem_append_left _ hi)) rfl
    have hc : ∀ X Y, Commute (a X) (f Y) := fun X Y =>
      (he _ (fun k hk Z => hi k hk j (by simp [j]) Z X) Y).symm
    let g := productStar a f hc
    refine ⟨g,?_,?_⟩
    · change A ++ [j] =
        ((columns (T.rows Q) s A.length).map (Slot.map (siteStar ((T.rows Q).Carrier s) _)) ++
          [(bare (T.rows Q) s).map (auxStar _ _)]).map (Slot.map g)
      rw [List.map_append,List.map_map]
      have hs : g.comp (siteStar _ _) = f := StarAlgHom.ext (productStar_site a f hc)
      have hA : Slot.map (T:=T.rows Q) g ∘ Slot.map (siteStar _ _) = Slot.map f := by
        funext i
        rw [Function.comp_apply,Slot.map_map,hs]
      rw [hA,←hf,List.map_singleton,Slot.join_aux]
      rfl
    intro Y hy X
    have h₀ := he Y (fun i hi => hy i (List.mem_append_left _ hi))
    have h₁ := hy j (by simp [j])
    change Mat ((T.rows Q).Carrier s × Regs ((T.rows Q).Carrier s) A.length) at X
    change Commute (productStar a f hc X) Y
    exact product_commute a f hc h₁ h₀ X

end Network
end Laurent
end Kpz.ThermalCurrent
