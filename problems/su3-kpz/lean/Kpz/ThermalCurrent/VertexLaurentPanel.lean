import Kpz.ThermalCurrent.VertexLaurentSlots

/-!
# Independent registers in a common ambient algebra

A slot specifies a register by its level and a unital representation
of its matrix algebra. An ordered collection of independent slots
therefore realizes the same operations in any larger register.
-/

noncomputable section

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


structure Slot (T : Ladder V h) (A : Type) [Fintype A] [DecidableEq A] where
  level : ℕ
  put : Emb (T.Carrier level) A

variable {T : Ladder V h}

namespace Slot

def map (f : Emb α β) (i : Slot T α) : Slot T β :=
  ⟨i.level, f.comp i.put⟩

def Apart (i j : Slot T α) := ∀ X Y, Commute (i.put X) (j.put Y)

def Orthogonal (i : Slot T α) (X : Mat α) := ∀ Y, Commute (i.put Y) X

lemma Apart.symm {i j : Slot T α} (h : i.Apart j) : j.Apart i := fun x y => (h y x).symm

lemma Apart.map {i j : Slot T α} (h : i.Apart j) (f : Emb α β) :
    (i.map f).Apart (j.map f) := fun x y => (h x y).map f

lemma map_map (f : Emb α β) (g : Emb β γ) (i : Slot T α) :
    (i.map f).map g = i.map (g.comp f) := rfl

lemma join_aux (f : Emb α γ) (g : Emb β γ) (hc : ∀ X Y, Commute (f X) (g Y))
    (i : Slot T α) : (i.map (auxStar α β)).map (productStar f g hc) = i.map f := by
  have he : (productStar f g hc).comp (auxStar α β) = f :=
    StarAlgHom.ext (productStar_aux f g hc)
  rw [map_map,he]

end Slot

def Separated (A : List (Slot T α)) := A.Pairwise Slot.Apart

lemma Separated.map {A : List (Slot T α)} (h : Separated A) (f : Emb α β) :
    Separated (A.map (Slot.map f)) := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ha => ha.map f) h

def slots (T : Ladder V h) : ∀ l : List ℕ, List (Slot T (Carrier T l))
  | [] => []
  | s::l => (slots T l).map (Slot.map (auxStar _ _)) ++ [⟨s,siteStar _ _⟩]

lemma slots_separated (T : Ladder V h) (l : List ℕ) : Separated (slots T l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons s l ih =>
    change Separated ((slots T l).map (Slot.map (auxStar (Carrier T l) (T.Carrier s))) ++
      [⟨s,siteStar _ _⟩])
    refine List.pairwise_append.mpr ⟨ih.map _,List.pairwise_singleton _ _,?_⟩
    intro a ha b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain rfl := List.mem_singleton.mp hb
    exact fun x y => comm_pair _ _

def labels (A : List (Slot T α)) := A.map Slot.level

lemma labels_map (A : List (Slot T α)) (f : Emb α β) :
    labels (A.map (Slot.map f)) = labels A := by rw [labels,List.map_map]; rfl

lemma slots_labels (T : Ladder V h) (l : List ℕ) : labels (slots T l) = l.reverse := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    change labels ((slots T l).map (Slot.map (auxStar (Carrier T l) (T.Carrier s))) ++
      [⟨s,siteStar _ _⟩]) = (s::l).reverse
    change (List.map Slot.level (_ ++ _)) = _
    rw [List.map_append,List.reverse_cons,← ih]
    exact congrArg (· ++ [s]) (labels_map _ _)

def vacuum (α : Type) [Fintype α] [DecidableEq α] : Emb Unit α :=
  { (Matrix.scalarAlgHom α ℂ).comp Matrix.uniqueAlgEquiv.toAlgHom with
    map_star' := by
      intro X
      change Matrix.scalar α (star (X () ())) = (Matrix.scalar α (X () ()))ᴴ
      ext i j
      by_cases hij : i=j <;> simp [Matrix.scalar_apply,hij,eq_comm] }

lemma vacuum_commute (X : Mat Unit) (Y : Mat α) : Commute (vacuum α X) Y := by
  change Commute (Matrix.scalar α (X () ())) Y
  rw [Matrix.scalar_apply,← Matrix.smul_one_eq_diagonal]
  exact (Commute.one_left Y).smul_left _

lemma Separated.realize {A : List (Slot T α)} (ha : Separated A) :
    ∃ (l : List ℕ) (f : Emb (Carrier T l) α),
      A = (slots T l).map (Slot.map f) ∧
      ∀ Y : Mat α, (∀ i ∈ A, i.Orthogonal Y) → ∀ X, Commute (f X) Y := by
  induction A using List.reverseRecOn with
  | nil =>
    refine ⟨[],vacuum α,rfl,fun Y _ X => vacuum_commute X Y⟩
  | append_singleton A i ih =>
    obtain ⟨hA,_,hi⟩ := List.pairwise_append.mp ha
    obtain ⟨l,f,hf,he⟩ := ih hA
    have hc : ∀ X Y, Commute (f X) (i.put Y) :=
      fun X Y => he _ (fun j hj Z => hi j hj i (List.mem_singleton_self _) Z Y) X
    let g := productStar f i.put hc
    refine ⟨i.level::l,g,?_,?_⟩
    · change A ++ [i] = (((slots T l).map (Slot.map (auxStar _ _)) ++
        [⟨i.level,siteStar _ _⟩]) : List (Slot T (Carrier T l × T.Carrier i.level))).map
          (Slot.map g)
      rw [List.map_append,List.map_map,hf]
      congr 1
      · exact List.map_congr_left fun a _ => (Slot.join_aux f i.put hc a).symm
      · have hs : g.comp (siteStar _ _) = i.put := StarAlgHom.ext
          (productStar_site f i.put hc)
        change [i] = [⟨i.level,g.comp (siteStar _ _)⟩]
        rw [hs]
    intro Y hy X
    have h₀ := he Y (fun j hj => hy j (List.mem_append_left _ hj))
    have h₁ := hy i (by simp)
    change Mat (Carrier T l × T.Carrier i.level) at X
    change Commute (productStar f i.put hc X) Y
    rw [productStar_apply,insertPair]
    repeat' refine Commute.sum_left _ _ _ fun _ _ => ?_
    exact ((h₀ _).mul_left (h₁ _)).smul_left _

end Laurent
end Kpz.ThermalCurrent
