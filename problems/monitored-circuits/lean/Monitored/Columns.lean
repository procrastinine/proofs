module

public import Monitored.Instructions
public import Mathlib.Tactic.Choose

/-!
# Tracing a wire through a circuit
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

namespace Cylinder

/-- Gates are numbered in reverse chronological order. This distinguishes
repeated gates on the very same pair of qudits. -/
inductive Node where
  | input
  | output
  | gate (k x y : ℕ)
  deriving DecidableEq

def Node.time : Node → ℕ
  | input => 0
  | output => 0
  | gate k _ _ => k+1

abbrev Line := List (Option Node)

/-- A break between consecutive tensors is denoted by `none`. -/
def column (i : ℕ) : Program → Line
  | [] => [some .output]
  | .join x y :: p => if i = x ∨ i = y then
      some (.gate p.length x y) :: column i p else column i p
  | .keep s :: p => if i ∈ s then column i p else none :: column i p

def wire (i : ℕ) (p : Program) : Line := some .input :: column i p

def sat (f : Node → Bool) : Bool → Line → Prop
  | _, [] => True
  | a, some v :: l => f v = a ∧ sat f a l
  | _, none :: l => ∃ b, sat f b l

def cols (n : ℕ) (a : Labels) (p : Program) (f : Node → Bool) :=
  ∀ i < n, sat f (a i) (column i p)

variable {n x y : ℕ} {f : Node → Bool} {p : Program} {a : Labels}

theorem in_column {v : Node} {i : ℕ} (h : some v ∈ column i p) :
    v ≠ .input ∧ v.time ≤ p.length ∧
      ∀ k x y, v = .gate k x y → i = x ∨ i = y := by
  induction p with
  | nil =>
    simp only [column, List.mem_singleton, Option.some.injEq] at h
    simp [h, Node.time]
  | cons w p ih =>
    have htail (hh : some v ∈ column i p) := by
      obtain ⟨ha,hb,hc⟩ := ih hh
      exact And.intro ha (And.intro (hb.trans (Nat.le_succ p.length)) hc)
    cases w with
    | join x y =>
      rw [column] at h
      split at h
      · rcases List.mem_cons.mp h with he | ht
        · cases Option.some.inj he
          simp [Node.time, *]
        · exact htail ht
      · exact htail h
    | keep s =>
      rw [column] at h
      split at h
      · exact htail h
      · exact htail (by simpa using h)

theorem sat_congr {g : Node → Bool} {l : Line} {b : Bool}
    (h : ∀ v, some v ∈ l → f v = g v) : sat f b l ↔ sat g b l := by
  induction l generalizing b with
  | nil => rfl
  | cons u l ih =>
    have ht := fun b => ih (b := b) (fun v hv => h v (List.mem_cons_of_mem _ hv))
    cases u with
    | none => simp only [sat, ht]
    | some v => rw [sat, sat, h v (by simp), ht]

theorem cols_join (hx : x < n) (hy : y < n) :
    cols n a (.join x y :: p) f ↔
      f (.gate p.length x y) = a x ∧ a x = a y ∧ cols n a p f := by
  constructor
  · intro h
    have h₁ := h x hx
    have h₂ := h y hy
    simp only [column, true_or, or_true, ite_true, sat] at h₁ h₂
    refine ⟨h₁.1,h₁.1.symm.trans h₂.1,fun i hi => ?_⟩
    have hu := h i hi
    rw [column] at hu
    split at hu
    · exact hu.2
    · exact hu
  · rintro ⟨hf,he,h⟩ i hi
    rw [column]
    split
    · rename_i hxy
      exact ⟨hf.trans (by rcases hxy with rfl|rfl <;> simp [he]),h i hi⟩
    · exact h i hi

theorem cols_keep {s : Finset ℕ} :
    cols n a (.keep s :: p) f ↔ ∃ b, wireConstraint s a b ∧ cols n b p f := by
  constructor
  · intro h
    have hex (i : ℕ) : ∃ v, (i ∈ s → a i = v) ∧ (i < n → sat f v (column i p)) := by
      by_cases hi : i < n
      · have hh := h i hi
        rw [column] at hh
        split at hh
        · exact ⟨a i,fun _ => rfl,fun _ => hh⟩
        · rename_i hne
          obtain ⟨b,hb⟩ := hh
          exact ⟨b,fun h' => (hne h').elim,fun _ => hb⟩
      · exact ⟨a i,fun _ => rfl,fun h' => (hi h').elim⟩
    choose b h₁ h₂ using hex
    exact ⟨b,h₁,h₂⟩
  · rintro ⟨b,hb,h⟩ i hi
    rw [column]
    split
    · rename_i his
      rw [hb i his]
      exact h i hi
    · exact ⟨b i,h i hi⟩

theorem separates_cols (hp : Valid n p) :
    separates n a p ↔ ∃ g, g .input = false ∧ g .output = true ∧ cols n a p g := by
  induction p generalizing a with
  | nil =>
    constructor
    · intro h
      refine ⟨fun v => decide (v = .output), rfl, rfl, fun i hi => ?_⟩
      exact ⟨(h i hi).symm,trivial⟩
    · rintro ⟨g,_,ho,h⟩ i hi
      have hg := h i hi
      rw [column, sat] at hg
      exact hg.1.symm.trans ho
  | cons w p ih =>
    obtain ⟨hw,ht⟩ := List.forall_mem_cons.mp hp
    cases w with
    | join x y =>
      obtain ⟨hx,hy,_⟩ := hw
      rw [separates, ih ht]
      constructor
      · rintro ⟨he,g,hi,ho,hg⟩
        let v := Node.gate p.length x y
        let G := Function.update g v (a x)
        refine ⟨G,by simp [G,v,hi],by simp [G,v,ho],(cols_join hx hy).mpr
          ⟨by simp [G,v],he,fun i hi => ?_⟩⟩
        refine (sat_congr (f := g) ?_).mp (hg i hi)
        intro z hz
        have hne : z ≠ v := by
          intro he'
          have := (in_column hz).2.1
          rw [he'] at this
          simp [v,Node.time] at this
        exact (Function.update_of_ne hne _ _).symm
      · rintro ⟨g,hi,ho,h⟩
        obtain ⟨_,he,hg⟩ := (cols_join hx hy).mp h
        exact ⟨he,g,hi,ho,hg⟩
    | keep s =>
      simp only [separates, ih ht, cols_keep]
      exact ⟨fun ⟨b,hb,g,hi,ho,hg⟩ => ⟨g,hi,ho,b,hb,hg⟩,
        fun ⟨g,hi,ho,b,hb,hg⟩ => ⟨b,hb,g,hi,ho,hg⟩⟩

end Cylinder

end Monitored.Row
