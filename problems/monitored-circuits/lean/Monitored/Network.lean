module

public import Monitored.Flow
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.Choose

/-!
# Tensor contraction and the cut bound

Each internal vertex sees the colours of its incident wires. The
input and output retain all their incident indices. If the colours on
a cut are fixed, one can exchange the input sides of two copies
without changing the product of their amplitudes. This gives a
factorization through the colourings of the cut.
-/

@[expose] public section

noncomputable section

open Finset

namespace Monitored.Wiring

variable {V E D : Type*} (G : Wiring V E)

/-- A direct input-output wire occurs at both terminals. -/
abbrev Port (v : V) := {e : E // G.a e = v ∨ G.b e = v}

abbrev Leg (D : Type*) (v : V) := G.Port v → D

def view (v : V) (s : E → D) : G.Leg D v := fun e => s e.val

abbrev Tensor (D : Type*) := (v : V) → G.Leg D v → ℂ

variable [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]
  [DecidableEq D] [Fintype D]

def weight (T : G.Tensor D) (s : E → D) : ℂ := ∏ v, T v (G.view v s)

/-- A transfer matrix in the computational basis. The terminal factors
can be set to one when all incident wires are external legs. -/
def transfer (T : G.Tensor D) : Matrix (G.Leg D G.output) (G.Leg D G.input) ℂ :=
  Matrix.of fun i j => ∑ s : E → D,
    if G.view G.output s = i ∧ G.view G.input s = j then G.weight T s else 0

abbrev Colours (S : Finset V) (D : Type*) := ↥(G.cut S) → D

def project (S : Finset V) (s : E → D) : G.Colours S D := fun e => s e.val

/-- Exchange the two copies on wires whose first endpoint lies in S. -/
def splice (S : Finset V) (s t : E → D) : E → D :=
  fun e => if G.a e ∈ S then t e else s e

abbrev exchange (S : Finset V) (p : (E → D) × (E → D)) : (E → D) × (E → D) :=
  (G.splice S p.1 p.2, G.splice S p.2 p.1)

omit [DecidableEq E] [Fintype V] [Fintype E] [Fintype D] [DecidableEq D] in
theorem exchange_twice (S : Finset V) :
    Function.Involutive (G.exchange (D := D) S) := by
  rintro ⟨s, t⟩
  ext e <;> by_cases h : G.a e ∈ S <;> simp [splice, h]

omit [DecidableEq E] [Fintype V] [Fintype D] [DecidableEq D] in
theorem splice_project {S : Finset V} {z : G.Colours S D} {s t : E → D}
    (hs : G.project S s = z) (ht : G.project S t = z) :
    G.project S (G.splice S s t) = z := by
  funext e
  change (if G.a e.val ∈ S then t e.val else s e.val) = z e
  split
  · exact congrFun ht e
  · exact congrFun hs e

omit [DecidableEq E] [Fintype V] [Fintype D] [DecidableEq D] in
theorem splice_view {S : Finset V} {s t : E → D}
    (h : G.project S s = G.project S t) (v : V) :
    G.view v (G.splice S s t) = if v ∈ S then G.view v t else G.view v s := by
  funext e
  simp only [view, splice, ite_apply]
  by_cases he : decide (G.a e.val ∈ S) ≠ decide (G.b e.val ∈ S)
  · have he' : s e.val = t e.val := congrFun h ⟨e.val, mem_filter.mpr ⟨mem_univ _, he⟩⟩
    simp [he']
  · have he' : (G.a e.val ∈ S ↔ G.b e.val ∈ S) := by simpa using he
    rcases e.property with ha | hb
    · simp [ha]
    · simp [he', hb]

omit [DecidableEq E] [Fintype D] [DecidableEq D] in
theorem splice_weight (T : G.Tensor D) {S : Finset V} {s t : E → D}
    (h : G.project S s = G.project S t) :
    G.weight T s * G.weight T t =
      G.weight T (G.splice S s t) * G.weight T (G.splice S t s) := by
  unfold weight
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  by_cases hv : v ∈ S <;> simp [G.splice_view h, G.splice_view h.symm, hv, mul_comm]

def slice (T : G.Tensor D) (S : Finset V) (z : G.Colours S D) :
    Matrix (G.Leg D G.output) (G.Leg D G.input) ℂ :=
  Matrix.of fun i j => ∑ s : E → D,
    if G.project S s = z ∧ G.view G.output s = i ∧ G.view G.input s = j
    then G.weight T s else 0

private theorem and_indicator {P Q : Prop} [Decidable P] [Decidable Q] (x y : ℂ) :
    (if P then x else 0) * (if Q then y else 0) = if P ∧ Q then x * y else 0 := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

theorem slice_cross (T : G.Tensor D) {S : Finset V} (hS : G.IsCut S)
    (z : G.Colours S D) (i i' : G.Leg D G.output) (j j' : G.Leg D G.input) :
    G.slice T S z i j * G.slice T S z i' j' =
      G.slice T S z i j' * G.slice T S z i' j := by
  simp only [slice, Matrix.of_apply, sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_bijective _ (G.exchange_twice S).bijective _ _ ?_
  rintro ⟨s, t⟩
  dsimp only [exchange]
  rw [and_indicator, and_indicator]
  by_cases hz : G.project S s = z ∧ G.project S t = z
  · have h := hz.1.trans hz.2.symm
    simp only [hz.1, hz.2, G.splice_project hz.1 hz.2, G.splice_project hz.2 hz.1,
      G.splice_view h, G.splice_view h.symm, ite_eq_left hS.1, ite_eq_right hS.2, G.splice_weight T h]
    simp only [true_and, and_assoc, and_left_comm, and_comm]
  · have hn : ¬(G.project S (G.splice S s t) = z ∧ G.project S (G.splice S t s) = z) := by
      rintro ⟨h, h'⟩
      apply hz
      have h₂ := G.exchange_twice S (s, t)
      exact ⟨(congrArg (fun p => G.project S p.1) h₂).symm.trans (G.splice_project h h'),
        (congrArg (fun p => G.project S p.2) h₂).symm.trans (G.splice_project h' h)⟩
    rw [ite_eq_right (fun h => hz ⟨h.1.1, h.2.1⟩), ite_eq_right (fun h => hn ⟨h.1.1, h.2.1⟩)]

theorem sum_slice (T : G.Tensor D) (S : Finset V)
    (i : G.Leg D G.output) (j : G.Leg D G.input) :
    (∑ z : G.Colours S D, G.slice T S z i j) = G.transfer T i j := by
  simp only [slice, Matrix.of_apply, transfer]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (G.project S s)]
  · simp
  · intro z _ hz
    simp [Ne.symm hz]
  · simp

theorem factor_of_cross {I J : Type*} (M : Matrix I J ℂ)
    (h : ∀ i i' j j', M i j * M i' j' = M i j' * M i' j) :
    ∃ u : I → ℂ, ∃ w : J → ℂ, ∀ i j, M i j = u i * w j := by
  by_cases hm : ∀ i j, M i j = 0
  · exact ⟨0, 0, fun i j => by simp [hm]⟩
  push Not at hm
  obtain ⟨i', j', hp⟩ := hm
  refine ⟨fun i => M i j', fun j => M i' j / M i' j', fun i j => ?_⟩
  rw [← mul_div_assoc, eq_div_iff hp]
  exact h i i' j j'

theorem factor (T : G.Tensor D) {S : Finset V} (hS : G.IsCut S) :
    ∃ A : Matrix (G.Leg D G.output) (G.Colours S D) ℂ,
    ∃ B : Matrix (G.Colours S D) (G.Leg D G.input) ℂ, G.transfer T = A * B := by
  choose u w hw using fun z => factor_of_cross _ (G.slice_cross T hS z)
  refine ⟨Matrix.of fun i z => u z i, Matrix.of w, ?_⟩
  ext i j
  rw [← G.sum_slice T S, Matrix.mul_apply]
  exact sum_congr rfl fun z _ => hw z i j

theorem rank_le (T : G.Tensor D) :
    (G.transfer T).rank ≤ Fintype.card D ^ G.width := by
  obtain ⟨S, hS, hs⟩ := G.exists_optimal_cut
  obtain ⟨A, B, h⟩ := G.factor T hS
  rw [h]
  apply (Matrix.rank_mul_le_left A B).trans
  apply A.rank_le_card_width.trans
  simp [Colours, hs]

end Monitored.Wiring
