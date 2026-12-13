module

public import Quench.FK.Marginal

/-!
# Local events involving edges and connectivity

A list of tests may include individual edge states and connectivity
of marked pairs. The response of any bounded function of these bits
is controlled by the response of the number of true tests.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK.Model

variable {V E I : Type*} [DecidableEq E] (P : Model V E) {A T : Finset E}
  {r s : Setoid V} {x : V}

abbrev Test (V E : Type*) := E ⊕ (V × V)

def outcome (r : Setoid V) (τ : Test V E) (ω : Finset E) :=
  Sum.elim (fun e => occupied e ω) (fun a => P.connect r a ω) τ

def endpoint (τ : Test V E) := Sum.elim P.ends id τ

def active (A : Finset E) (τ : Test V E) := Sum.elim (· ∈ A) (fun _ => True) τ

theorem outcome_bit (r : Setoid V) (τ : Test V E) (ω : Finset E) :
    P.outcome r τ ω = 0 ∨ P.outcome r τ ω = 1 := by
  rcases τ with e|a <;> simp only [outcome,Sum.elim_inl,Sum.elim_inr,occupied,connect,linked] <;>
    split <;> simp

theorem outcome_mono (hr : r ≤ s) (τ : Test V E) {ω ξ : Finset E} (h : ω ⊆ ξ) :
    P.outcome r τ ω ≤ P.outcome s τ ξ := by
  rcases τ with e|a
  · exact occupied_mono e h
  exact (P.connect_order hr a ω).trans (P.connect_mono s a h)

theorem outcome_cut {B : Finset E} (hd : Disjoint A B) {τ : Test V E} (ha : active A τ)
    (s : Setoid V) (ω ξ : Finset E) :
    P.outcome s τ (ω ∪ ξ ∩ B) = P.outcome (P.record s B ξ) τ ω := by
  rcases τ with e|a
  · have he : e ∉ B := disjoint_left.mp hd (show e ∈ A from ha)
    simp [outcome,occupied,he]
  simp only [outcome,Sum.elim_inr,connect,record,links_union,← sup_assoc,sup_right_comm]

variable (Q : I → Test V E) (F : (I → ℝ) → ℝ)

def inspect (r : Setoid V) (A : Finset E) :=
  P.mean r A (fun ω => F (fun i => P.outcome r (Q i) ω))

variable [Fintype I]

def tally (r : Setoid V) (ω : Finset E) := ∑ i, P.outcome r (Q i) ω

theorem tally_gain (hF : ∀ z, F z ∈ Set.Icc (0:ℝ) 1) (hr : r ≤ s) (ω ξ : Finset E)
    (h : ω ⊆ ξ) :
    |F (fun i => P.outcome s (Q i) ξ) - F (fun i => P.outcome r (Q i) ω)| ≤
      P.tally Q s ξ - P.tally Q r ω := by
  let a (i : I) := P.outcome r (Q i) ω
  let b (i : I) := P.outcome s (Q i) ξ
  change |F b-F a| ≤ (∑ i, b i) - ∑ i, a i
  rw [← sum_sub_distrib]
  have h₀ (i : I) : a i ≤ b i := P.outcome_mono hr (Q i) h
  by_cases he : a = b
  · simp [he]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  have he' : b i-a i = 1 := by
    have h₁ : a i=0 ∨ a i=1 := P.outcome_bit _ _ _
    have h₂ : b i=0 ∨ b i=1 := P.outcome_bit _ _ _
    rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> linarith [lt_of_le_of_ne (h₀ i) hi]
  refine le_trans ?_ (single_le_sum (s:=univ) (f:=fun i => b i-a i)
    (fun i _ => sub_nonneg.mpr (h₀ i)) (mem_univ i))
  rw [he',abs_le]
  constructor <;> linarith [(hF a).1,(hF a).2,(hF b).1,(hF b).2]

variable [Finite V]

theorem inspect_diff (hF : ∀ z, F z ∈ Set.Icc (0:ℝ) 1) (hr : r ≤ s) (A : Finset E) :
    |P.inspect Q F s A - P.inspect Q F r A| ≤
      ∑ i, (P.mean s A (P.outcome s (Q i)) - P.mean r A (P.outcome r (Q i))) := by
  let g (s : Setoid V) (ω : Finset E) := F (fun i => P.outcome s (Q i) ω)
  have h₁ : P.mean r A (fun ω => P.tally Q r ω + g r ω) ≤
      P.mean s A (fun ω => P.tally Q s ω + g s ω) := by
    refine P.same.comparison A hr fun ω ξ h => ?_
    have h' := (abs_le.mp (P.tally_gain Q F hF hr ω ξ h)).1
    unfold g
    linarith
  have h₂ : P.mean r A (fun ω => P.tally Q r ω - g r ω) ≤
      P.mean s A (fun ω => P.tally Q s ω - g s ω) := by
    refine P.same.comparison A hr fun ω ξ h => ?_
    have h' := (abs_le.mp (P.tally_gain Q F hF hr ω ξ h)).2
    unfold g
    linarith
  simp only [mean_add,mean_sub,tally,mean_sum] at h₁ h₂
  change |P.mean s A (g s) - P.mean r A (g r)| ≤ _
  rw [sum_sub_distrib,abs_le]
  constructor <;> linarith

end Quench.FK.Model
