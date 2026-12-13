module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Joining differentiable pieces

A state can store several coordinates together with their derivatives.
At a common endpoint, equality of the states is enough to join each
derivative on the two closed intervals.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology

namespace Kpz.Profile.Painleve

variable {E : Type*} {a b c : ℝ} {f g : ℝ → E} {F G : E → ℝ}

def splice (b : ℝ) (f g : ℝ → E) (s : ℝ) : E :=
  if s ≤ b then f s else g s

lemma splice_left {s : ℝ} (h : s ≤ b) : splice b f g s = f s :=
  ite_eq_left h

lemma splice_right (he : f b = g b) {s : ℝ} (h : b ≤ s) : splice b f g s = g s := by
  rcases h.eq_or_lt with rfl|ht
  · rw [splice_left le_rfl, he]
  exact ite_eq_right (not_le.mpr ht)

def DerivOn (a b : ℝ) (f : ℝ → E) (F G : E → ℝ) : Prop :=
  ∀ x ∈ Icc a b, HasDerivWithinAt (fun s => F (f s)) (G (f x)) (Icc a b) x

lemma DerivOn.splice (hf : DerivOn a b f F G) (hg : DerivOn b c g F G)
    (hab : a ≤ b) (hbc : b ≤ c) (he : f b = g b) :
    DerivOn a c (splice b f g) F G := by
  intro s hs
  rcases lt_trichotomy s b with h|h|h
  · rw [splice_left h.le]
    refine ((hf s ⟨hs.1,h.le⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
      (congrArg F (splice_left h.le))
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with x hx hx'
      exact ⟨hx.1,le_of_lt hx'⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with x hx
    exact congrArg F (splice_left (le_of_lt hx))
  · subst s
    rw [splice_left le_rfl,← Icc_union_Icc_eq_Icc hab hbc]
    apply HasDerivWithinAt.union
    · exact (hf b ⟨hab,le_rfl⟩).congr (fun _ hx => congrArg F (splice_left hx.2))
        (congrArg F (splice_left le_rfl))
    rw [he]
    exact (hg b ⟨le_rfl,hbc⟩).congr (fun _ hx => congrArg F (splice_right he hx.1))
      (congrArg F (splice_right he le_rfl))
  rw [splice_right he h.le]
  refine ((hg s ⟨h.le,hs.2⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
    (congrArg F (splice_right he h.le))
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with x hx hx'
    exact ⟨le_of_lt hx',hx.2⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)] with x hx
  exact congrArg F (splice_right he (le_of_lt hx))

end Kpz.Profile.Painleve
