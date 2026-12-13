import Kpz.Profile.ScatterPermutation

/-!
# Sending one family of lines through another

The rapidities within one family may coincide. An exchange always
uses one line of each family, so it suffices to separate the two
families from each other. The independent product law is preserved
at every intermediate order.
-/

noncomputable section

open Matrix MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular

variable {ι d : Type} [Fintype ι]
  [Fintype d] [DecidableEq d] [Nonempty d]
  {ν : ι → Measure (Plane d)}
  {s : ι → RowLabel} {L R S : List ι}

def Crossing (s : ι → RowLabel) (ν : ι → Measure (Plane d)) (L R : List ι) : Prop :=
  ∃ T : (ι → Plane d) → ι → Plane d, Reorders s L R T ∧ Continuous T ∧
    MeasurePreserving T (Measure.pi ν) (Measure.pi ν)

namespace Crossing

lemma refl (L : List ι) : Crossing s ν L L :=
  ⟨id,Reorders.identity _ _,continuous_id,MeasurePreserving.id _⟩

lemma trans (h : Crossing s ν L R) (g : Crossing s ν R S) : Crossing s ν L S := by
  obtain ⟨T,hT,ht,hm⟩ := h
  obtain ⟨U,hU,hu,hn⟩ := g
  exact ⟨U ∘ T,hU.comp hT,hu.comp ht,hn.comp hm⟩

lemma cons (h : Crossing s ν L R) {i : ι} (hi : i ∉ L) : Crossing s ν (i :: L) (i :: R) := by
  obtain ⟨T,hT,hc,hm⟩ := h
  exact ⟨T,hT.cons i hi,hc,hm⟩

omit [Nonempty d] in
lemma append (h : Crossing s ν L R) (hs : (L ++ S).Nodup) :
    Crossing s ν (L ++ S) (R ++ S) := by
  obtain ⟨T,hT,hc,hm⟩ := h
  refine ⟨T,⟨hT.perm.append_right _,?_,?_⟩,hc,hm⟩
  · exact fun p i hi => hT.fixed p i (fun hl => hi (List.mem_append_left _ hl))
  intro p z
  have hf : ∀ i ∈ S, T p i = p i := fun i hi =>
    hT.fixed p i (fun hl => (List.nodup_append.mp hs).2.2 i hl i hi rfl)
  rw [product_append,product_append,hT.factors,product_congr _ hf]

variable [DecidableEq ι] [∀ i, IsProbabilityMeasure (ν i)]

lemma pair (hν : Invariant ν) {i j : ι} (h : (s i).v ≠ (s j).v) :
    Crossing s ν [i,j] [j,i] := by
  have hs : Separated s [i,j] := by simp [Separated,h]
  exact ⟨step s i j h,Reorders.swap hs h,continuous_step _ _ _ _,step_preserving _ _ _ _ _ hν⟩

lemma slide (hν : Invariant ν) {i : ι} (hn : (i :: R).Nodup)
    (hs : ∀ j ∈ R, (s i).v ≠ (s j).v) : Crossing s ν (i :: R) (R ++ [i]) := by
  induction R with
  | nil => exact refl _
  | cons j R ih =>
    have hp := (pair hν (hs j (by simp))).append (S := R) hn
    have hr := (List.nodup_cons.mp hn).2
    have hnr := (List.nodup_cons.mpr
      ⟨fun hi => (List.nodup_cons.mp hn).1 (List.mem_cons_of_mem _ hi),hr.tail⟩)
    have hh := ih hnr (fun k hk => hs k (List.mem_cons_of_mem _ hk))
    have hj : j ∉ i :: R := by
      simp only [List.mem_cons,not_or]
      exact ⟨fun e => hs j (by simp) (by rw [e]),(List.nodup_cons.mp hr).1⟩
    exact hp.trans (hh.cons hj)

theorem block (hν : Invariant ν) (hn : (L ++ R).Nodup)
    (hs : ∀ i ∈ L, ∀ j ∈ R, (s i).v ≠ (s j).v) :
    Crossing s ν (L ++ R) (R ++ L) := by
  induction L with
  | nil => simpa using (refl (s := s) (ν := ν) R)
  | cons i L ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hn
    have h₁ := (ih ht (fun k hk => hs k (List.mem_cons_of_mem _ hk))).cons hi
    have hn' : ([i] ++ R ++ L).Nodup :=
      (List.Perm.cons i List.perm_append_comm).nodup hn
    have h₂ := slide hν (i := i) (R := R) (List.nodup_append.mp hn').1 (hs i (by simp))
    have h₃ := h₂.append (S := L) hn'
    rw [List.append_assoc] at h₃
    exact h₁.trans h₃

end Crossing

end Kpz.Profile.UniformColour.Certificate.Angular
