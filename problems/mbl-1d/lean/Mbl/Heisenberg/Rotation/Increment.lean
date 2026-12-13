module

public import Mbl.Heisenberg.Rotation.Jumps

/-!
# The reciprocal differences

A mixed backward difference can be factored into a left and a right
increment of the gap, each involving only the newly reached diagonal
terms. This identity uses the vanishing of the mixed difference of
the gap itself and involves only three reciprocals at a time.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation.Pool

private lemma edge_identity {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    -(a⁻¹*c⁻¹)*(a-c) = a⁻¹-c⁻¹ := by
  field_simp
  ring

private lemma mixed_identity {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (he : a-b = c-d) :
    a⁻¹*d⁻¹*(b⁻¹+c⁻¹)*(a-b)*(a-c) = a⁻¹-c⁻¹-(b⁻¹-d⁻¹) := by
  field_simp
  rw [show d = c-(a-b) by linarith]
  ring

variable {b : Grid} {I J : Span} {a : Pool b} {d : Data b}
  {W T K Q : ℝ} {X : Tree b} {ω : Sample} {q : ℕ} {A : Family b q}

/-- Coefficient multiplying the principal entry at rectangle J. -/
def increment (a : Pool b) (I J : Span) (X : Tree b) (d : Data b)
    (F : Corrections b) (ω : Sample) (s : Config b.volume) :=
  match Span.mode b I J with
  | .plain => X.mult d F J .plain ω s
  | .edge => X.mult d F J .edge ω s *
    a.jump I J (Span.endpoint b I J) d F ω s (xor s X.shift)
  | .mixed => X.mult d F J .mixed ω s * a.jump I J J.lo d F ω s (xor s X.shift) *
    a.jump I J J.hi d F ω s (xor s X.shift)

theorem increment_eq (hd : Prepared d W T K Q) (ha : a.Auxiliary)
    (hx : Success A d (a.corrections d) K b.full ω)
    (hv : X.Valid) (ht : Tree.Target I X) (hj : J ∈ Span.panels b I) (s : Config b.volume) :
    a.increment I J X d (a.corrections d) ω s =
      Span.diff b I J
        (fun L => (localGap d (a.corrections d) ω I.len s (xor s X.shift) L)⁻¹) := by
  obtain ⟨rfl,hc⟩ := ht
  have hf := ha.local_corrections hd
  let G := localGap d (a.corrections d) ω X.span.len s (xor s X.shift)
  have h₁ : G J ≠ 0 := localGap_nonzero hd hf hx hv.span hv.supported hc hj s
  have hcorn (c : Corner) : G (Span.back b X.span J c) ≠ 0 :=
    localGap_nonzero hd hf hx hv.span hv.supported hc (Span.panel_back hj c) s
  have he (c : Corner) : X.reciprocal d (a.corrections d) J ω s c =
      (G (Span.back b X.span J c))⁻¹ :=
    Tree.reciprocal_eq hd hf hv hj ω s c
  change _ = Span.diff b X.span J (fun L => (G L)⁻¹)
  unfold increment
  split
  next hp =>
    rw [Tree.mult,kernel,he,Span.back_full,Span.diff_plain hp]
  next hp =>
    rw [Tree.mult,kernel,he,he,Span.back_full,Span.diff_edge hp]
    refine Eq.trans ?_ (edge_identity h₁ (hcorn (true,true)))
    congr 1
    rcases Span.edge_sides hp with h | h
    · have hb : Span.back b X.span J (true,true) = J.corner true false := by
        simp [Span.back,Span.trim,h.1,h.2]
      rw [hb,Span.endpoint,ite_eq_left h.1]
      exact (gap_left hd ha hv.supported J ω s).symm
    · have hb : Span.back b X.span J (true,true) = J.corner false true := by
        simp [Span.back,Span.trim,h.1,h.2]
      rw [hb,Span.endpoint,ite_eq_right h.1]
      exact (gap_right hd ha hv.supported J ω s).symm
  next hp =>
    have h := Span.mixed_sides hp
    have hb (c : Corner) : Span.back b X.span J c = J.corner c.1 c.2 := by
      simp [Span.back,Span.trim,h.1,h.2]
    rw [Tree.mult,kernel,he,he,he,he,Span.back_full,Span.diff_mixed hp]
    have hm : G J - G (Span.back b X.span J (true,false)) =
        G (Span.back b X.span J (false,true)) - G (Span.back b X.span J (true,true)) := by
      rw [hb,hb,hb]
      exact gap_mixed hd ha hv.supported (hv.span.active_inside hj) ω s
    refine Eq.trans ?_ (mixed_identity h₁ (hcorn (true,false)) (hcorn (false,true))
      (hcorn (true,true)) hm)
    rw [← gap_left hd ha hv.supported J ω s,← gap_right hd ha hv.supported J ω s,hb,hb,hb]

end Mbl.Heisenberg.Rotation.Pool
