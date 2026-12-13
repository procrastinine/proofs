module

public import Mbl.Heisenberg.Rotation.Attach

/-!
# Successive attachments at one rotation

The immediate child on the right remembers both the length of the run
and its starting term. Thus different powers have disjoint sets of tree
labels. This is what allows a polynomial in commutators to be estimated
by the counting bound for trees without an extra multiplicity.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset
open scoped Classical

variable {b : Grid} {I J L : Span} {d : Data b} {F : Corrections b}
  {W T K Q : ℝ} {ω : Sample} {X Y : Tree b} {S U V : Pool b} {n : ℕ}

lemma Span.Precedes.refl (I : Span) : I.Precedes I := .inr ⟨rfl,.inr ⟨rfl,le_rfl⟩⟩

lemma Span.Precedes.trans (h : I.Precedes J) (h' : J.Precedes L) : I.Precedes L := by
  unfold Precedes at *
  omega

namespace Pool

/-- Inverse terms at a common principal interval. -/
structure Generator (S : Pool b) (I : Span) : Prop where
  valid : ∀ X ∈ S, X.Valid
  inverse : ∀ X ∈ S, X.isInv = true
  principal : ∀ X ∈ S, X.principal = I
  longer : ∀ X ∈ S, I.len < X.span.len
  extent : ∀ X ∈ S, X.span.Within (I.outer b)

/-- Regular terms to which a commutator at I may be applied. -/
structure Inputs (V : Pool b) (I : Span) : Prop where
  valid : ∀ Y ∈ V, Y.Valid
  ordinary : ∀ Y ∈ V, Y.isInv = false
  length : ∀ Y ∈ V, I.len ≤ Y.span.len
  order : ∀ Y ∈ V, Y.step.Precedes I
  prior : ∀ Y ∈ V, Y.step.len < Y.span.len

/-- Before the first attachment at I the leading step differs from I. -/
structure Ready (V : Pool b) (I : Span) : Prop extends Inputs V I where
  fresh : ∀ Y ∈ V, Y.step ≠ I

lemma Ready.mono (hr : V.Ready I) (hu : U ⊆ V) : U.Ready I :=
  ⟨⟨fun Y h => hr.valid Y (hu h),fun Y h => hr.ordinary Y (hu h),
    fun Y h => hr.length Y (hu h),fun Y h => hr.order Y (hu h),fun Y h => hr.prior Y (hu h)⟩,
    fun Y h => hr.fresh Y (hu h)⟩

lemma Ready.pick (hr : V.Ready I) : (V.pick I).Ready I := hr.mono (filter_subset _ _)
lemma Ready.keep (hr : V.Ready I) : (V.keep I).Ready I := hr.mono (filter_subset _ _)

def climb (S U : Pool b) : ℕ → Pool b
  | 0 => U
  | k+1 => attach S (climb S U k)

lemma climb_longer (hg : S.Generator I) (hx : X ∈ climb S U (n+1)) :
    I.len < X.span.len ∧ X.step = I := by
  rw [climb] at hx
  obtain ⟨Y,hy,Z,_,_,o,rfl⟩ := mem_attach.mp hx
  exact ⟨(hg.longer Y hy).trans_le (Y.span.within_join_left Z.span).length,
    hg.principal Y hy⟩

lemma Inputs.climb (hu : U.Inputs I) (hg : S.Generator I) (n : ℕ) :
    (climb S U n).Inputs I := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    refine ⟨?_,?_,fun _ h => (climb_longer hg h).1.le,?_,?_⟩
    · intro X h
      rw [Pool.climb] at h
      obtain ⟨Y,hy,Z,hz,hc,o,rfl⟩ := mem_attach.mp h
      exact .comm (hg.valid Y hy) (ih.valid Z hz) (hg.inverse Y hy) (ih.ordinary Z hz) hc
        (by rw [hg.principal Y hy]; exact ih.length Z hz)
        (by rw [hg.principal Y hy]; exact ih.order Z hz)
    · intro X h
      rw [Pool.climb] at h
      obtain ⟨_,_,_,_,_,_,rfl⟩ := mem_attach.mp h
      rfl
    · intro X h
      rw [(climb_longer hg h).2]
      exact Span.Precedes.refl _
    · intro X h
      rw [(climb_longer hg h).2]
      exact (climb_longer hg h).1

lemma climb_seed (hg : S.Generator I) (hr : U.Ready I) (hx : X ∈ climb S U n) :
    Tree.run I X = n ∧ Tree.seed I X ∈ U := by
  induction n generalizing X with
  | zero =>
    have he := hr.fresh X hx
    exact ⟨Tree.run_eq_zero he,by rw [Tree.seed_eq_self he]; exact hx⟩
  | succ n ih =>
    rw [climb] at hx
    obtain ⟨Y,hy,Z,hz,_,o,rfl⟩ := mem_attach.mp hx
    rw [Tree.run_comm (hg.principal Y hy),Tree.seed_comm (hg.principal Y hy)]
    exact ⟨congrArg Nat.succ (ih hz).1,(ih hz).2⟩

lemma climb_factor (hg : S.Generator I) (hr : U.Ready I)
    {f : Bool} (hf : ∀ X ∈ U, decide (Tree.Target I X) = f) (n : ℕ) :
    ∀ X ∈ S, ∀ Y ∈ climb S U n, X.factor Y = Tree.ratio f n := by
  intro X hx Y hy
  obtain ⟨hn,hs⟩ := climb_seed hg hr hy
  rw [Tree.factor,hg.principal X hx,hn,hf _ hs]

lemma climb_hermitian (hd : Prepared d W T K Q)
    (hg : S.Generator I) (hr : U.Ready I)
    {f : Bool} (hf : ∀ X ∈ U, decide (Tree.Target I X) = f)
    (hs : S.Skew d F ω) (hu : U.Hermitian d F ω) (n : ℕ) :
    (climb S U n).Hermitian d F ω := by
  induction n with
  | zero => exact hu
  | succ n ih =>
    exact attach_hermitian hd hg.valid (hr.toInputs.climb hg n).valid
      (climb_factor hg hr hf n) hs ih

lemma climb_op (hd : Prepared d W T K Q)
    (hg : S.Generator I) (hr : U.Ready I)
    {f : Bool} (hf : ∀ X ∈ U, decide (Tree.Target I X) = f) (n : ℕ) :
    (climb S U n).op d F ω =
      (if n = 0 then 1 else Tree.coeff f n) • iterAd (S.op d F ω) (U.op d F ω) n := by
  induction n with
  | zero => simp [climb,iterAd]
  | succ n ih =>
    rw [climb,attach_op hd hg.valid (hr.toInputs.climb hg n).valid
      (climb_factor hg hr hf n),ih,ite_eq_right (Nat.succ_ne_zero n),Tree.coeff_succ,iterAd]
    rw [bracket,bracket,mul_smul_comm,smul_mul_assoc,← smul_sub,smul_smul]

end Pool

end Mbl.Heisenberg.Rotation
