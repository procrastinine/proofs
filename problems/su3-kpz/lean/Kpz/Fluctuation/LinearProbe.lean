import Kpz.Fluctuation.StepVariance

/-!
# Linear combinations on different intervals

Changing a base point expresses an interval as a difference of
two prefixes. This allows finitely many linear probes, with arbitrary
overlaps, to be combined on a common window.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.Transport Kpz.Fibre Kpz.Profile.Cut Kpz.ZeroMomentum

variable {q : Mat (Fin d)} {b : ℕ → ℤ} {t : ℝ} {X Y : ℕ → Hs d}

open UniformSpace

open Kpz.ModeExclusion.Quantum

variable {Z : ℕ → Hs d} {F : Window d L}

variable {A B : Operator d}

open MeasureTheory WeakDual
open scoped IsMulCommutative ENNReal CompactlySupported

variable {V : Space d ≃ₗᵢ[ℂ] Space d}

variable {M : ℕ → ℕ} (hb : Located b) (hL : Sized L)

def LinearProbe (v : Space d) : Prop :=
  ∃ (b : ℕ → ℤ) (L : ℕ → ℕ) (hb : Located b) (_ : Sized L)
    (l : List (Pulse d L)), Pulse.sumField hb l = v

lemma linear_probe (hh : qᴴ = q) (ht : trace q = 0) :
    LinearProbe (linearField hb hL ht) := by
  obtain ⟨a,ha⟩ := hL
  let p : Pulse d L := ⟨L,fun _ => le_rfl,a,ha,q,hh,ntr_eq_zero_of_trace _ ht⟩
  refine ⟨b,L,hb,⟨_,ha⟩,[p],?_⟩
  rw [Pulse.sumField_cons,Pulse.sumField_nil,add_zero]
  rfl

lemma linear_probe_zero : LinearProbe (0 : Space d) :=
  ⟨_,_,located_const 0,sized_zero,[],Pulse.sumField_nil _⟩

lemma field_split (q : Mat (Fin d)) {a : ℕ → ℤ} (M : ℕ → ℕ)
    (h : ∀ N, a N + M N = b N) (L : ℕ → ℕ) (N : ℕ) :
    field q a (fun N => M N + L N) N - field q a M N = field q b L N := by
  simp only [field,qL,sum_range_add,← smul_sub,add_sub_cancel_left]
  apply congrArg (fun z : Hs d => (N:ℂ)⁻¹ • z)
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_add,← add_assoc,h]

namespace Pulse

lemma move_prefix {a : ℕ → ℤ} {R : ℕ → ℕ}
    (e : Enlargement b L a R) (ha : Located a) (p : Pulse d L) :
    ∃ l : List (Pulse d R), sumField ha l = linear hb p := by
  obtain ⟨u,hu⟩ := e.bounded
  obtain ⟨v,hv⟩ := e.bounded.add (show Sized p.M from ⟨_,p.scales⟩)
  let endp : Pulse d R := ⟨fun N => e.offset N+p.M N,
    fun N => (Nat.add_le_add_left (p.fits N) _).trans (e.fits N),v,hv,p.q,p.herm,p.centered⟩
  let startp : Pulse d R := ⟨e.offset,
    fun N => (Nat.le_add_right _ _).trans (e.fits N),u,hu,p.q,p.herm,p.centered⟩
  refine ⟨[endp,dilate (-1) startp],?_⟩
  rw [sumField_cons,sumField_cons,sumField_nil,add_zero,linear_dilate,Complex.ofReal_neg,
    Complex.ofReal_one,neg_one_smul,← sub_eq_add_neg]
  have hx := strong_field ha (L:=endp.M) ⟨_,hv⟩ (trace_zero p.centered)
  have hy := strong_field ha e.bounded (trace_zero p.centered)
  refine (hx.vec_sub hy).symm.trans ?_
  apply Strong.vec_congr
  exact field_split p.q e.offset e.aligned p.M

lemma move_list {a : ℕ → ℤ} {R : ℕ → ℕ}
    (e : Enlargement b L a R) (ha : Located a) (l : List (Pulse d L)) :
    ∃ w : List (Pulse d R), sumField ha w = sumField hb l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons p l ih =>
    obtain ⟨q,hq⟩ := move_prefix hb e ha p
    obtain ⟨m,hm⟩ := ih
    exact ⟨q++m,by rw [sumField_append,hq,hm,sumField_cons]⟩

end Pulse

namespace LinearProbe

variable {v w : Space d}

lemma real (h : LinearProbe v) : RealVector v := by
  obtain ⟨_,_,hc,hK,l,rfl⟩ := h
  exact Pulse.real_sum hc hK l

lemma smul (h : LinearProbe v) (r : ℝ) : LinearProbe ((r:ℂ) • v) := by
  obtain ⟨b,L,hb,hL,l,rfl⟩ := h
  exact ⟨b,L,hb,hL,_,Pulse.sumField_dilate hb r l⟩

lemma add (h : LinearProbe v) (g : LinearProbe w) : LinearProbe (v+w) := by
  obtain ⟨b,L,hb,hL,l,rfl⟩ := h
  obtain ⟨c,K,hc,hK,m,rfl⟩ := g
  let a := fun N => min (b N) (c N)
  have ha : Located a := hb.minimum hc
  have h₁ (N : ℕ) : a N ≤ b N := min_le_left _ _
  have h₂ (N : ℕ) : a N ≤ c N := min_le_right _ _
  let R := fun N => ((b N-a N).toNat+L N)+((c N-a N).toNat+K N)
  have hR : Sized R := ((ha.offset hb h₁).add hL).add ((ha.offset hc h₂).add hK)
  have e : Enlargement b L a R :=
    ⟨_,fun N => by rw [Int.toNat_of_nonneg (sub_nonneg.mpr (h₁ N)),add_sub_cancel],
      fun _ => Nat.le_add_right _ _,ha.offset hb h₁⟩
  have f : Enlargement c K a R :=
    ⟨_,fun N => by rw [Int.toNat_of_nonneg (sub_nonneg.mpr (h₂ N)),add_sub_cancel],
      fun _ => Nat.le_add_left _ _,ha.offset hc h₂⟩
  obtain ⟨l',he⟩ := Pulse.move_list hb e ha l
  obtain ⟨m',hf⟩ := Pulse.move_list hc f ha m
  exact ⟨a,R,ha,hR,l'++m',by rw [Pulse.sumField_append,he,hf]⟩

lemma sub (h : LinearProbe v) (g : LinearProbe w) : LinearProbe (v-w) := by
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_one_smul,sub_eq_add_neg]
    using h.add (g.smul (-1))

end LinearProbe

end Kpz.Fluctuation
