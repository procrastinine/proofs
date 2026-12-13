import Gacs.FirstPulse
import Gacs.PowerThreshold

/-!
# Implementing a schedule of weak pulses

The basis labels specify the history of the spins on the backward cone.
For a nonblank label the history has one simultaneous reset to false,
followed by unperturbed evolution. At the start of a stage the reference
gate writes the next configuration and records the previous one. Only a
subsequent rotation in that stage can alter this output. The matrix entries
below check each of the timing and support conditions of `Wiring`.
-/

open Gacs.Toom Gacs.Hybrid.Power

noncomputable section

namespace Gacs.Hybrid

structure PulsePlan extends Pulses where
  H : ℕ
  width : ℕ
  wide : 0 < width
  time : ℕ → ℕ
  body : ℕ → Finset (ℤ × ℤ)
  schedule : ∀ i ∈ G, time i < H ∧ time i * width < i ∧ i < (time i + 1) * width

namespace PulsePlan

variable (q : PulsePlan)

abbrev Label := q.toPulses.Label

def start (t : ℕ) : ℕ := min t q.H * q.width

theorem ordered : Monotone q.start := fun _ _ h =>
  Nat.mul_le_mul_right _ (min_le_min_right _ h)

theorem step {t : ℕ} (h : t < q.H) : q.start t < q.start (t+1) := by
  rw [start, start, min_eq_left h.le, min_eq_left h]
  exact Nat.mul_lt_mul_of_pos_right (by omega) q.wide

theorem stop (t : ℕ) : q.start t ≤ q.H * q.width :=
  Nat.mul_le_mul_right _ (min_le_right _ _)

theorem finish {t : ℕ} (h : q.H ≤ t) : q.start t = q.H * q.width := by
  rw [start, min_eq_right h]

theorem pulse {i : ℕ} (h : i ∈ q.G) :
    q.start (q.time i) < i ∧ i < q.start (q.time i + 1) := by
  obtain ⟨ht,hu,hv⟩ := q.schedule i h
  rw [start, start, min_eq_left ht.le, min_eq_left ht]
  exact ⟨hu,hv⟩

theorem unique {i t : ℕ} (h : i ∈ q.G) (h₁ : q.start t ≤ i) (h₂ : i < q.start (t+1)) :
    q.time i = t := by
  have hp := q.pulse h
  rcases lt_trichotomy (q.time i) t with he|he|he
  · exact ((hp.2.trans_le (q.ordered he)).not_ge h₁).elim
  · exact he
  · exact ((h₂.trans_le (q.ordered he)).not_ge hp.1.le).elim

theorem no_pulse (t : ℕ) : q.start t ∉ q.G := by
  intro h
  have hp := q.pulse h
  by_cases he : t ≤ q.time (q.start t)
  · exact hp.1.not_ge (q.ordered he)
  · exact hp.2.not_ge (q.ordered (by omega))

def footprint (i : ℕ) : Finset (ℤ × ℤ) :=
  if i ∈ q.G then q.body i else
    let S := (Finset.range (q.H+1)).image fun i : ℕ => (i:ℤ)
    S ×ˢ S

def active (t : ℕ) (x : ℤ × ℤ) : Prop :=
  t < q.H ∧ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + t ≤ q.H ∧ x.2 + t ≤ q.H

theorem in_box {t : ℕ} {x : ℤ × ℤ} (h : q.active t x) (u : ℕ) :
    x ∈ q.footprint (q.start u) := by
  unfold active at h
  simp only [footprint, ite_eq_right (q.no_pulse u), Finset.mem_product, Finset.mem_image,
    Finset.mem_range]
  exact ⟨⟨x.1.toNat,by omega,by omega⟩,⟨x.2.toNat,by omega,by omega⟩⟩

def faults : q.Label → Set Pt
  | none => ∅
  | some j => {u | u.1 = q.time j.val ∧ u.2 ∈ q.body j.val}

def spin (t : ℕ) (x : ℤ × ℤ) (a : q.Label) : Bool := lowHistory necStep (q.faults a) t x

theorem early (j : ↥q.G) (t : ℕ) (h : t ≤ q.time j.val) :
    ∀ x, q.spin t x (some j) = q.spin t x none := by
  induction t with
  | zero => exact fun _ => rfl
  | succ t ih =>
    have he : lowHistory necStep (q.faults (some j)) t = lowHistory necStep (q.faults none) t :=
      funext (ih (by omega))
    intro x
    unfold spin
    rw [lowHistory_succ_of_not_mem (by simp [faults, show t ≠ q.time j.val by omega]),
      lowHistory_succ_of_not_mem (by simp [faults]), he]

def wiring : Wiring (ℤ × ℤ) Bool q.Label (fun _ => necStep) where
  n := q.H * q.width
  start := q.start
  first := by simp [start]
  ordered := q.ordered
  stop := q.stop
  active := q.active
  inputs _ x := {x, (x.1,x.2+1), (x.1+1,x.2)}
  center := by simp
  closed := by
    intro t x ha y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> simp only [active] at * <;> omega
  depends := by
    intro t x a b h
    unfold necStep
    rw [h x (by simp), h (x.1,x.2+1) (by simp), h (x.1+1,x.2) (by simp)]
  touch i x := x ∈ q.footprint i
  write t _ := q.start t
  writer := fun _ _ h => ⟨le_rfl, q.step h.1⟩
  writesHere := fun _ _ h => q.in_box h _
  sample t _ := q.start (t+1)
  capture := by
    intro t x _
    refine ⟨le_rfl,?_⟩
    by_cases h : t+1 < q.H
    · exact Or.inl (q.step h)
    · exact Or.inr ⟨q.finish (by omega),q.finish (by omega)⟩
  readsHere := fun _ _ h _ => q.in_box h _
  live := q.spin
  record t := q.spin (t+1)
  final := fun _ _ _ _ => rfl

theorem inputs : NECInputs q.wiring := fun _ _ => rfl

theorem diagonal {i : ℕ} {a : q.Label} {ideal : Prop}
    (h : ∀ j, a = some j → j.val < i) : q.wiring.Legal i a a ideal := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, ?_, fun _ _ _ _ _ => rfl,
    fun _ _ _ _ => rfl⟩
  intro t x _ hi _
  change i = q.start t at hi
  change lowHistory necStep (q.faults a) (t+1) x = necStep (lowHistory necStep (q.faults a) t) x
  apply lowHistory_succ_of_not_mem
  cases a with
  | none => simp [faults]
  | some j =>
    rintro ⟨ht,_⟩
    change t = q.time j.val at ht
    exact (h j rfl).not_ge (hi.trans (congrArg q.start ht) ▸ (q.pulse j.property).1.le)

theorem rotation (j : ↥q.G) : q.wiring.Legal j.val none (some j) False := by
  constructor
  · intro t x ht _
    exact q.early j t (q.unique j.property ht.1 ht.2).symm.le x
  · intro t x _ ht _ hx
    have he := q.unique j.property ht.1 ht.2
    have hn : x ∉ q.body j.val := by
      have hh : x ∉ q.footprint j.val := hx.resolve_left id
      simpa [footprint, j.property] using hh
    have hv : lowHistory necStep (q.faults (some j)) t = lowHistory necStep (q.faults none) t :=
      funext (q.early j t he.symm.le)
    change q.spin (t+1) x (some j) = q.spin (t+1) x none
    unfold spin
    rw [lowHistory_succ_of_not_mem (by simp [faults, hn]),
      lowHistory_succ_of_not_mem (by simp [faults]), hv]
  · exact fun _ _ _ _ h => h.elim
  · exact fun _ _ _ _ h => h.elim
  · intro t x _ ht
    change q.start (t+1) < j.val at ht
    apply q.early
    by_contra! hn
    exact (ht.trans (q.pulse j.property).2).not_ge (q.ordered (by omega))


def experiment : Experiment q.wiring (fun _ => true) where
  c := q.toPulses.circuit
  v := q.toPulses.input
  initial := q.toPulses.initial
  normalized := q.toPulses.normalized _
  starts := fun _ _ _ _ _ _ => rfl
  support := by
    intro i _ a b h
    rcases q.toPulses.transition i (q.toPulses.cosine i) (q.sine i) a b h with
      ⟨rfl,hh⟩ | ⟨rfl,j,rfl,rfl,_⟩
    · exact q.diagonal hh
    · exact q.rotation j
  reference := by
    intro i _ a b h
    rcases q.toPulses.transition i 1 0 a b h with ⟨rfl,hh⟩ | ⟨_,_,_,_,hn⟩
    · exact q.diagonal hh
    · exact (hn rfl).elim

def meet (t : ℕ) (x : ℤ × ℤ) (k : ℕ) : Finset ℕ :=
  q.G.filter fun i => q.time i = t ∧ x ∈ q.body i ∧ k ≤ (q.body i).card

theorem tail {p ρ : ℝ} (h : ∀ t x k, 1 ≤ k →
    (∑ i ∈ q.meet t x k, 2 * q.sine i) ≤ ρ/(k:ℝ)^p) : SiteTail q.experiment p ρ := by
  classical
  refine ⟨q.footprint, fun _ _ h => h, ?_⟩
  intro t x k hk
  let S := (q.wiring.atSite t x).filter fun i => k ≤ (q.footprint i).card
  change (∑ i ∈ S, 2 * q.sine i) ≤ _
  have he : S ∩ q.G ⊆ q.meet t x k := by
    intro i hi
    obtain ⟨hs,hg⟩ := Finset.mem_inter.mp hi
    obtain ⟨ha,hk'⟩ := Finset.mem_filter.mp hs
    obtain ⟨_,ht,hx⟩ := Finset.mem_filter.mp ha
    change x ∈ q.footprint i at hx
    rw [footprint, ite_eq_left hg] at hx hk'
    exact Finset.mem_filter.mpr ⟨hg,q.unique hg ht.1 ht.2,hx,hk'⟩
  have hh : (∑ i ∈ S ∩ q.G, 2 * q.sine i) = ∑ i ∈ S, 2 * q.sine i := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi hn
    rw [q.idle i (fun hg => hn (Finset.mem_inter.mpr ⟨hi,hg⟩)), mul_zero]
  rw [← hh]
  exact (Finset.sum_le_sum_of_subset_of_nonneg he
    (fun i _ _ => mul_nonneg (by norm_num) (q.pos i))).trans (h t x k hk)

theorem failure {t : ℕ} {x : ℤ × ℤ}
    (h : ∀ j : ↥q.G, q.spin (t+1) x (some j) = false) :
    1 - Real.exp (-(∑ i ∈ q.G, q.sine i ^ 2)) ≤
      ‖select {a | q.wiring.record t x a = false} q.experiment.output‖ ^ 2 := by
  apply q.toPulses.failure q.wiring.n _ _ h
  exact fun i hi => Finset.mem_range.mpr ((q.pulse hi).2.trans_le (q.stop _))

end PulsePlan
end Gacs.Hybrid
