module

public import Quench.Protocol.Static

/-!
# Piecewise controls and positive dilations

A trace experiment reserves index zero for preparation. Subsequent
indices label successive constant intervals. The same interval
description handles zero durations, endpoint conventions and
a common positive dilation of all intervals.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {κ : Type*} {n : ℕ} {c d : ℕ → κ → ℝ} {v : κ → ℝ}
    {p q : Profile κ} {u : Angles n} {a s : ℝ}

def earlier (u : Angles (n+1)) : Angles n := fun j => u j.castSucc

theorem duration_succ (u : Angles (n+1)) :
    ∑ j, u j = (∑ j, earlier u j) + u (Fin.last n) := Fin.sum_univ_castSucc u

def Segments (p : Profile κ) (c : ℕ → κ → ℝ) : {m : ℕ} → Angles m → Prop
  | 0, _ => True
  | m+1, w =>
    Segments p c (earlier w) ∧ 0 ≤ w (Fin.last m) ∧
      ∀ t ∈ Ioo (∑ j, earlier w j) (∑ j, w j), p t = shiftSource (c (m+1)) t

theorem Segments.nonnegative (h : Segments p c u) (j : Fin n) : 0 ≤ u j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    rw [Segments] at h
    cases j using Fin.lastCases with
    | last => exact h.2.1
    | cast j => exact ih h.1 j

theorem Segments.congr (h : Segments p c u) (hp : EqOn p q (Ioo 0 (∑ j, u j)))
    (hc : ∀ j : Fin n, c (j.val+1) = d (j.val+1)) : Segments q d u := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Segments] at h ⊢
    have h₁ : 0 ≤ ∑ j, earlier u j := Finset.sum_nonneg fun j _ => h.1.nonnegative j
    have h₂ : (∑ j, earlier u j) ≤ ∑ j, u j := by
      rw [duration_succ u]
      exact le_add_of_nonneg_right h.2.1
    refine ⟨ih h.1 (hp.mono (Ioo_subset_Ioo_right h₂)) (fun j => hc j.castSucc),h.2.1,?_⟩
    intro t ht
    rw [← hp ⟨h₁.trans_lt ht.1,ht.2⟩,h.2.2 t ht,show c (n+1) = d (n+1) from hc (Fin.last n)]

theorem Segments.dilate (h : Segments p c u) (hs : 0 < s) :
    Segments (Quench.Protocol.dilate p s) c (fun j => s*u j) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [Segments] at h ⊢
    refine ⟨ih h.1,mul_nonneg hs.le h.2.1,?_⟩
    intro t ht
    have h₁ : (∑ j, earlier u j) < t/s := by
      rw [lt_div_iff₀ hs,mul_comm,Finset.mul_sum]
      exact ht.1
    have h₂ : t/s < ∑ j, u j := by
      rw [div_lt_iff₀ hs,mul_comm,Finset.mul_sum]
      exact ht.2
    exact h.2.2 (t/s) ⟨h₁,h₂⟩

def appendTime (u : Angles n) (a : ℝ) : Angles (n+1) := Fin.snoc u a

theorem earlier_appendTime (u : Angles n) (a : ℝ) : earlier (appendTime u a) = u := by
  ext; simp [appendTime,earlier]

theorem duration_appendTime (u : Angles n) (a : ℝ) :
    ∑ j, appendTime u a j = (∑ j, u j) + a := by
  rw [duration_succ,earlier_appendTime]
  simp [appendTime]

theorem Segments.append (h : Segments p c u) (ha : 0 ≤ a)
    (hp : ∀ t ∈ Ioo (∑ j, u j) ((∑ j, u j) + a), p t = shiftSource v t) :
    Segments p (Function.update c (n+1) v) (appendTime u a) := by
  rw [Segments,earlier_appendTime,duration_appendTime,Function.update_self]
  refine ⟨h.congr (fun _ _ => rfl) ?_,by simpa [appendTime] using ha,hp⟩
  intro j
  exact (Function.update_of_ne (by omega : j.val+1 ≠ n+1) v c).symm

theorem I_down (t : ℝ) : I * down t = t := by
  rw [down,← mul_assoc,mul_comm I,mul_assoc,I_mul_I]
  ring

theorem imaginary_duration (u : Angles n) :
    I * (∑ j, imaginary u j) = ((∑ j, u j : ℝ):ℂ) := by
  simp [imaginary,Finset.mul_sum,I_down,ofReal_sum]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype κ] {X : κ → H →ₗ[ℂ] H}

theorem Segments.program (h : Segments p c u) (ρ : Density H) (hX : ∀ i, (X i).IsSymmetric) :
    Program ρ (sourceMap X p) (∑ j, u j) (pulseProduct ρ hX c (imaginary u)) := by
  induction n with
  | zero =>
    simp only [pulseProduct,chronology_empty,Finset.univ_eq_empty,Finset.sum_empty]
    exact Program.start
  | succ n ih =>
    rw [Segments] at h
    have ha : (∑ j, earlier u j) ≤ ∑ j, u j := by
      rw [duration_succ u]; exact le_add_of_nonneg_right h.2.1
    have hp (s) (hs : s ∈ Ioo (∑ j, earlier u j) (∑ j, u j)) :
        sourceMap X p s = -field X (c (n+1)) := by
      unfold sourceMap
      rw [h.2.2 s hs]
      exact sourceMap_shift _ _ _
    have hu := (ih h.1).step ha (field_symmetric hX (c (n+1))) hp
    have ht : (∑ j, u j) - ∑ j, earlier u j = u (Fin.last n) := by
      rw [duration_succ u,add_sub_cancel_left]
    rw [ht] at hu
    rw [pulseProduct,chronology_last,imaginary,I_down]
    exact hu

end Quench.Protocol
end
