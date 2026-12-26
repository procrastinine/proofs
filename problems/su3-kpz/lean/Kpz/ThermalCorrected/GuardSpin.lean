import Kpz.ThermalCorrected.ClusterSegment
import Kpz.ThermalCorrected.ConnectedMark

/-!
# Separate spin rotations on opposite sides of a renewal

An observable confined to one side commutes with the generators on
the other. Those rotations preserve the state and annihilate its
pairing with every spin vector supported across the more distant cut.
-/

noncomputable section

open Matrix MeasureTheory Filter Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Singlet Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalTransport.Auxiliary
open scoped Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.FiniteRow

variable {d n N r : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {B β t v C ρ : ℝ}

open Kpz.ThermalState.Block Kpz.Experiment Kpz.Yangian.Corrected
open scoped MatrixOrder ComplexOrder
variable {q : One d} {S : Cartesian (One d)}

open Cartesian
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι : Type} {A : Finset ι} {F : Family ι (Obs d (n+1))} {i j l k m : ℕ}

def initialSpin (q : One d) (n k : ℕ) : Obs d n :=
  ∑ i ∈ range k, if hi : i < n then loc ⟨i,hi⟩ q else 0

lemma initial_front (q : One d) (n m : ℕ) :
    initialSpin q (n+m) n = front n m (sumSpin q n) := by
  rw [initialSpin,sumSpin,map_sum,Finset.sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [dite_eq_left (by omega : i.val < n+m),front_loc]
  rfl

lemma initial_pair (P Q : Segment d) (hp : Commute P.mat (sumSpin q P.len))
    (hl : P.len + Q.len = n) :
    Commute ((P.join Q).atLength n) (initialSpin q n P.len) := by
  subst n
  rw [initial_front,Segment.atLength,dite_eq_left (show (P.join Q).len = P.len+Q.len from rfl)]
  change Commute (tensor P.mat Q.mat) _
  rw [tensor_eq]
  have hh : Commute (front P.len Q.len P.mat) (front P.len Q.len (sumSpin q P.len)) := by
    rw [commute_iff_eq,← front_mul,← front_mul,hp.eq]
  exact hh.mul_left (commute_parts _ _).symm

omit [NeZero d] in
lemma RealSpins.initial (h : RealSpins S F A) (i : Fin 3) (k : ℕ) :
    Q F.S 0 k i = initialSpin (S i) (n+1) k := by
  simp only [initialSpin,Q,Finset.sum_apply,Nat.Ico_zero_eq_range,h.site]

lemma RealSpins.split_left (h : RealSpins S F A) (a : Fin 3) (hc : η.Conserves (S a))
    (β : ℝ) (js ks : List ℕ) (hl : span js 0 + span ks 0 = n+1) :
    Commute ((chain η β (js++ks)).atLength (n+1)) (Q F.S 0 (span js 0) a) := by
  rw [chain_append,h.initial,← chain_length η β js]
  apply initial_pair _ _ (segment_symmetry η β hc js)
  rwa [chain_length,chain_length]

lemma RealSpins.split_right (h : RealSpins S F A) (a : Fin 3) (hc : η.Conserves (S a))
    (β : ℝ) (js ks : List ℕ) (hl : span js 0 + span ks 0 = n+1) :
    Commute ((chain η β (js++ks)).atLength (n+1)) (Q F.S (span js 0) (n+1) a) := by
  have hh := h.split_left a hc β js ks hl
  have he : Q F.S (span js 0) (n+1) a =
      Q F.S 0 (n+1) a - Q F.S 0 (span js 0) a := by
    rw [Q,Q,Q,← sum_Ico_consecutive _ (Nat.zero_le (span js 0)) (by omega : span js 0 ≤ n+1),
      Pi.add_apply,add_sub_cancel_left]
  rw [he]
  refine Commute.sub_right ?_ hh
  rw [h.sum]
  apply (segment_data _ (show (chain η β (js++ks)).len = n+1 by
    rw [chain_length,span_append,span_eq];exact hl)).2.2.1
  exact segment_symmetry η β hc _

omit [NeZero d] in
lemma RealSpins.exterior (h : RealSpins S F A) (a : Fin 3)
    {J : Obs d (n+1)} (hs : ∀ i : Fin (n+1), l ≤ i.val → i.val < k → (siteMU i).Comm J) :
    Commute J (Q F.S l k a) := by
  rw [Q,Finset.sum_apply]
  apply Commute.sum_right
  intro i hi
  rw [h.site]
  split
  · exact comm_loc_iff _ (hs _ (mem_Ico.mp hi).1 (mem_Ico.mp hi).2) _
  · exact Commute.zero_right _

namespace SpinMoment

omit [Nonempty α] in
lemma symTest_static {P J X : Mat α} (hp : Commute P X) (hj : Commute J X) :
    Static (symTest P J) X := by
  have h (Q : Mat α) : state P ⁅X,Q⁆ = 0 := by
    rw [Ring.lie_def,map_sub,state_apply,state_apply,← Matrix.mul_assoc,hp.eq,
      Matrix.mul_assoc,ntr_mul_comm X,Matrix.mul_assoc,sub_self]
  intro Q
  change (2:ℂ)⁻¹ • state P (J*⁅X,Q⁆ + ⁅X,Q⁆*J) = 0
  have he : ⁅X,J⁆ = 0 := sub_eq_zero.mpr hj.symm.eq
  have h₁ := h (J*Q)
  have h₂ := h (Q*J)
  rw [leibniz,he,Matrix.zero_mul,zero_add] at h₁
  rw [leibniz,he,Matrix.mul_zero,add_zero] at h₂
  rw [map_add,h₁,h₂,add_zero,smul_zero]

end SpinMoment

omit [Nonempty α] in
/-- A term does not contribute if a spin around it is conserved. -/
lemma term_zero {F : Family ι (Matrix α α ℂ)} {P J : Matrix α α ℂ} {l j : ℕ} {i : ι}
    (hp : Commute P (Q F.S l j 0)) (hj : Commute J (Q F.S l j 0))
    (h₁ : l ≤ F.lo i) (h₂ : F.hi i ≤ j) :
    SpinMoment.symTest P J (F.z i 2) = 0 := by
  classical
  have hs := SpinMoment.symTest_static hp hj
  have hw := F.support i
  have hA : F.active {i} l j = {i} := filter_eq_self.mpr (by
    intro x hx
    obtain rfl := mem_singleton.mp hx
    omega)
  have hB : F.active ∅ l j = ∅ := by simp [Family.active]
  have h₀ : l ≤ j := by omega
  have hu := hs.one (F.corrected_vector {i} h₀).xy
  have hv := hs.one (F.corrected_vector ∅ h₀).xy
  simp only [Family.corrected,Family.Z,hA,hB,sum_singleton,one_smul,sum_empty,
    Pi.add_apply,map_add,Pi.zero_apply,add_zero] at hu hv
  simpa [hv] using hu

omit [NeZero d] in
lemma across_zero {P J : Obs d (n+1)} {k l j : ℕ}
    (hp : Commute P (Q F.S l j 0)) (hj : Commute J (Q F.S l j 0))
    (ht : F.Tested A r) (hk : l+r ≤ k+1) (he : k+r ≤ j+1) :
    SpinMoment.symTest P J (F.across A k 2) = 0 := by
  rw [Family.across,Finset.sum_apply,map_sum]
  apply sum_eq_zero
  intro i hi
  obtain ⟨hi,h₁,h₂⟩ := mem_filter.mp hi
  have hw := ht.width i hi
  exact term_zero hp hj (by omega) (by omega)

end Kpz.ThermalTransport.FiniteRow

