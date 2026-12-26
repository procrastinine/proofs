import Kpz.ThermalCorrected.PatternTests
import Kpz.ThermalCorrected.GuardSpin
import Kpz.ThermalCorrected.IntervalDensity

/-!
# The corrected charge near a current

A corrected charge on a long interval has the same overlap with a current
as the corrected charge of a group of cells around the current. All other
terms contain a vector that turns under a spin which commutes with the
state and with the current.
-/

noncomputable section

namespace Kpz.ThermalTransport.FiniteRow

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian
open Kpz.Yangian.Corrected.Window SpinMoment Kpz.ThermalState.Block
open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

section Pairs
variable {A : Type*} [Ring A] {S : ℕ → Cartesian A} {l k n : ℕ}

lemma cross_add_left (X X' Y : Cartesian A) : cross (X+X') Y = cross X Y + cross X' Y := by
  funext a
  fin_cases a <;> simp [cross] <;> noncomm_ring

lemma cross_add_right (X Y Y' : Cartesian A) : cross X (Y+Y') = cross X Y + cross X Y' := by
  funext a
  fin_cases a <;> simp [cross] <;> noncomm_ring

lemma cross_zero_left (Y : Cartesian A) : cross 0 Y = 0 := by
  funext a
  fin_cases a <;> simp [cross]

lemma cross_zero_right (X : Cartesian A) : cross X 0 = 0 := by
  funext a
  fin_cases a <;> simp [cross]

lemma cross_sums {I J : Type*} (s : Finset I) (t : Finset J) (X : I → Cartesian A)
    (Y : J → Cartesian A) :
    cross (∑ i ∈ s, X i) (∑ j ∈ t, Y j) = ∑ j ∈ t, ∑ i ∈ s, cross (X i) (Y j) := by
  classical
  have h₁ (Z : Cartesian A) : cross (∑ i ∈ s, X i) Z = ∑ i ∈ s, cross (X i) Z := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty,sum_empty,cross_zero_left]
    | insert i s hi ih => rw [sum_insert hi,sum_insert hi,cross_add_left,ih]
  induction t using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,cross_zero_right]
  | insert j t hj ih => rw [sum_insert hj,sum_insert hj,cross_add_right,ih,h₁]

/-- Ordered pairs of spins in an interval that is cut in two. -/
lemma pairs_split (hl : l ≤ k) (hk : k ≤ n) :
    pairs S l n = pairs S l k + pairs S k n + cross (Q S l k) (Q S k n) := by
  have h : ∑ y ∈ Ico k n, ∑ x ∈ Ico l y, cross (S x) (S y) =
      pairs S k n + cross (Q S l k) (Q S k n) := by
    rw [pairs,Q,Q,cross_sums,← sum_add_distrib]
    refine sum_congr rfl fun y hy => ?_
    rw [← sum_Ico_consecutive _ hl (mem_Ico.mp hy).1,add_comm]
  rw [pairs,← sum_Ico_consecutive _ hl hk,h,← add_assoc]
  rfl

end Pairs

section Tests
variable {ι α : Type} [Fintype α] [DecidableEq α] {F : Family ι (Matrix α α ℂ)}
  {P J : Matrix α α ℂ} {l k n : ℕ}

/-- A product with one factor from a conserved spin has zero test. -/
lemma cross_test_left {X Y : Cartesian (Matrix α α ℂ)} (hX : Cartesian.Vector X X)
    (hp : ∀ a, Commute P (X a)) (hj : ∀ a, Commute J (X a)) (hY : ∀ a b, Commute (X a) (Y b)) :
    symTest P J (cross X Y 2) = 0 := by
  have h (a : Fin 3) := symTest_static (hp a) (hj a)
  have e (a b c : Fin 3) : ⁅X a,X b * Y c⁆ = ⁅X a,X b⁆ * Y c := by
    rw [Ring.lie_def,Ring.lie_def,Matrix.mul_assoc,← (hY a c).eq,sub_mul,Matrix.mul_assoc,
      Matrix.mul_assoc]
  have h₀ : symTest P J (X 0 * Y 1) = 0 := by
    refine (h 1).one (y:=X 2 * Y 1) ?_
    rw [e,hX.yz,Matrix.smul_mul]
  have h₁ : symTest P J (X 1 * Y 0) = 0 := by
    refine (h 2).one (y:=X 0 * Y 0) ?_
    rw [e,hX.zx,Matrix.smul_mul]
  change symTest P J (X 0 * Y 1 - X 1 * Y 0) = 0
  rw [map_sub,h₀,h₁,sub_zero]

lemma cross_test_right {X Y : Cartesian (Matrix α α ℂ)} (hY : Cartesian.Vector Y Y)
    (hp : ∀ a, Commute P (Y a)) (hj : ∀ a, Commute J (Y a)) (hX : ∀ a b, Commute (X a) (Y b)) :
    symTest P J (cross X Y 2) = 0 := by
  have h : cross X Y 2 = -(cross Y X 2) := by
    change X 0 * Y 1 - X 1 * Y 0 = -(Y 0 * X 1 - Y 1 * X 0)
    rw [(hX 0 1).eq,(hX 1 0).eq]
    abel
  rw [h,map_neg,cross_test_left hY hp hj fun a b => (hX b a).symm,neg_zero]

variable [DecidableEq ι]

/-- The charge of an interval that is cut in two. -/
lemma corrected_split (t : Finset ι) (hl : l ≤ k) (hk : k ≤ n) :
    F.corrected t l n = F.corrected t l k + F.corrected t k n +
      (cross (Q F.S l k) (Q F.S k n) +
        ∑ i ∈ (F.active t l n).filter (fun i => F.lo i < k ∧ k < F.hi i), F.z i) := by
  have h : ∑ i ∈ F.active t l n, F.z i = ∑ i ∈ F.active t l k, F.z i +
      ∑ i ∈ F.active t k n, F.z i +
        ∑ i ∈ (F.active t l n).filter (fun i => F.lo i < k ∧ k < F.hi i), F.z i := by
    have hd : Disjoint (F.active t l k) (F.active t k n) := disjoint_left.mpr fun i h₁ h₂ => by
      have a₁ := (mem_filter.mp h₁).2
      have a₂ := (mem_filter.mp h₂).2
      have := F.support i
      omega
    rw [← sum_union hd,← sum_filter_not_add_sum_filter (F.active t l n)
      (fun i => F.lo i < k ∧ k < F.hi i)]
    refine congrArg (· + _) (sum_congr ?_ fun _ _ => rfl)
    ext i
    simp only [Family.active,mem_filter,mem_union]
    have := F.support i
    constructor
    · rintro ⟨⟨h₁,h₂⟩,h₃⟩
      by_cases hi : k ≤ F.lo i
      · exact .inr ⟨h₁,by omega⟩
      · exact .inl ⟨h₁,by omega⟩
    · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
      · exact ⟨⟨h₁,by omega⟩,by omega⟩
      · exact ⟨⟨h₁,by omega⟩,by omega⟩
  simp only [Family.corrected,Family.Z,one_smul]
  rw [pairs_split hl hk,h]
  abel

omit [DecidableEq ι] in
lemma spins_apart (F : Family ι (Matrix α α ℂ)) (a b : Fin 3) :
    Commute (Q F.S l k a) (Q F.S k n b) := by
  rw [Q,Q,Finset.sum_apply,Finset.sum_apply]
  exact Commute.sum_left _ _ _ fun x hx => Commute.sum_right _ _ _ fun y hy =>
    sub_eq_zero.mp (F.separate x y ((mem_Ico.mp hx).2.trans_le (mem_Ico.mp hy).1) a b)

/-- The test of a charge on an interval that is cut in two. -/
lemma test_split (τ : Matrix α α ℂ →ₗ[ℂ] ℂ) (t : Finset ι) (hl : l ≤ k) (hk : k ≤ n) :
    τ (F.corrected t l n 2) = τ (F.corrected t l k 2) + τ (F.corrected t k n 2) +
      (τ (cross (Q F.S l k) (Q F.S k n) 2) +
        ∑ i ∈ (F.active t l n).filter (fun i => F.lo i < k ∧ k < F.hi i), τ (F.z i 2)) := by
  have h := congrFun (corrected_split (F:=F) t hl hk) 2
  rw [h,Pi.add_apply,Pi.add_apply,Pi.add_apply,Finset.sum_apply,map_add,map_add,map_add,map_sum]

variable {r x y z u v : ℕ} {t : Finset ι}

/-- Conditions under which the charge to the left of a cut does not contribute. -/
lemma cut_left (hw : ∀ i ∈ t, F.hi i - F.lo i ≤ r)
    (hp : ∀ a, Commute P (Q F.S l y a)) (hj : ∀ a, Commute J (Q F.S l y a))
    (hp' : Commute P (Q F.S l u 0)) (hj' : Commute J (Q F.S l u 0))
    (hy : l ≤ y) (hn : y ≤ n) (hu : y+r ≤ u+1) :
    symTest P J (F.corrected t l n 2) = symTest P J (F.corrected t y n 2) := by
  have h₁ : symTest P J (F.corrected t l y 2) = 0 :=
    (symTest_static (hp 0) (hj 0)).one (F.corrected_vector t hy).xy
  have h₂ : symTest P J (cross (Q F.S l y) (Q F.S y n) 2) = 0 :=
    cross_test_left (F.total_cartesian hy) hp hj (spins_apart F)
  rw [test_split _ t hy hn,h₁,h₂,zero_add,zero_add,add_eq_left]
  refine sum_eq_zero fun i hi => ?_
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hi
  obtain ⟨h₅,h₆⟩ := mem_filter.mp h₃
  have := hw i h₅
  exact term_zero hp' hj' h₆.1 (by omega)

/-- Conditions under which the charge to the right of a cut does not contribute. -/
lemma cut_right (hw : ∀ i ∈ t, F.hi i - F.lo i ≤ r)
    (hp : ∀ a, Commute P (Q F.S z n a)) (hj : ∀ a, Commute J (Q F.S z n a))
    (hp' : Commute P (Q F.S v n 0)) (hj' : Commute J (Q F.S v n 0))
    (hz : l ≤ z) (hn : z ≤ n) (hv : v+r ≤ z+1) :
    symTest P J (F.corrected t l n 2) = symTest P J (F.corrected t l z 2) := by
  have h₁ : symTest P J (F.corrected t z n 2) = 0 :=
    (symTest_static (hp 0) (hj 0)).one (F.corrected_vector t hn).xy
  have h₂ : symTest P J (cross (Q F.S l z) (Q F.S z n) 2) = 0 :=
    cross_test_right (F.total_cartesian hn) hp hj (spins_apart F)
  rw [test_split _ t hz hn,h₁,h₂,add_zero,zero_add,add_eq_left]
  refine sum_eq_zero fun i hi => ?_
  obtain ⟨h₃,h₄⟩ := mem_filter.mp hi
  obtain ⟨h₅,h₆⟩ := mem_filter.mp h₃
  have := hw i h₅
  exact term_zero hp' hj' (by omega) h₆.2

omit [DecidableEq ι] in
/-- Total spins outside an interval do not contribute either. -/
lemma spin_middle (hp : ∀ a, Commute P (Q F.S l y a)) (hj : ∀ a, Commute J (Q F.S l y a))
    (hp' : ∀ a, Commute P (Q F.S z n a)) (hj' : ∀ a, Commute J (Q F.S z n a))
    (hy : l ≤ y) (hz : y ≤ z) (hn : z ≤ n) :
    symTest P J (Q F.S l n 2) = symTest P J (Q F.S y z 2) := by
  have h₁ : symTest P J (Q F.S l y 2) = 0 :=
    (symTest_static (hp 0) (hj 0)).one (F.total_cartesian hy).xy
  have h₂ : symTest P J (Q F.S z n 2) = 0 :=
    (symTest_static (hp' 0) (hj' 0)).one (F.total_cartesian hn).xy
  have h : Q F.S l n = Q F.S l y + Q F.S y z + Q F.S z n := by
    rw [Q,Q,Q,Q,sum_Ico_consecutive _ hy hz,sum_Ico_consecutive _ (hy.trans hz) hn]
  rw [h,Pi.add_apply,Pi.add_apply,map_add,map_add,h₁,h₂,zero_add,add_zero]

end Tests

end Kpz.ThermalTransport.FiniteRow
