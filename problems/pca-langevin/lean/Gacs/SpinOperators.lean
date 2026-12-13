import Gacs.SiteCircuit
import Gacs.PosteriorOrder

/-!
# Products of one-spin operators

Each factor can be an operator on one spin tensored with identities.
Operators on different spins commute. At a single spin the different
responses need not commute.
-/

open Finset
noncomputable section

namespace Gacs.LocalWeights

variable {X ι V : Type*} [CStarAlgebra V] [Nontrivial V]

namespace Factors

def ordered (l : List X) (f : X → V) := (l.map f).prod

omit [Nontrivial V] in
theorem commute {l : List X} {f : X → V} {y : V} (h : ∀ x ∈ l, Commute y (f x)) :
    Commute y (ordered l f) := by
  apply Commute.list_prod_right
  intro b hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
  exact h x hx

omit [Nontrivial V] in
theorem hermitian (l : List X) {f : X → V} (hs : ∀ x, IsSelfAdjoint (f x))
    (hc : ∀ x y, x ≠ y → Commute (f x) (f y)) :
    IsSelfAdjoint (ordered l f) := by
  induction l with
  | nil => simp [ordered]
  | cons x l ih =>
    change IsSelfAdjoint (f x * ordered l f)
    apply ((hs x).commute_iff ih).mp
    refine commute fun y _ => ?_
    by_cases he : x = y
    · rw [he]
    · exact hc x y he

omit [Nontrivial V] in
theorem multiply (l : List X) (f g : X → V)
    (hc : ∀ x y, Commute (f x) (g y)) :
    ordered l (fun x => f x * g x) = ordered l f * ordered l g := by
  induction l with
  | nil => simp [ordered]
  | cons x l ih =>
    have h : Commute (g x) (ordered l f) := commute fun y _ => (hc y x).symm
    change f x * g x * ordered l (fun x => f x * g x) =
      (f x * ordered l f) * (g x * ordered l g)
    rw [ih, mul_assoc, ← mul_assoc (g x), h.eq,mul_assoc,mul_assoc]

theorem size (l : List X) (f : X → V) :
    ‖ordered l f‖ ≤ (l.map fun x => ‖f x‖).prod := by
  induction l with
  | nil => simp [ordered]
  | cons x l ih =>
    change ‖f x * ordered l f‖ ≤ ‖f x‖ * _
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

end Factors

variable [DecidableEq X] [DecidableEq ι] {P : Footprints ι X} {a : ι → ℝ}

/-- The output of a single spin in the adjoint expansion. Its ideal
effect has been normalized to the identity by congruence. -/
structure SpinFactors (P : Footprints ι X) (a : ι → ℝ) (V : Type*) [CStarAlgebra V] where
  q : X → Finset ι → V
  M : ℝ
  unit : ∀ x, q x ∅ = 1
  ignore : ∀ x A B, (∀ i ∈ B, x ∉ P.F i) → q x (A ∪ B) = q x A
  self : ∀ x A, IsSelfAdjoint (q x A)
  commute : ∀ x y, x ≠ y → ∀ A B, Commute (q x A) (q y B)
  one : 1 ≤ M
  bound : ∀ x A, ‖q x A‖ ≤ M
  cost : ∀ i, |a i| * M ^ (P.F i).card ≤ P.b i

namespace SpinFactors
open Factors
variable (u : SpinFactors P a V)

def scalar : Response P a where
  q x A := ‖u.q x A‖
  M := u.M
  unit := by simp [u.unit]
  ignore := fun x A B h => congrArg _ (u.ignore x A B h)
  one := u.one
  cost_one x A := by
    apply Response.uniform u.one
    · rw [abs_of_nonneg (norm_nonneg _)]
      exact u.bound _ _
    · intro h
      have he : u.q x A = 1 := by simpa [u.unit] using u.ignore x ∅ A h
      simp [he]
  cost := u.cost

omit [Nontrivial V] in
theorem absent (x : X) (A : Finset ι) (h : ∀ i ∈ A, x ∉ P.F i) : u.q x A = 1 := by
  simpa [u.unit] using u.ignore x ∅ A h

omit [Nontrivial V] in
theorem split (x : X) (A B : Finset ι)
    (h : ∀ i ∈ A, ∀ j ∈ B, ¬P.control.touch i j) :
    u.q x (A ∪ B) = u.q x A * u.q x B ∧ Commute (u.q x A) (u.q x B) := by
  by_cases ht : ∃ i ∈ A, x ∈ P.F i
  · obtain ⟨i,hi,hx⟩ := ht
    have hb : ∀ j ∈ B, x ∉ P.F j := fun j hj hy => h i hi j hj ⟨x,hx,hy⟩
    rw [u.ignore _ _ _ hb, u.absent _ _ hb, mul_one]
    exact ⟨rfl,Commute.one_right _⟩
  · have ha : ∀ i ∈ A, x ∉ P.F i := fun i hi hx => ht ⟨i,hi,hx⟩
    rw [union_comm, u.ignore _ _ _ ha, u.absent _ _ ha, one_mul]
    exact ⟨rfl,Commute.one_left _⟩

variable [Fintype X]

def weight (A : Finset ι) :=
  (∏ i ∈ A, a i) • ordered univ.toList (fun x => u.q x A)

omit [Nontrivial V] in
theorem self_weight (A : Finset ι) : IsSelfAdjoint (u.weight A) :=
  IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff])
    (hermitian _ (fun x => u.self x A) (fun x y h => u.commute x y h _ _))

theorem cost_weight (A : Finset ι) : ‖u.weight A‖ ≤ ∏ i ∈ A, P.b i := by
  refine le_trans ?_ (u.scalar.bounded_weight A)
  have hn := size univ.toList (fun x => u.q x A)
  rw [prod_map_toList] at hn
  rw [weight,norm_smul,Real.norm_eq_abs,Response.weight,abs_mul]
  refine mul_le_mul_of_nonneg_left (hn.trans ?_) (abs_nonneg _)
  exact le_abs_self _

theorem operator : P.control.Operator u.weight where
  unit := by simp [weight, ordered,u.unit]
  star := u.self_weight
  bound := u.cost_weight
  separate A B hd ht := by
    have hc (x y : X) : Commute (u.q x A) (u.q y B) := by
      by_cases he : x = y
      · rw [he]; exact (u.split y A B ht).2
      · exact u.commute _ _ he A B
    have he : u.weight (A ∪ B) = u.weight A * u.weight B := by
      rw [weight, weight, weight,prod_union hd,smul_mul_assoc,mul_smul_comm,smul_smul]
      have hx : (fun x => u.q x (A ∪ B)) = fun x => u.q x A * u.q x B :=
        funext fun x => (u.split x A B ht).1
      rw [hx, multiply _ (fun x => u.q x A) (fun x => u.q x B) hc]
    exact ⟨he, ((u.self_weight A).commute_iff (u.self_weight B)).mpr
      (he ▸ u.self_weight (A ∪ B))⟩

end SpinFactors
end Gacs.LocalWeights
