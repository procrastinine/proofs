module

public import Quench.FK.Pinning
public import Mathlib.Logic.Equiv.Fintype

/-!
# Imposing distinct colours on an invariant insertion

All injections of the same index set into the colours give the same
spin sum. Inclusion and exclusion then replace the prescribed colours
by ordinary uncoloured wires.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts
variable {V E C I : Type*}

/-- Invariance under a common permutation of all the colours. -/
def Invariant (f : (V → C) → ℝ) : Prop :=
  ∀ (u : Equiv.Perm C) (c : V → C), f (u ∘ c) = f c

theorem Invariant.sub {f g : (V → C) → ℝ} (hf : Invariant f) (hg : Invariant g) :
    Invariant (fun c => f c - g c) := fun u c => by simp only [hf u, hg u]

theorem Invariant.mul {f : (V → C) → ℝ} (hf : Invariant f) (z : ℝ) :
    Invariant (fun c => z * f c) := fun u c => by simp only [hf u]

theorem invariant_ker (u : Equiv.Perm C) (c : V → C) :
    Setoid.ker (u ∘ c) = Setoid.ker c :=
  Setoid.ext fun _ _ => u.injective.eq_iff

theorem invariant_bond [DecidableEq C] [Fintype C] (a : V × V) :
    Invariant (bond (C := C) a) := by
  intro u c
  simp [bond, δ, u.injective.eq_iff]

theorem invariant_matrix [Fintype I] (p : I → V × V) (Y : Matrix (I → C) (I → C) ℝ)
    (hY : ∀ (u : Equiv.Perm C) (a b : I → C), Y (u ∘ a) (u ∘ b) = Y a b) :
    Invariant (cutValue p Y) :=
  fun u c => hY u (fun i => c (p i).1) (fun i => c (p i).2)

variable [Fintype I] [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

def offDiag (I : Type*) [Fintype I] : Finset (I × I) := univ.filter (fun p => p.1 ≠ p.2)

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem distinct_product (x : I → V) (c : V → C) :
    (if Function.Injective (c ∘ x) then (1 : ℝ) else 0) =
      ∏ p ∈ offDiag I, (1 + -δ (c (x p.1)) (c (x p.2))) := by
  split
  · rename_i h
    symm
    refine prod_eq_one fun p hp => ?_
    have hn : c (x p.1) ≠ c (x p.2) := fun he => (mem_filter.mp hp).2 (h he)
    simp [δ, hn]
  · rename_i h
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i, j, he, hn⟩ := h
    have hmem : (i,j) ∈ offDiag I := mem_filter.mpr ⟨mem_univ _, hn⟩
    change c (x i) = c (x j) at he
    symm
    exact prod_eq_zero hmem (by simp [he])

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem distinct_expansion (x : I → V) (c : V → C) :
    (if Function.Injective (c ∘ x) then (1 : ℝ) else 0) =
      ∑ D ∈ (offDiag I).powerset, (-1 : ℝ) ^ D.card *
        (if links (Prod.map x x) D ≤ Setoid.ker c then 1 else 0) := by
  rw [distinct_product, prod_one_add]
  refine sum_congr rfl fun D _ => ?_
  rw [← equalities (Prod.map x x), ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ => (neg_one_mul _).symm

namespace Model

variable (P : Model V E) (r : Setoid V) (T : Finset E)

omit [Fintype V] [DecidableEq V] [Fintype C] in
theorem invariant_weight : Invariant (P.spinWeight (C := C) T) := by
  intro u c
  simp [spinWeight, δ, u.injective.eq_iff]

theorem pin_symmetry (x : I → V) {d z : I → C} (hd : Function.Injective d)
    (hz : Function.Injective z) {f : (V → C) → ℝ} (hf : Invariant f) :
    P.spinTotal r T (fun c => pins x d c * f c) =
      P.spinTotal r T (fun c => pins x z c * f c) := by
  obtain ⟨u, hu⟩ := Equiv.Perm.exists_extending_pair d z hd hz
  refine Fintype.sum_equiv ((Equiv.refl V).arrowCongr u) _ _ fun c => ?_
  have he : (u ∘ c) ∘ x = z ↔ c ∘ x = d := by
    simp only [funext_iff, Function.comp_apply, ← hu, u.injective.eq_iff]
  change (if r ≤ Setoid.ker c then P.spinWeight T c * (pins x d c * f c) else 0) =
    (if r ≤ Setoid.ker (u ∘ c) then P.spinWeight T (u ∘ c) * (pins x z (u ∘ c) * f (u ∘ c)) else 0)
  rw [invariant_ker, P.invariant_weight T u c, hf]
  simp [pins, δ, he]

theorem sum_spins {J : Type*} (S : Finset J) (f : J → (V → C) → ℝ) :
    P.spinTotal r T (fun c => ∑ j ∈ S, f j c) = ∑ j ∈ S, P.spinTotal r T (f j) := by
  unfold spinTotal
  simp only [colour_quotient, mul_sum]
  rw [sum_comm]

theorem distinct_sum (x : I → V) {d : I → C} (hd : Function.Injective d)
    {f : (V → C) → ℝ} (hf : Invariant f) :
    P.spinTotal r T (fun c => (if Function.Injective (c ∘ x) then 1 else 0) * f c) =
      ((univ.filter (fun z : I → C => Function.Injective z)).card : ℝ) *
        P.spinTotal r T (fun c => pins x d c * f c) := by
  let Y := univ.filter (fun z : I → C => Function.Injective z)
  have he (c : V → C) : (if Function.Injective (c ∘ x) then (1 : ℝ) else 0) =
      ∑ z ∈ Y, pins x z c := by simp [pins, δ, Y]
  simp only [he, sum_mul]
  rw [sum_spins _ _ _ Y (fun z c => pins x z c * f c)]
  calc
    _ = ∑ _z ∈ Y, P.spinTotal r T (fun c => pins x d c * f c) :=
      sum_congr rfl fun z hz => P.pin_symmetry r T x (mem_filter.mp hz).2 hd hf
    _ = _ := by simp [Y]

theorem pin_expansion (x : I → V) {d : I → C} (hd : Function.Injective d)
    {f : (V → C) → ℝ} (hf : Invariant f) :
    ((univ.filter (fun z : I → C => Function.Injective z)).card : ℝ) *
        P.spinTotal r T (fun c => pins x d c * f c) =
      ∑ D ∈ (offDiag I).powerset, (-1 : ℝ) ^ D.card *
        P.spinTotal (r ⊔ links (Prod.map x x) D) T f := by
  rw [← P.distinct_sum r T x hd hf]
  simp only [distinct_expansion, sum_mul, mul_assoc, ite_mul, one_mul, zero_mul]
  rw [sum_spins _ _ _ _ (fun D c => (-1 : ℝ) ^ D.card *
    (if links (Prod.map x x) D ≤ Setoid.ker c then f c else 0))]
  simp only [spin_sum_mul, impose]

end Model

end Quench.FK
