module

public import Quench.FK.Local

/-!
# Spatial and transverse Potts interactions

The elementary terms of the quantum Hamiltonian give opposite
connectivity tests at a cut. A spatial interaction uses a connection
after the cut is closed. A transverse interaction uses failure of a
connection while the site is split.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Potts Matrix

variable {I J C V E : Type*} [Fintype C] [DecidableEq C]

/-- The unnormalized exchange \(q\delta-1\) on a pair of sites. -/
def spatial (C : Type*) [Fintype C] [DecidableEq C] [Fintype J] (p : J × J) :
    Matrix (J → C) (J → C) ℝ :=
  diagonal (fun a => q C * δ (a p.1) (a p.2) - 1)

/-- Every change of colour has weight one. -/
def change (C : Type*) [DecidableEq C] : Matrix (Unit → C) (Unit → C) ℝ :=
  fun b a => 1 - δ (b ()) (a ())

variable [Fintype J] [DecidableEq J]

def transverse (C : Type*) [DecidableEq C] (j : J) : Matrix (J → C) (J → C) ℝ :=
  recolour j - 1

omit [Fintype C] in
theorem transverse_local (j : J) :
    transverse C j = extend (fun _ : Unit => j) (change C) := by
  ext a b
  have him : univ.image (fun _ : Unit => j) = {j} := by simp
  rw [transverse, Matrix.sub_apply, Matrix.one_apply, extend, him]
  by_cases he : ∀ k ∉ ({j} : Finset J), a k = b k
  · rw [ite_eq_left he]
    have hr : recolour j a b = 1 := prod_eq_one fun k hk => by
      have hh := he k (by simpa using (mem_erase.mp hk).1)
      simp [hh]
    have h : a = b ↔ a j = b j := by
      refine ⟨fun e => congrFun e j, fun h => ?_⟩
      funext k
      by_cases e : k = j
      · exact e ▸ h
      · exact he k (by simpa using e)
    simp [hr, h, change, δ]
  · rw [ite_eq_right he]
    have hab : a ≠ b := fun h => he (fun k _ => congrFun h k)
    rw [ite_eq_right hab, sub_zero]
    push Not at he
    obtain ⟨k,hk,hne⟩ := he
    exact prod_eq_zero (mem_erase.mpr ⟨by simpa using hk, mem_univ k⟩)
      (by simp [δ, Ne.symm hne])

theorem hamiltonian (s : Equiv.Perm J) :
    H (C := C) s = -∑ j, (spatial C (j,s j) + transverse C j) := by
  ext b a
  simp only [H, Matrix.neg_apply, Matrix.sum_apply, Matrix.add_apply, ← sum_neg_distrib,
    transverse, spatial, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply, δ]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : b = a
  · subst b
    simp only [ite_true]
    ring
  · simp [h]

omit [DecidableEq J] in
theorem spatial_invariant (p : J × J) (u : Equiv.Perm C) (a b : J → C) :
    spatial C p (u ∘ a) (u ∘ b) = spatial C p a b := by
  have he : u ∘ a = u ∘ b ↔ a = b :=
    ⟨fun h => funext fun i => u.injective (congrFun h i), by rintro rfl; rfl⟩
  simp [spatial, Matrix.diagonal_apply, δ, he, u.injective.eq_iff]

omit [Fintype J] [DecidableEq J] [Fintype C] in
theorem change_invariant (u : Equiv.Perm C) (a b : Unit → C) :
    change C (u ∘ a) (u ∘ b) = change C a b := by simp [change, δ, u.injective.eq_iff]

variable [Fintype V] [DecidableEq V] [Nonempty C]

omit [DecidableEq J] [Nonempty C] in
theorem cut_diagonal (r : Setoid V) (p : J → V × V) (f : (J → C) → ℝ) :
    splitTest r (links p univ) (cutValue p (diagonal f)) =
      colourMean (r ⊔ links p univ) (fun c => f (fun j => c (p j).1)) := by
  unfold splitTest colourMean
  rw [colour_append]
  refine congrArg (· / _) (congrArg (colourSum r) (funext fun c => ?_))
  simp [cutValue, Matrix.diagonal_apply, links_le, funext_iff, Setoid.ker_def]

omit [DecidableEq J] in
theorem spatial_connection (r : Setoid V) (p : J → V × V) (b : J × J) :
    splitTest r (links p univ) (cutValue p (spatial C b)) =
      (q C - 1) * linked (r ⊔ links p univ) ((p b.1).1,(p b.2).1) := by
  rw [spatial, cut_diagonal]
  have he := spatial_test (C := C) (r ⊔ links p univ) ((p b.1).1,(p b.2).1)
  rw [splitTest, sup_bot_eq] at he
  exact he

omit [Fintype J] [DecidableEq J] in
theorem transverse_connection (r : Setoid V) (a : V × V) :
    splitTest r (links (fun _ : Unit => a) univ)
      (cutValue (fun _ : Unit => a) (change C)) =
      (q C - 1) * (1 - linked r a) := by
  have ha : links (fun _ : Unit => a) univ = wire a :=
    le_antisymm (links_le.mpr fun _ _ => wired a)
      (wire_le.mpr ((links_le (ends := fun _ : Unit => a)).mp le_rfl () (mem_univ _)))
  rw [ha]
  exact transverse_test r a

namespace Model

variable (P : Model V E) (r : Setoid V) (T : Finset E)

omit [DecidableEq J] in
theorem insertion_spatial (hq : P.q = Potts.q C) (p : J → V × V) (b : J × J) :
    P.insertion r (links p univ) T (cutValue p (spatial C b)) =
      (Potts.q C - 1) * P.prob (r ⊔ links p univ) T ((p b.1).1,(p b.2).1) := by
  rw [P.insertion_eq _ _ _ hq, prob, ← mean_mul]
  refine P.mean_congr _ _ fun ω _ => ?_
  rw [spatial_connection, sup_right_comm]
  rfl

/-- The law is on the intact graph, but the test ignores the gluing
across the measured site. -/
def splitProb (a : V × V) := P.mean (r ⊔ wire a) T (P.connect r a)

omit [Fintype J] [DecidableEq J] in
theorem insertion_transverse (hq : P.q = Potts.q C) (a : V × V) :
    P.insertion r (wire a) T (cutValue (fun _ : Unit => a) (change C)) =
      (Potts.q C - 1) * (1 - P.splitProb r T a) := by
  rw [P.insertion_eq _ _ _ hq, splitProb]
  have he : P.mean (r ⊔ wire a) T (fun ω => 1 - P.connect r a ω) =
      1 - P.mean (r ⊔ wire a) T (P.connect r a) := by rw [mean_sub, mean_const]
  rw [← he, ← mean_mul]
  exact P.mean_congr _ _ fun ω _ => transverse_test (r ⊔ links P.ends ω) a

end Model

end Quench.FK
