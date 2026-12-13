import Gacs.CA

/-!
# A common induction for scalar, cone and operator estimates

A contribution is indexed by the finite set of disturbances that occurred.
The bound on a separated family is in the order of a specified cone.
Forcing some disturbances to occur and summing over a disjoint set of
optional ones costs a product of local factors. This also bounds the change
of the sum if a disturbance is made optional.
-/

open Finset

noncomputable section

namespace Gacs.LocalWeights

variable {ι : Type*} [DecidableEq ι]

section Sums

variable {V : Type*} [AddCommMonoid V]

/-- The first set is forced and the second is optional. -/
def total (w : Finset ι → V) (A L : Finset ι) :=
  ∑ S ∈ L.powerset, w (A ∪ S)

def Z (w : Finset ι → V) (L : Finset ι) := total w ∅ L

theorem Z_eq (w : Finset ι → V) (L : Finset ι) :
    Z w L = ∑ S ∈ L.powerset, w S := by simp [Z, total]

theorem total_add (w : Finset ι → V) (A : Finset ι) {L : Finset ι}
    {j : ι} (hj : j ∉ L) :
    total w A (insert j L) = total w A L + total w (insert j A) L := by
  simp only [total, sum_powerset_insert hj, union_insert, insert_union]

theorem Z_add (w : Finset ι → V) {L : Finset ι} {j : ι} (hj : j ∉ L) :
    Z w (insert j L) = Z w L + total w {j} L := total_add w ∅ hj

end Sums

/-- The bound `b i` is the price of inserting disturbance `i`.
The factors `c i j` account for other disturbances whose effects can
overlap it. The resulting upper bound `r i` must be less than one. -/
structure Control (ι : Type*) where
  touch : ι → ι → Prop
  b : ι → ℝ
  r : ι → ℝ
  c : ι → ι → ℝ
  b_nonneg : ∀ i, 0 ≤ b i
  c_one : ∀ i j, 1 ≤ c i j
  small : ∀ i, r i < 1
  budget : ∀ i (L : Finset ι), b i * ∏ j ∈ L, c i j ≤ r i
  pay : ∀ i j, touch i j → 1 + r j ≤ c i j * (1 - r j)

namespace Control

variable (K : Control ι)

def cost (A L : Finset ι) := ∏ i ∈ A, (K.b i * ∏ j ∈ L, K.c i j)

omit [DecidableEq ι] in
theorem cost_ge (A L : Finset ι) : (∏ i ∈ A, K.b i) ≤ K.cost A L := by
  apply prod_le_prod₀ (fun i _ => K.b_nonneg i)
  exact fun i _ => le_mul_of_one_le_right (K.b_nonneg i)
    (one_le_prod₀ fun j _ => K.c_one i j)

omit [DecidableEq ι] in
theorem cost_nonneg (A L : Finset ι) : 0 ≤ K.cost A L :=
  le_trans (prod_nonneg fun i _ => K.b_nonneg i) (K.cost_ge A L)

theorem cost_force {A : Finset ι} (L : Finset ι) {j : ι} (hj : j ∉ A) :
    K.cost (insert j A) L ≤ K.r j * K.cost A L := by
  rw [cost, prod_insert hj]
  exact mul_le_mul_of_nonneg_right (K.budget j L) (K.cost_nonneg A L)

theorem cost_optional {A L : Finset ι} {i j : ι}
    (hi : i ∈ A) (hj : j ∉ L) (ht : K.touch i j) :
    (1 + K.r j) * K.cost A L ≤ (1 - K.r j) * K.cost A (insert j L) := by
  have h : K.c i j ≤ ∏ a ∈ A, K.c a j := by
    rw [← insert_erase hi, prod_insert (notMem_erase i A)]
    exact le_mul_of_one_le_right (by linarith [K.c_one i j])
      (one_le_prod₀ fun a _ => K.c_one a j)
  have hc : K.cost A (insert j L) = (∏ a ∈ A, K.c a j) * K.cost A L := by
    rw [cost, cost, ← prod_mul_distrib]
    exact prod_congr rfl fun a _ => by rw [prod_insert hj, mul_left_comm]
  rw [hc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (K.cost_nonneg A L)
  rw [mul_comm]
  exact le_trans (K.pay i j ht) (mul_le_mul_of_nonneg_right h (by linarith [K.small j]))

end Control

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Below (C : PointedCone ℝ V) (x y : V) := y - x ∈ C

/-- The two signs of `x` are both below `y`. -/
def OrderBound (C : PointedCone ℝ V) (x y : V) :=
  y + x ∈ C ∧ y - x ∈ C

variable {C : PointedCone ℝ V} {x y z t : V} {r s : ℝ}

theorem Below.trans (h : Below C x y) (g : Below C y z) : Below C x z := by
  unfold Below at *
  convert add_mem g h using 1
  abel

theorem Below.mem (h : Below C x y) (g : x ∈ C) : y ∈ C := by
  simpa using add_mem (show y - x ∈ C from h) g

theorem Below.smul (h : Below C x y) (hr : 0 ≤ r) : Below C (r • x) (r • y) := by
  rw [Below, ← smul_sub]
  exact C.smul_mem hr h

theorem scale_le (h : x ∈ C) (hrs : r ≤ s) : Below C (r • x) (s • x) := by
  rw [Below, ← sub_smul]
  exact C.smul_mem (sub_nonneg.mpr hrs) h

theorem OrderBound.weaken (h : OrderBound C x y) (g : Below C y z) :
    OrderBound C x z := by
  have hg : z - y ∈ C := g
  constructor
  · convert add_mem hg h.1 using 1
    abel
  · convert add_mem hg h.2 using 1
    abel

theorem OrderBound.add (h : OrderBound C x y) (g : OrderBound C z t) :
    OrderBound C (x + z) (y + t) := by
  constructor
  · convert add_mem h.1 g.1 using 1
    abel
  · convert add_mem h.2 g.2 using 1
    abel

theorem step_bound (h : OrderBound C x (r • y)) :
    Below C ((1 - r) • y) (y + x) ∧ Below C (y + x) ((1 + r) • y) := by
  simp only [Below, sub_smul, add_smul, one_smul]
  constructor
  · convert h.1 using 1
    abel
  · convert h.2 using 1
    abel

namespace Control

def InCone (K : Control ι) (C : PointedCone ℝ V) (w : Finset ι → V) (L : Finset ι) :=
  Z w L ∈ C ∧ ∀ A, Disjoint A L → OrderBound C (total w A L) (K.cost A L • Z w L)

variable {K : Control ι} {w : Finset ι → V} {L : Finset ι}

theorem InCone.step (g : K.InCone C w L) {j : ι} (hj : j ∉ L) :
    Below C ((1 - K.r j) • Z w L) (Z w (insert j L)) ∧
      Below C (Z w (insert j L)) ((1 + K.r j) • Z w L) := by
  have h := g.2 {j} (by simpa using hj)
  have hc : K.cost {j} L ≤ K.r j := by simpa [cost] using K.budget j L
  rw [Z_add _ hj]
  exact step_bound (h.weaken (scale_le g.1 hc))

/-- Only the step for separated supports depends on the application. -/
theorem inCone_of_separated (base : w ∅ ∈ C)
    (independent : ∀ A L, Disjoint A L → (∀ i ∈ A, ∀ j ∈ L, ¬K.touch i j) →
      Z w L ∈ C → OrderBound C (total w A L) (K.cost A L • Z w L))
    (L : Finset ι) : K.InCone C w L := by
  induction L using strongInductionOn with
  | _ L ih =>
    have hpos : Z w L ∈ C := by
      rcases L.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
      · simpa [Z, total] using base
      have g := ih (L.erase j) (erase_ssubset hj)
      have h := (g.step (notMem_erase j L)).1
      rw [insert_erase hj] at h
      exact h.mem (C.smul_mem (sub_nonneg.mpr (K.small j).le) g.1)
    refine ⟨hpos, ?_⟩
    intro A hA
    by_cases he : ∃ i ∈ A, ∃ j ∈ L, K.touch i j
    · obtain ⟨i,hi,j,hj,ht⟩ := he
      have g := ih (L.erase j) (erase_ssubset hj)
      have hj' := notMem_erase j L
      have hjA : j ∉ A := fun h => disjoint_left.mp hA h hj
      have hd : Disjoint A (L.erase j) := hA.mono_right (erase_subset j L)
      have hu := g.2 A hd
      have hv := g.2 (insert j A) (disjoint_insert_left.mpr ⟨hj',hd⟩)
      have h := (g.step hj').1
      have hc := K.cost_optional hi hj' ht
      have heq := total_add w A hj'
      rw [insert_erase hj] at heq h hc
      rw [heq]
      apply (hu.add (hv.weaken (scale_le g.1 (K.cost_force _ hjA)))).weaken
      rw [← add_smul, ← one_add_mul]
      apply (scale_le g.1 hc).trans
      rw [mul_comm, mul_smul]
      exact h.smul (K.cost_nonneg A L)
    · exact independent A L hA (fun i hi j hj ht => he ⟨i,hi,j,hj,ht⟩) hpos

end Control
end Gacs.LocalWeights
