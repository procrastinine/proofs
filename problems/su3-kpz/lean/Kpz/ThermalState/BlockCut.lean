import Kpz.ThermalState.Segments

/-!
# Positive-interval candidates as sums over cuts

We work on a fixed ambient chain and place the first `k` bonds in
that chain, so all lengths use the same matrix algebra. A subset of
these bonds is deleted in the Gibbs weight. Sorting the subsets by
their last cut gives a triangular recursion for the signed sum.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState.Block
open Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Finset
open Kpz.CurrentBound
variable {d n : ℕ} [NeZero d]

variable {k j l : ℕ}

/-- The bonds with index less than `k` except those cut by `S`. -/
def bonds (n k : ℕ) (S : Finset ℕ) :=
  univ.filter fun i : Fin n => i.val < k ∧ i.val ∉ S

@[simp] lemma mem_bonds {i : Fin n} {S : Finset ℕ} :
    i ∈ bonds n k S ↔ i.val < k ∧ i.val ∉ S := by simp [bonds]

theorem bonds_full (n : ℕ) : bonds n n ∅ = univ := by
  ext i
  simp

theorem bonds_end {S : Finset ℕ} (hs : S ⊆ range j) (hj : j < k) :
    bonds n k (insert j S) = bonds n j S ∪ fromSite (bonds n k ∅) (j+1) := by
  ext i
  simp only [fromSite, mem_filter, mem_bonds, mem_union, mem_insert, notMem_empty, not_false_eq_true,
    and_true, not_or]
  by_cases h : i.val ∈ S
  · have hi := mem_range.mp (hs h)
    simp [h]
    omega
  · simp [h]
    omega

theorem bonds_before (η : Bond d) (k : ℕ) (S : Finset ℕ) :
    Before (k+1) (bondEnergy η (bonds n k S)) := by
  intro i hi
  refine bondEnergy_nonlocal _ _ fun x hx => ?_
  have h := (mem_bonds.mp hx).1
  omega

variable (η : Bond d) (β : ℝ) (n : ℕ)

/-- A Boltzmann weight in the ambient matrix algebra, with cuts at `S`. -/
def raw (k : ℕ) (S : Finset ℕ) := weight (bondEnergy η (bonds n k S)) β

theorem raw_full : raw η β n n ∅ = weight (η.HZ 0 (n+1)) β := by
  rw [raw, bonds_full, HZ_bonds, bondEnergy]

theorem raw_unit (k : ℕ) (S : Finset ℕ) :
    raw η β n k S * raw η (-β) n k S = 1 := weight_mul_neg _ _

theorem raw_herm (k : ℕ) (S : Finset ℕ) : (raw η β n k S)ᴴ = raw η β n k S :=
  weight_conjTranspose _ _ (bondEnergy_herm _ _)

theorem raw_end {S : Finset ℕ} (hs : S ⊆ range j) (hj : j < k) :
    raw η β n k (insert j S) =
      raw η β n j S * weight (bondEnergy η (fromSite (bonds n k ∅) (j+1))) β := by
  have hd : Disjoint (bonds n j S) (fromSite (bonds n k ∅) (j+1)) := by
    refine Finset.disjoint_left.mpr fun i hi hj' => ?_
    have hl := (mem_bonds.mp hi).1
    have hr := (mem_filter.mp hj').2
    omega
  have he : bondEnergy η (bonds n k (insert j S)) =
      bondEnergy η (bonds n j S) + bondEnergy η (fromSite (bonds n k ∅) (j+1)) := by
    rw [bonds_end hs hj, bondEnergy, Finset.sum_union hd]
    rfl
  rw [raw, he, weight_split (commute_separate (bonds_before _ _ _) (fromSite_after _ _ _)), raw]

/-- Signed sum allowing only cuts before position `l`. -/
def signedSum (p : ℝ) (k l : ℕ) :=
  ∑ S ∈ (range l).powerset, (-p)^S.card • raw η β n k S

/-- Unnormalized interval density on a prefix of `k+1` sites. -/
def density (p : ℝ) (k : ℕ) := signedSum η β n p k k

/-- Right quotient of the candidate density by the uncut Gibbs weight. -/
def quotient (p : ℝ) (k : ℕ) := density η β n p k * raw η (-β) n k ∅

/-- Relative Gibbs weight for deleting the bond at `j`. -/
def removal (j k : ℕ) := raw η β n k {j} * raw η (-β) n k ∅

theorem signed_zero (p : ℝ) (k : ℕ) :
    signedSum η β n p k 0 = raw η β n k ∅ := by simp [signedSum]

theorem signed_step (p : ℝ) (hj : j < k) :
    signedSum η β n p k (j+1) = signedSum η β n p k j -
      p • (density η β n p j * weight (bondEnergy η (fromSite (bonds n k ∅) (j+1))) β) := by
  rw [signedSum, range_add_one, sum_powerset_insert (notMem_range_self : j ∉ range j), signedSum,
    density, signedSum, Finset.sum_mul, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun S hs => ?_
  have hs' := mem_powerset.mp hs
  have hj' : j ∉ S := fun h => notMem_range_self (hs' h)
  rw [card_insert_of_notMem hj', pow_succ', raw_end η β n hs' hj, Matrix.smul_mul,
    smul_smul, neg_mul, neg_smul]

omit [NeZero d] in
private theorem collapse (A D R W Z : Obs d (n+1)) (h : R * W = 1) :
    A * D * Z = A * R * (W * D * Z) := by
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc A R W, h, Matrix.mul_one]

theorem quotient_step (p : ℝ) (hj : j < k) :
    signedSum η β n p k (j+1) * raw η (-β) n k ∅ =
      signedSum η β n p k j * raw η (-β) n k ∅ -
        p • (quotient η β n p j * removal η β n j k) := by
  have h : raw η β n k {j} = raw η β n j ∅ *
      weight (bondEnergy η (fromSite (bonds n k ∅) (j+1))) β :=
    by simpa only [insert_empty_eq] using raw_end η β n (empty_subset _) hj
  rw [signed_step η β n p hj, Matrix.sub_mul, Matrix.smul_mul, quotient, removal, h]
  exact congrArg (fun x => signedSum η β n p k j * raw η (-β) n k ∅ - p • x)
    (collapse n (density η β n p j)
      (weight (bondEnergy η (fromSite (bonds n k ∅) (j+1))) β)
      (raw η (-β) n j ∅) (raw η β n j ∅) (raw η (-β) n k ∅) (weight_neg_mul _ _))

theorem quotient_partial (p : ℝ) (hl : l ≤ k) :
    signedSum η β n p k l * raw η (-β) n k ∅ =
      1 - p • ∑ j ∈ range l, quotient η β n p j * removal η β n j k := by
  induction l with
  | zero => rw [signed_zero, raw_unit, range_zero, sum_empty, smul_zero, sub_zero]
  | succ l ih =>
    rw [quotient_step η β n p hl, ih (Nat.le_of_succ_le hl),
      sum_range_succ, smul_add, sub_add_eq_sub_sub]

theorem quotient_equation (p : ℝ) (k : ℕ) :
    quotient η β n p k = 1 - p • ∑ j ∈ range k, quotient η β n p j * removal η β n j k :=
  quotient_partial η β n p le_rfl

end Kpz.ThermalState.Block
