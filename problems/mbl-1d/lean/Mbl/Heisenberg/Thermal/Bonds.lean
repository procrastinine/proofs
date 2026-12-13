module

public import Mbl.Heisenberg.Thermal.Decay
public import Mbl.Heisenberg.Locality.Hamiltonian

/-!
# Local interactions in the Gibbs exponent

A set of deleted bonds specifies a Hamiltonian that may already be
disconnected. The bound for a local summand is unchanged by deleting
further bonds. Crossing the boundary of a centered region requires one
of exactly two possible bonds.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {Λ Γ S : Finset ℤ} {W β B : ℝ} {ω : ℤ → ℝ} {p : ℤ} {q : ℕ}

/-- A bound on every local term of the half exponent, allowing an
arbitrary common bound B on the longitudinal fields. -/
def budget (W β B : ℝ) := |β / 2| * (1 + |W| * B)

lemma budget_nonneg (hB : 0 ≤ B) (W β : ℝ) : 0 ≤ budget W β B := by
  unfold budget
  positivity

lemma budget_bond (hB : 0 ≤ B) (W β : ℝ) : |β / 2| ≤ budget W β B := by
  unfold budget
  exact le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (by positivity))

def bond (Λ : Finset ℤ) (β : ℝ) (S : Finset ℤ) (i : ℤ) : Op Λ :=
  if i ∈ S then 0 else (β / 2) • exchange Λ i

lemma bond_supported (Λ : Finset ℤ) (β : ℝ) (S : Finset ℤ) (i : ℤ) :
    Supported {i,i+1} (bond Λ β S i) := by
  rw [bond]
  split
  · exact Supported.zero _
  · rw [← Complex.coe_smul]; exact (exchange_supported Λ i).smul _

lemma bond_norm (Λ : Finset ℤ) (β : ℝ) (S : Finset ℤ) (i : ℤ) :
    ‖bond Λ β S i‖ ≤ |β / 2| := by
  rw [bond]
  split
  · rw [norm_zero]; exact abs_nonneg _
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (exchange_norm_le _ _)

def field (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) (i : ℤ) : Op Λ :=
  (β / 2) • (((W * ω i / 2 : ℝ) : ℂ) • Z Λ i)

lemma field_supported (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) (i : ℤ) :
    Supported {i} (field Λ W ω β i) := by
  rw [field,← Complex.coe_smul]
  exact ((Z_supported Λ i).smul _).smul _

def generator (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) (S : Finset ℤ) :=
  ∑ i ∈ Λ, (bond Λ β S i + field Λ W ω β i)

theorem generator_empty (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) :
    generator Λ W ω β ∅ = (β / 2) • H Λ W ω := by
  simp only [generator,bond,notMem_empty,ite_false,field,H,Finset.smul_sum,smul_add]

theorem generator_restore (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ)
    (S : Finset ℤ) (i : ℤ) :
    generator Λ W ω β (insert i S) + bond Λ β S i = generator Λ W ω β S := by
  rw [← eq_sub_iff_add_eq',generator,generator,← sum_sub_distrib]
  symm
  rw [Finset.sum_eq_single i]
  · simp [bond]
  · intro j _ hj
    simp [bond,hj]
  · intro hi
    simp [bond,exchange,hi]

def interactions (Λ : Finset ℤ) (W β : ℝ) (S : Finset ℤ) (hω : ∀ i, |ω i| ≤ B) :
    Interaction Λ (budget W β B) where
  term i := bond Λ β S i + field Λ W ω β i
  support i := (bond_supported _ _ _ _).add
    ((field_supported _ _ _ _ _).mono (singleton_subset_iff.mpr (mem_insert_self _ _)))
  bound i := by
    refine (norm_add_le _ _).trans ((add_le_add (bond_norm _ _ _ _) le_rfl).trans ?_)
    rw [budget,field,norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_div (W*ω i),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [mul_add,mul_one]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (mul_le_of_le_one_right (by positivity) (Z_norm_le _ _)).trans ?_
    linarith [mul_le_mul_of_nonneg_left (hω i) (abs_nonneg W),
      mul_nonneg (abs_nonneg W) (abs_nonneg (ω i))]
  vanishes i hi := by simp [bond,field,exchange,Z,hi]

def amplitude (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) (S : Finset ℤ) :=
  exp (-generator Λ W ω β S)

theorem amplitude_nonzero (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ) (S : Finset ℤ) :
    amplitude Λ W ω β S ≠ 0 := by
  let : NormedAlgebra ℚ (Op Λ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact (NormedSpace.isUnit_exp _).ne_zero

def remove (S : Finset ℤ) (p : ℤ) (q : ℕ) :=
  insert (p-q-1) (insert (p+q) S)

lemma supported_inside (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ)
    (S : Finset ℤ) (p : ℤ) (q : ℕ) :
    Supported (region p q)
      (∑ i ∈ Λ ∩ region p q, (bond Λ β (remove S p q) i + field Λ W ω β i)) := by
  refine Supported.sum _ fun i hi => Supported.add ?_ ((field_supported _ _ _ _ _).mono
    (singleton_subset_iff.mpr (mem_inter.mp hi).2))
  have hh := (mem_inter.mp hi).2
  by_cases h : i = p+q
  · simp only [bond, remove, h, mem_insert, or_true, ite_eq_left, true_or]
    exact Supported.zero _
  refine (bond_supported _ _ _ _).mono ?_
  simp only [mem_region] at hh
  intro j hj
  simp only [mem_insert,mem_singleton] at hj
  rw [mem_region]
  omega

lemma supported_outside (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ)
    (S : Finset ℤ) (p : ℤ) (q : ℕ) :
    Outside (region p q)
      (∑ i ∈ Λ \ region p q, (bond Λ β (remove S p q) i + field Λ W ω β i)) := by
  let R := (Λ ∪ Λ.image (fun i : ℤ => i+1)) \ region p q
  refine ⟨R,disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hj).2 hi),Supported.sum _ fun i hi => ?_⟩
  have hh := mem_sdiff.mp hi
  have hm : i ∈ R := mem_sdiff.mpr ⟨mem_union_left _ hh.1,hh.2⟩
  refine Supported.add ?_ ((field_supported _ _ _ _ _).mono (singleton_subset_iff.mpr hm))
  by_cases h : i = p-q-1
  · simp only [bond,remove,h,mem_insert_self,ite_eq_left]
    exact Supported.zero _
  have hj : i+1 ∈ R := by
    refine mem_sdiff.mpr ⟨mem_union_right _ (mem_image_of_mem _ hh.1),?_⟩
    simp only [mem_region] at hh ⊢
    omega
  exact (bond_supported _ _ _ _).mono (insert_subset hm (singleton_subset_iff.mpr hj))

theorem amplitude_split (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (β : ℝ)
    (S : Finset ℤ) (p : ℤ) (q : ℕ) :
    Separates (region p q) (amplitude Λ W ω β (remove S p q)) := by
  let : NormedAlgebra ℚ (Op Λ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let f := fun i => bond Λ β (remove S p q) i + field Λ W ω β i
  let X := ∑ i ∈ Λ ∩ region p q, f i
  let Y := ∑ i ∈ Λ \ region p q, f i
  have hX : Supported (region p q) X := supported_inside _ _ _ _ _ _ _
  have hY : Outside (region p q) Y := supported_outside _ _ _ _ _ _ _
  have hc := hY.commute hX
  have h : generator Λ W ω β (remove S p q) = X+Y := (sum_inter_add_sum_sdiff _ _ _).symm
  rw [amplitude,h,neg_add,NormedSpace.exp_add_of_commute hc.neg_left.neg_right]
  obtain ⟨T,hT,hY⟩ := hY
  refine ⟨_,_,rfl,?_,T,hT,?_⟩
  · simpa only [neg_one_smul] using (hX.smul (-1)).exp
  · simpa only [neg_one_smul] using (hY.smul (-1)).exp

/-- Changing one bond restores the full exponential by right multiplication. -/
theorem change_restore (G V : Op Λ) :
    exp (-G) * change G V 1 = exp (-(G+V)) := by
  have h := Mbl.Transport.exp_tilt_cancel G (-1)
  rw [neg_neg,one_smul,neg_one_smul] at h
  rw [change,one_smul,neg_one_smul,← mul_assoc,h,one_mul]

lemma restore_one (Λ : Finset ℤ) (W β : ℝ) (S : Finset ℤ) (i : ℤ)
    (hB : 0 ≤ B) (hω : ∀ j, |ω j| ≤ B) :
    ∃ V : Op Λ, LocalFactor (fun m => region i (1+m))
        (Interaction.factorBound (budget W β B) 1) V ∧
      amplitude Λ W ω β S = amplitude Λ W ω β (insert i S) * V := by
  let F := interactions Λ W β (insert i S) hω
  have hs : Supported (region i 1) (bond Λ β S i) := by
    refine (bond_supported _ _ _ _).mono ?_
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rw [mem_region]
    omega
  refine ⟨_,F.local_change (budget_nonneg hB _ _) hs
    ((bond_norm _ _ _ _).trans (budget_bond hB _ _)),?_⟩
  change _ = exp (-generator Λ W ω β (insert i S)) *
    change (generator Λ W ω β (insert i S)) (bond Λ β S i) 1
  rw [change_restore,generator_restore]
  rfl

def splitBound (W β B : ℝ) := 2 * (Interaction.factorBound (budget W β B) 1)^2

theorem splitBound_one (hB : 0 ≤ B) (W β : ℝ) : 1 ≤ splitBound W β B := by
  unfold splitBound
  exact one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (Interaction.factorBound_one (budget_nonneg hB W β) 1))

theorem restore_pair (Λ : Finset ℤ) (W β : ℝ) (S : Finset ℤ) (p : ℤ) (q : ℕ)
    (hB : 0 ≤ B) (hω : ∀ j, |ω j| ≤ B) :
    ∃ V : Op Λ, LocalFactor (edges p q) (splitBound W β B) V ∧
      amplitude Λ W ω β S = amplitude Λ W ω β (remove S p q) * V := by
  obtain ⟨U,hU,eU⟩ := restore_one Λ W β (insert (p+q) S) (p-q-1) hB hω
  obtain ⟨V,hV,eV⟩ := restore_one Λ W β S (p+q) hB hω
  exact ⟨_,hU.mul hV,by rw [eV,eU,mul_assoc]; rfl⟩

theorem canSplit_amplitude (Λ : Finset ℤ) (W β : ℝ)
    (hB : 0 ≤ B) (hω : ∀ j, |ω j| ≤ B) :
    CanSplit (Set.range (amplitude Λ W ω β)) (splitBound W β B) := by
  rintro _ ⟨S,rfl⟩ p q
  obtain ⟨V,hV,eV⟩ := restore_pair Λ W β S p q hB hω
  exact ⟨_,V,⟨_,rfl⟩,amplitude_nonzero _ _ _ _ _,amplitude_split _ _ _ _ S _ _,hV,eV⟩

end Mbl.Heisenberg.Thermal
