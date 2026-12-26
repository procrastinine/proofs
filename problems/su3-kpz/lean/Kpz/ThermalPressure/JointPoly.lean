import Kpz.ThermalPressure.JointMomentum

/-!
# Polynomials in the row phases

On the spectrum of a joint model each row acts by a continuous unimodular
phase. Finite combinations of products of phases and conjugate phases,
with bounded total weight and a bounded number of factors in each product,
form a class of continuous functions closed under sums, products and
conjugation. Under the representation they become the corresponding
combinations of products of rows and adjoint rows.
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators ComplexConjugate InnerProductSpace

namespace Kpz.ThermalPressure

open ThermalTransport

namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)}

namespace Model

variable (A : Model E R ρ)

/-- The product of the phases of a list of rows. -/
def rowProd (l : List ι) : C(X,ℂ) := (l.map A.row).prod

omit [CompactSpace X] [T2Space X] in
lemma rowProd_append (l l' : List ι) : A.rowProd (l ++ l') = A.rowProd l * A.rowProd l' := by
  simp [rowProd]

omit [CompactSpace X] [T2Space X] in
lemma rho_rowProd (l : List ι) : ρ (A.rowProd l) = (l.map R).prod := by
  rw [rowProd,map_list_prod,List.map_map]
  congr 1
  exact List.map_congr_left fun j _ => A.action j

omit [CompactSpace X] [T2Space X] in
lemma row_unit (j : ι) (x : X) : ‖A.row j x‖ = 1 := by
  have h₁ : star (A.row j) * A.row j = 1 := by
    apply A.faithful
    rw [map_mul,map_star,A.action,map_one]
    exact (A.unit j).1
  have h₂ := congrArg (fun f : C(X,ℂ) => f x) h₁
  simp only [ContinuousMap.mul_apply,ContinuousMap.star_apply,ContinuousMap.one_apply] at h₂
  have h₃ : (‖A.row j x‖^2 : ℂ) = 1 := by
    rw [← h₂,Complex.star_def,Complex.conj_mul']
  have h₄ : ‖A.row j x‖^2 = 1 := by exact_mod_cast h₃
  nlinarith [norm_nonneg (A.row j x)]

/-- Functions on the spectrum given by a combination of products of at most `k` phases and
conjugate phases, with total weight at most `Wt`. -/
def IsPoly (k : ℕ) (Wt : ℝ) (σ : X → ℂ) : Prop :=
  ∃ (N : ℕ) (a : Fin N → ℂ) (l l' : Fin N → List ι),
    σ = ⇑(∑ j, a j • (star (A.rowProd (l' j)) * A.rowProd (l j))) ∧
    ∑ j, ‖a j‖ ≤ Wt ∧ ∀ j, (l j).length + (l' j).length ≤ k

variable {A}

omit [CompactSpace X] [T2Space X] in
lemma IsPoly.mono {k k' : ℕ} {Wt Wt' : ℝ} {σ : X → ℂ} (h : A.IsPoly k Wt σ) (hk : k ≤ k')
    (hW : Wt ≤ Wt') : A.IsPoly k' Wt' σ := by
  obtain ⟨N,a,l,l',rfl,ha,hl⟩ := h
  exact ⟨N,a,l,l',rfl,ha.trans hW,fun j => (hl j).trans hk⟩

omit [CompactSpace X] [T2Space X] in
lemma IsPoly.const (z : ℂ) : A.IsPoly 0 ‖z‖ (fun _ => z) := by
  refine ⟨1,fun _ => z,fun _ => [],fun _ => [],?_,by simp,fun _ => by simp⟩
  ext x
  simp [rowProd]

omit [CompactSpace X] [T2Space X] in
lemma IsPoly.row (j : ι) : A.IsPoly 1 1 (fun x => A.row j x) := by
  refine ⟨1,fun _ => 1,fun _ => [j],fun _ => [],?_,by simp,fun _ => by simp⟩
  ext x
  simp [rowProd]

omit [CompactSpace X] [T2Space X] in
lemma IsPoly.conj_row (j : ι) : A.IsPoly 1 1 (fun x => conj (A.row j x)) := by
  refine ⟨1,fun _ => 1,fun _ => [],fun _ => [j],?_,by simp,fun _ => by simp⟩
  ext x
  simp [rowProd]

omit [CompactSpace X] [T2Space X] in
lemma IsPoly.smul {k : ℕ} {Wt : ℝ} {σ : X → ℂ} (h : A.IsPoly k Wt σ) (z : ℂ) :
    A.IsPoly k (‖z‖ * Wt) (fun x => z * σ x) := by
  obtain ⟨N,a,l,l',rfl,ha,hl⟩ := h
  refine ⟨N,fun j => z * a j,l,l',?_,?_,hl⟩
  · ext x
    simp only [ContinuousMap.coe_sum,ContinuousMap.coe_smul,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp only [norm_mul,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)

omit [CompactSpace X] [T2Space X] in
lemma IsPoly.add {k : ℕ} {W₁ W₂ : ℝ} {σ τ : X → ℂ} (h₁ : A.IsPoly k W₁ σ)
    (h₂ : A.IsPoly k W₂ τ) : A.IsPoly k (W₁ + W₂) (fun x => σ x + τ x) := by
  obtain ⟨N,a,l,l',rfl,ha,hl⟩ := h₁
  obtain ⟨N',a',k₁,k₁',rfl,ha',hk⟩ := h₂
  refine ⟨N + N',Fin.append a a',Fin.append l k₁,Fin.append l' k₁',?_,?_,?_⟩
  · ext x
    simp only [ContinuousMap.coe_sum,Finset.sum_apply]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
    linarith
  · intro j
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]; exact hl j
    · simp only [Fin.append_right]; exact hk j

omit [CompactSpace X] [T2Space X] in
lemma IsPoly.mul {k₁ k₂ : ℕ} {W₁ W₂ : ℝ} {σ τ : X → ℂ} (h₁ : A.IsPoly k₁ W₁ σ)
    (h₂ : A.IsPoly k₂ W₂ τ) (hW₁ : 0 ≤ W₁) :
    A.IsPoly (k₁ + k₂) (W₁ * W₂) (fun x => σ x * τ x) := by
  obtain ⟨N,a,l,l',rfl,ha,hl⟩ := h₁
  obtain ⟨N',a',k,k',rfl,ha',hk⟩ := h₂
  let e := finProdFinEquiv (m:=N) (n:=N')
  refine ⟨N * N',fun j => a (e.symm j).1 * a' (e.symm j).2,fun j => l (e.symm j).1 ++ k (e.symm j).2,
    fun j => l' (e.symm j).1 ++ k' (e.symm j).2,?_,?_,?_⟩
  · ext x
    simp only [ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.coe_smul,Pi.smul_apply,
      smul_eq_mul,ContinuousMap.mul_apply,ContinuousMap.star_apply,rowProd_append,star_mul]
    rw [Finset.sum_mul_sum,← Finset.sum_product',Finset.univ_product_univ]
    refine Fintype.sum_equiv e _ _ fun y => ?_
    simp only [Equiv.symm_apply_apply]
    ring
  · have h₀ : ∑ j, ‖a (e.symm j).1 * a' (e.symm j).2‖ = (∑ j, ‖a j‖) * ∑ j, ‖a' j‖ := by
      rw [Finset.sum_mul_sum,← Finset.sum_product',Finset.univ_product_univ]
      refine (Fintype.sum_equiv e _ _ fun y => ?_).symm
      simp only [Equiv.symm_apply_apply,norm_mul]
    rw [h₀]
    exact mul_le_mul ha ha' (Finset.sum_nonneg fun _ _ => norm_nonneg _) hW₁
  · intro j
    simp only [List.length_append]
    have := hl (e.symm j).1
    have := hk (e.symm j).2
    omega

omit [CompactSpace X] [T2Space X] in
lemma IsPoly.conj {k : ℕ} {Wt : ℝ} {σ : X → ℂ} (h : A.IsPoly k Wt σ) :
    A.IsPoly k Wt (fun x => conj (σ x)) := by
  obtain ⟨N,a,l,l',rfl,ha,hl⟩ := h
  refine ⟨N,fun j => conj (a j),l',l,?_,by simpa using ha,fun j => by have := hl j; omega⟩
  ext x
  simp only [ContinuousMap.coe_sum,Finset.sum_apply,ContinuousMap.coe_smul,Pi.smul_apply,
    smul_eq_mul,ContinuousMap.mul_apply,ContinuousMap.star_apply,map_sum,map_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.star_def,Complex.conj_conj]
  ring

omit [CompactSpace X] [T2Space X] in
lemma IsPoly.prod {κ : Type*} (s : Finset κ) {k : κ → ℕ} {Wt : κ → ℝ} {σ : κ → X → ℂ}
    (h : ∀ i ∈ s, A.IsPoly (k i) (Wt i) (σ i)) (hW : ∀ i ∈ s, 0 ≤ Wt i) :
    A.IsPoly (∑ i ∈ s, k i) (∏ i ∈ s, Wt i) (fun x => ∏ i ∈ s, σ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using IsPoly.const (A := A) 1
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj,Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
        (fun i hi => hW i (Finset.mem_insert_of_mem hi))) (hW j (Finset.mem_insert_self j s))

omit [CompactSpace X] [T2Space X] in
lemma IsPoly.pow {k : ℕ} {Wt : ℝ} {σ : X → ℂ} (h : A.IsPoly k Wt σ) (hW : 0 ≤ Wt) (n : ℕ) :
    A.IsPoly (n * k) (Wt^n) (fun x => σ x ^ n) := by
  have := IsPoly.prod (Finset.range n) (k := fun _ => k) (Wt := fun _ => Wt)
    (σ := fun _ => σ) (fun _ _ => h) (fun _ _ => hW)
  simpa [Finset.prod_const,Finset.sum_const] using this

omit [CompactSpace X] [T2Space X] in
lemma IsPoly.congr {k : ℕ} {Wt : ℝ} {σ τ : X → ℂ} (h : A.IsPoly k Wt σ) (he : ∀ x, σ x = τ x) :
    A.IsPoly k Wt τ := by
  rwa [show τ = σ from funext fun x => (he x).symm]

omit [CompactSpace X] [T2Space X] in
lemma IsPoly.zpow {k : ℕ} {σ : X → ℂ} (h : A.IsPoly k 1 σ) (hu : ∀ x, ‖σ x‖ = 1) (n : ℤ) :
    A.IsPoly (n.natAbs * k) 1 (fun x => σ x ^ n) := by
  obtain ⟨j,rfl | rfl⟩ := Int.eq_nat_or_neg n
  · refine ((h.pow zero_le_one j).mono (by simp) (by simp)).congr fun x => ?_
    rw [zpow_natCast]
  · refine ((h.conj.pow zero_le_one j).mono (by simp) (by simp)).congr fun x => ?_
    have hx : (σ x)⁻¹ = conj (σ x) := by
      rw [Complex.inv_def,Complex.normSq_eq_norm_sq,hu x]
      simp
    rw [zpow_neg,zpow_natCast,← inv_pow,hx]

omit [CompactSpace X] [T2Space X] in
/-- Under the representation, a polynomial in phases becomes the corresponding combination of
products of rows and adjoint rows. -/
lemma IsPoly.rho {k : ℕ} {Wt : ℝ} {σ : X → ℂ} (h : A.IsPoly k Wt σ) :
    ∃ (f : C(X,ℂ)) (N : ℕ) (a : Fin N → ℂ) (l l' : Fin N → List ι), ⇑f = σ ∧
      ρ f = ∑ j, a j • (((l' j).map R).prod.adjoint * ((l j).map R).prod) ∧
      ∑ j, ‖a j‖ ≤ Wt ∧ ∀ j, (l j).length + (l' j).length ≤ k := by
  obtain ⟨N,a,l,l',rfl,ha,hl⟩ := h
  refine ⟨_,N,a,l,l',rfl,?_,ha,hl⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,map_mul,map_star,A.rho_rowProd,A.rho_rowProd,
    ContinuousLinearMap.star_eq_adjoint]

end Model

end Joint

end Kpz.ThermalPressure
