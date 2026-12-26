import Kpz.YangianCorrected.CoefficientRTT

/-!
# Lowering a vector by the coefficients of the doublet

The exchange relation expresses the commutator of two coefficients as a
finite sum of products. In these products one can keep every lowering
coefficient on the left. If a vector is a common eigenvector of the diagonal
coefficients and is annihilated by the raising ones, the vectors obtained
from it by lowering therefore span an invariant subspace.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Fundamental

open Axis Matrix Finset
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A]

/-- The exchange relation for the entries of a series of two by two matrices. -/
structure EntryExchange (M : ℕ → Block A) : Prop where
  base : M 0 = 1
  entries : ∀ m n i j k l, M m k l * M (n+1) i j - M (m+1) k l * M n i j - 2*(M m k j * M n i l) =
    M (n+1) i j * M m k l - M n i j * M (m+1) k l - 2*(M n k j * M m i l)

omit [Ring A] in
private theorem entry_two {R : Type*} [Ring R] (X Y : Block (Block R)) (i j k l : Fin 2) :
    (X*Y) i j k l = ∑ p, ∑ q, X i p k q * Y p j q l := by
  simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.add_apply]

private theorem entry_scalar (x : A) (i j : Fin 2) : scalar x i j = if i = j then x else 0 := by
  fin_cases i <;> fin_cases j <;> simp [scalar]

private theorem entry_first (X : Block A) (i j k l : Fin 2) :
    first X i j k l = if i = j then X k l else 0 := by
  fin_cases i <;> fin_cases j <;> simp [first,scalar]

section
variable [Algebra ℂ A]

private theorem entry_other (X : Block A) (i j k l : Fin 2) :
    other X i j k l = if k = l then X i j else 0 := by
  rw [other,AlgHom.mapMatrix_apply,Matrix.map_apply,embed_def,entry_scalar]

private theorem first_other (X Y : Block A) (i j k l : Fin 2) :
    (first X * other Y) i j k l = X k l * Y i j := by
  rw [entry_two]
  simp [entry_first,entry_other]

private theorem other_first (X Y : Block A) (i j k l : Fin 2) :
    (other Y * first X) i j k l = Y i j * X k l := by
  rw [entry_two]
  simp [entry_first,entry_other]

private theorem before_swap (X : Block (Block A)) (i j k l : Fin 2) :
    (X * swap (A:=A)) i j k l = X i l k j := by
  rw [entry_two]
  fin_cases j <;> fin_cases l <;> simp [swap_apply]

private theorem after_swap (X : Block (Block A)) (i j k l : Fin 2) :
    (swap (A:=A) * X) i j k l = X k j i l := by
  rw [entry_two]
  fin_cases i <;> fin_cases k <;> simp [swap_apply]

theorem Solution.entry_exchange {q j : Triple A} {M : ℕ → Block A}
    (hm : Solution q j M) : EntryExchange M where
  base := hm.base
  entries m n i j k l := by
    have h := congrFun (congrFun (congrFun (congrFun (hm.rtt m n) i) j) k) l
    simpa only [two_mul,Matrix.sub_apply,Matrix.add_apply,first_other,other_first,before_swap,
      after_swap] using h

end

namespace EntryExchange
variable {M : ℕ → Block A} (hM : EntryExchange M)
include hM

/-- The commutator of two coefficients. -/
theorem commute (m n : ℕ) (i j k l : Fin 2) :
    M m k l * M n i j = M n i j * M m k l -
      2*∑ p ∈ range m, (M p k j * M (m+n-1-p) i l - M (m+n-1-p) k j * M p i l) := by
  induction m generalizing n with
  | zero =>
    rw [hM.base]
    by_cases h : k = l <;> simp [Matrix.one_apply,h]
  | succ m ih =>
    have h := hM.entries m n i j k l
    have hi := ih (n+1)
    have hs : ∑ p ∈ range m, (M p k j * M (m+(n+1)-1-p) i l - M (m+(n+1)-1-p) k j * M p i l) =
        ∑ p ∈ range m, (M p k j * M (m+1+n-1-p) i l - M (m+1+n-1-p) k j * M p i l) :=
      Finset.sum_congr rfl fun p _ => by rw [show m+(n+1)-1-p = m+1+n-1-p by omega]
    rw [hs] at hi
    rw [Finset.sum_range_succ,show m+1+n-1-m = n by omega]
    linear_combination (norm := noncomm_ring) hi - h

end EntryExchange

section Module
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {M : ℕ → Block (Module.End ℂ V)}

/-- A subspace annihilated by the raising coefficients and preserved by the diagonal ones. -/
structure Highest (M : ℕ → Block (Module.End ℂ V)) (U : Submodule ℂ V) : Prop where
  raise : ∀ n, ∀ x ∈ U, M n 1 0 x = 0
  first : ∀ n, ∀ x ∈ U, M n 0 0 x ∈ U
  last : ∀ n, ∀ x ∈ U, M n 1 1 x ∈ U

/-- The span of all vectors lowered k times. -/
def layer (M : ℕ → Block (Module.End ℂ V)) (U : Submodule ℂ V) : ℕ → Submodule ℂ V
  | 0 => U
  | k+1 => ⨆ n, (layer M U k).map (M n 0 1)

theorem layer_lower {U : Submodule ℂ V} {x : V} {k : ℕ} (n : ℕ) (hx : x ∈ layer M U k) :
    M n 0 1 x ∈ layer M U (k+1) :=
  le_iSup (fun n => (layer M U k).map (M n 0 1)) n (Submodule.mem_map_of_mem hx)

theorem layer_next {U W : Submodule ℂ V} {k : ℕ} {T : Module.End ℂ V}
    (h : ∀ n, ∀ x ∈ layer M U k, T (M n 0 1 x) ∈ W) : ∀ y ∈ layer M U (k+1), T y ∈ W := by
  have : layer M U (k+1) ≤ W.comap T := by
    refine iSup_le fun n => ?_
    rw [Submodule.map_le_iff_le_comap]
    exact h n
  exact this

/-- All the vectors obtained by lowering. -/
def lowerings (M : ℕ → Block (Module.End ℂ V)) (U : Submodule ℂ V) : Submodule ℂ V :=
  ⨆ k, layer M U k

theorem layer_lowerings (U : Submodule ℂ V) (k : ℕ) : layer M U k ≤ lowerings M U :=
  le_iSup (layer M U) k

namespace EntryExchange
variable {U : Submodule ℂ V} (hM : EntryExchange M) (hU : Highest M U)
include hM

theorem commute_apply (m n : ℕ) (i j k l : Fin 2) (x : V) :
    M m k l (M n i j x) = M n i j (M m k l x) -
      (2:ℂ) • ∑ p ∈ range m, (M p k j (M (m+n-1-p) i l x) - M (m+n-1-p) k j (M p i l x)) := by
  have h := congrArg (fun T : Module.End ℂ V => T x) (hM.commute m n i j k l)
  simp only [two_mul,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sum_apply,
    mul_apply_eq_comp] at h
  rw [h,two_smul]

include hU

theorem diagonal_first (k : ℕ) : ∀ n, ∀ x ∈ layer M U k, M n 0 0 x ∈ layer M U k := by
  induction k with
  | zero => exact hU.first
  | succ k ih =>
    intro n
    refine layer_next fun m x hx => ?_
    rw [hM.commute_apply n m 0 1 0 0]
    exact Submodule.sub_mem _ (layer_lower _ (ih _ _ hx)) (Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun p _ => Submodule.sub_mem _ (layer_lower _ (ih _ _ hx))
        (layer_lower _ (ih _ _ hx))))

theorem diagonal_last (k : ℕ) : ∀ n, ∀ x ∈ layer M U k, M n 1 1 x ∈ layer M U k := by
  induction k with
  | zero => exact hU.last
  | succ k ih =>
    intro n
    refine layer_next fun m x hx => ?_
    have h := hM.commute_apply m n 1 1 0 1 x
    rw [eq_sub_iff_add_eq] at h
    rw [← h]
    exact Submodule.add_mem _ (layer_lower _ (ih _ _ hx)) (Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun p _ => Submodule.sub_mem _ (layer_lower _ (ih _ _ hx))
        (layer_lower _ (ih _ _ hx))))

theorem raising (k : ℕ) : ∀ n, ∀ x ∈ layer M U k, M n 1 0 x ∈ lowerings M U := by
  induction k with
  | zero =>
    intro n x hx
    rw [hU.raise n x hx]
    exact Submodule.zero_mem _
  | succ k ih =>
    intro n
    refine layer_next fun m x hx => ?_
    have hb : lowerings M U ≤ (lowerings M U).comap (M m 0 1) :=
      iSup_le fun k z hz => layer_lowerings U (k+1) (layer_lower m hz)
    have hc (p q : ℕ) : M p 1 1 (M q 0 0 x) ∈ lowerings M U :=
      layer_lowerings U k (hM.diagonal_last hU k p _ (hM.diagonal_first hU k q _ hx))
    rw [hM.commute_apply n m 0 1 1 0]
    exact Submodule.sub_mem _ (hb (ih _ _ hx)) (Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun p _ => Submodule.sub_mem _ (hc _ _) (hc _ _)))

/-- The span of the lowered vectors is invariant under every coefficient. -/
theorem lowerings_stable (n : ℕ) (i j : Fin 2) : ∀ x ∈ lowerings M U, M n i j x ∈ lowerings M U := by
  have hs {T : Module.End ℂ V} (h : ∀ k, ∀ y ∈ layer M U k, T y ∈ lowerings M U) :
      ∀ x ∈ lowerings M U, T x ∈ lowerings M U := by
    have : lowerings M U ≤ (lowerings M U).comap T := iSup_le h
    exact this
  fin_cases i <;> fin_cases j
  · exact hs fun k y hy => layer_lowerings U k (hM.diagonal_first hU k n y hy)
  · exact hs fun k y hy => layer_lowerings U (k+1) (layer_lower n hy)
  · exact hs fun k y hy => hM.raising hU k n y hy
  · exact hs fun k y hy => layer_lowerings U k (hM.diagonal_last hU k n y hy)

end EntryExchange
end Module
end Fundamental
end Kpz.Yangian.Corrected
