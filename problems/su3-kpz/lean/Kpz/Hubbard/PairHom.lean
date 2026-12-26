import Kpz.Hubbard.ChainModes
import Kpz.Hubbard.ThreeSites
import Kpz.Singlet.InfiniteChain

/-!
# Two neighbouring sites in a chain

An integer matrix on two sites is placed at two neighbouring sites of a chain. The current of a bond becomes a quadratic operator in the fermions of the chain.
-/

noncomputable section
namespace Kpz.Hubbard
open Finset Matrix Kpz.Lax Kpz.Yangian Kpz.ThermalState Kpz.Yangian.Corrected Kpz.Rows
open Axis
open scoped Kronecker

/-- Integer matrices on two sites as operators on a chain with two sites. -/
def base : Pair →+* Obs 4 2 :=
  ((reindexAlgEquiv ℂ ℂ (finTwoArrowEquiv (Fin 4)).symm : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ ≃ₐ[ℂ] Obs 4 2) : _ →+* Obs 4 2).comp (Int.castRingHom ℂ).mapMatrix

theorem base_apply (X : Pair) (w v : Cfg 4 2) : base X w v = ((X (w 0,w 1) (v 0,v 1) : ℤ):ℂ) := rfl

theorem base_product (A B : Site) : base (A ⊗ₖ B) = loc 0 (cast A)*loc 1 (cast B) := by
  ext w v
  rw [Kpz.Singlet.loc_mul_loc_apply (by decide),ite_eq_left (fun k h₀ h₁ => by fin_cases k <;> simp at h₀ h₁),base_apply]
  change ((A (w 0) (v 0)*B (w 1) (v 1) : ℤ):ℂ) = ((A (w 0) (v 0) : ℤ):ℂ)*((B (w 1) (v 1) : ℤ):ℂ)
  exact Int.cast_mul _ _

theorem base_transpose (X : Pair) : base Xᵀ = (base X)ᴴ := by
  ext w v
  exact (map_intCast (starRingEnd ℂ) _).symm

variable {n : ℕ}

/-- An integer matrix on two sites at the positions `x` and `x+1` of a chain. -/
def pairHom {x : ℕ} (h : x+2 ≤ n) : Pair →+* Obs 4 n := ((Kpz.Experiment.padStar (d:=4) h 0).toAlgHom : Obs 4 2 →+* Obs 4 n).comp base

theorem pairHom_product {x : ℕ} (h : x+2 ≤ n) (A B : Site) : pairHom h (A ⊗ₖ B) = loc ⟨x,by omega⟩ (cast A)*loc ⟨x+1,by omega⟩ (cast B) := by
  change padL 4 0 n x 2 (base (A ⊗ₖ B)) = _
  rw [base_product,padL_mul h,padL_loc h 0 0 ⟨x,by omega⟩ rfl,padL_loc h 0 1 ⟨x+1,by omega⟩ rfl]

theorem pairHom_left {x : ℕ} (h : x+2 ≤ n) (A : Site) : pairHom h (left A) = loc ⟨x,by omega⟩ (cast A) := by
  rw [left,pairHom_product,one,map_one,loc_one,Matrix.mul_one]

theorem pairHom_right {x : ℕ} (h : x+2 ≤ n) (A : Site) : pairHom h (right A) = loc ⟨x+1,by omega⟩ (cast A) := by
  rw [right,pairHom_product,one,map_one,loc_one,Matrix.one_mul]

/-- The spin matrices of a site. -/
def spinTable : Triple Site
  | e => raise
  | f => lower
  | h => weight

/-- The integer matrices of a doublet. -/
def flip : Axis → Matrix (Fin 2) (Fin 2) ℤ
  | e => ee
  | f => ff
  | h => hh

theorem doublet_flip (a : Axis) (s t : Fin 2) : doublet a s t = ((flip a s t : ℤ):ℂ) := by
  cases a <;> fin_cases s <;> fin_cases t <;> simp [doublet,flip,ee,ff,hh]

theorem spinTable_sum (a : Axis) : spinTable a = ∑ s, ∑ t, flip a s t•((site s)ᵀ*site t) := by
  cases a <;> decide

/-- An integer matrix on the spin. -/
def spinCast : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) ℂ := (Int.castRingHom ℂ).mapMatrix

theorem doublet_cast (a : Axis) : doublet a = spinCast (flip a) := Matrix.ext (doublet_flip a)

section Table
variable {I A : Type*} [Fintype I] [DecidableEq I] [Ring A] [Algebra ℂ A] (m : Modes (I × Fin 2) A)

/-- One matrix unit on the positions with an integer matrix on the spin. -/
theorem quad_table (p q : I) (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    m.quad (single p q c ⊗ₖ spinCast M) = c•∑ s, ∑ t, M s t•(m.b (p,s)*m.a (q,t)) := by
  have h : (single p q c : Matrix I I ℂ) ⊗ₖ spinCast M = ∑ s, ∑ t, single (p,s) (q,t) (c*((M s t : ℤ):ℂ)) := by
    have hd : spinCast M = ∑ s, ∑ t, single s t ((M s t : ℤ):ℂ) := matrix_eq_sum_single (spinCast M)
    have hs {ι : Type} (u : Finset ι) (f : ι → Matrix (Fin 2) (Fin 2) ℂ) : (single p q c : Matrix I I ℂ) ⊗ₖ (∑ i ∈ u, f i) = ∑ i ∈ u, single p q c ⊗ₖ f i := by
      ext i j
      simp only [kroneckerMap_apply,Matrix.sum_apply,mul_sum]
    rw [hd,hs]
    refine sum_congr rfl fun s _ => ?_
    rw [hs]
    exact sum_congr rfl fun t _ => single_kronecker_single _ _ _ _ _ _
  rw [h,Modes.quad_sum,smul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Modes.quad_sum,smul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Modes.quad_single,mul_smul,Int.cast_smul_eq_zsmul]

theorem triple_single (p q : I) (c : ℂ) (a : Axis) : m.triple (single p q c) a = c•∑ s, ∑ t, flip a s t•(m.b (p,s)*m.a (q,t)) := by
  rw [Modes.triple_apply,doublet_cast,quad_table]

end Table

/-- The spin of a site as a quadratic operator. -/
theorem triple_site (x : Fin n) (c : ℂ) (a : Axis) : (modes n).triple (single x x c) a = c•loc x (cast (spinTable a)) := by
  rw [triple_single,spinTable_sum,map_sum,loc_sum]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  rw [map_sum,loc_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [modes_site,map_zsmul,← Int.cast_smul_eq_zsmul ℂ,← Int.cast_smul_eq_zsmul ℂ,loc_smul]

/-- The hops of a bond as quadratic operators. -/
theorem quad_hop {x : ℕ} (h : x+2 ≤ n) (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (modes n).quad (single ⟨x,by omega⟩ ⟨x+1,by omega⟩ c ⊗ₖ spinCast M) = c•pairHom h (hop M) := by
  have k (s t : Fin 2) : (modes n).b (⟨x,by omega⟩,s)*(modes n).a (⟨x+1,by omega⟩,t) = pairHom h (((site s)ᵀ*parity) ⊗ₖ site t) := by
    rw [pairHom_product]
    exact modes_left rfl s t
  have hh : hop M = ∑ s, ∑ t, M s t•(((site s)ᵀ*parity) ⊗ₖ site t) := by
    simp only [Fin.sum_univ_two]
    rw [hop]
    simp only [site,Matrix.cons_val_zero,Matrix.cons_val_one,add_assoc]
  rw [quad_table,hh]
  simp only [map_sum,map_zsmul,k]

theorem quad_back {x : ℕ} (h : x+2 ≤ n) (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (modes n).quad (single ⟨x+1,by omega⟩ ⟨x,by omega⟩ c ⊗ₖ spinCast M) = c•pairHom h (back M) := by
  have k (s t : Fin 2) : (modes n).b (⟨x+1,by omega⟩,s)*(modes n).a (⟨x,by omega⟩,t) = pairHom h ((parity*site t) ⊗ₖ (site s)ᵀ) := by
    rw [pairHom_product]
    exact modes_right rfl s t
  have hh : back M = ∑ s, ∑ t, M s t•((parity*site t) ⊗ₖ (site s)ᵀ) := by
    simp only [Fin.sum_univ_two]
    rw [back]
    simp only [site,Matrix.cons_val_zero,Matrix.cons_val_one,add_assoc]
  rw [quad_table,hh]
  simp only [map_sum,map_zsmul,k]

/-- The current of a bond as a quadratic operator. -/
def bondMatrix {x : ℕ} (h : x+2 ≤ n) (c : ℂ) : Matrix (Fin n) (Fin n) ℂ := single ⟨x,by omega⟩ ⟨x+1,by omega⟩ (-c)+single ⟨x+1,by omega⟩ ⟨x,by omega⟩ c

theorem triple_bond {x : ℕ} (h : x+2 ≤ n) (c : ℂ) (a : Axis) : (modes n).triple (bondMatrix h c) a = c•pairHom h (cur (flip a)) := by
  rw [bondMatrix,Modes.triple_add,Pi.add_apply,Modes.triple_apply,Modes.triple_apply,doublet_cast,quad_hop h,quad_back h,cur,map_sub,smul_sub,neg_smul,neg_add_eq_sub]

end Kpz.Hubbard
