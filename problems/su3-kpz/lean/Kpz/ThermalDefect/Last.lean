import Kpz.ThermalDefect.Ends
import Kpz.LaxFamily.Create
import Kpz.Yangian.Symmetry
import Kpz.YangianEnergy.CellSupport

/-!
# Removing the last spin

Regard the last spin as a second register. Its only interaction with the
remaining sites is then a boundary perturbation on the right. This identifies
a difference of partition ratios with the error in separation.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect


variable {d n k l : ℕ} [NeZero d] {α γ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Nonempty α] [Nonempty γ]
    {η : Bond d} {β D : ℝ}

abbrev Term (α : Type) (d : ℕ) := Matrix (α × Fin d) (α × Fin d) ℂ

omit [Nonempty α] [NeZero d] in
lemma term_on (i : Fin (n+1)) (X : Term α d) : OnSite i (thA i X) :=
  fun _ h => (commute_siteHom_thA h X).symm

omit [Nonempty α] [NeZero d] in
lemma term_norm (i : Fin n) (X : Term α d) : ‖thA i X‖ ≤ ‖X‖ := by
  let F : Term α d →⋆ₐ[ℂ] Joint α d n :=
    { thA i with map_star' := fun X => thA_conjTranspose i X }
  exact NonUnitalStarAlgHom.norm_apply_le F X

def join (n d : ℕ) : Fin d × Cfg d n ≃ Cfg d (n+1) :=
  Fin.snocEquiv (fun _ => Fin d)

def detach (n d : ℕ) := reindexAlgEquiv ℂ ℂ (join n d).symm

omit [NeZero d] in
lemma update_join (a b : Fin d) (x y : Cfg d n) (i : Fin n) :
    join n d (b,y) = Function.update (join n d (a,x)) i.castSucc (y i) ↔
      a = b ∧ y = Function.update x i (y i) := by
  have h (a : Fin d) (x : Cfg d n) (i : Fin n) : join n d (a,x) i.castSucc = x i :=
    Fin.snoc_castSucc (α:=fun _ => Fin d) a x i
  have g (a : Fin d) (x : Cfg d n) : join n d (a,x) (Fin.last n) = a :=
    Fin.snoc_last (n:=n) (α:=fun _ => Fin d) a x
  constructor
  · intro e
    constructor
    · simpa [g,(Fin.castSucc_ne_last i).symm] using (congrFun e (Fin.last n)).symm
    · funext j
      by_cases hj : j = i
      · subst j; simp
      simpa [h,hj] using congrFun e j.castSucc
  · rintro ⟨rfl,e⟩
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [g,(Fin.castSucc_ne_last i).symm]
    by_cases hk : k = i
    · subst k; simp [h]
    simpa [h,hk] using congrFun e k

omit [NeZero d] in
lemma detach_loc (i : Fin n) (A : One d) :
    detach n d (loc i.castSucc A) = siteHom (Fin d) _ (loc i A) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  change loc i.castSucc A (join n d (a,x)) (join n d (b,y)) = _
  have h (a : Fin d) (x : Cfg d n) : join n d (a,x) i.castSucc = x i :=
    Fin.snoc_castSucc (α:=fun _ => Fin d) a x i
  simp only [loc_apply,h,update_join,siteHom_apply,kronecker_apply,Matrix.one_apply]
  by_cases hab : a = b <;> simp [hab]

omit [NeZero d] in
lemma detach_final (A : One d) :
    detach n d (loc (Fin.last n) A) = auxHom (Fin d) (Cfg d n) A := by
  ext ⟨a,x⟩ ⟨b,y⟩
  change loc (Fin.last n) A (join n d (a,x)) (join n d (b,y)) = _
  have h (a : Fin d) (x : Cfg d n) (i : Fin n) : join n d (a,x) i.castSucc = x i :=
    Fin.snoc_castSucc (α:=fun _ => Fin d) a x i
  have g (a : Fin d) (x : Cfg d n) : join n d (a,x) (Fin.last n) = a :=
    Fin.snoc_last (n:=n) (α:=fun _ => Fin d) a x
  have u : Function.update (join n d (a,x)) (Fin.last n) b = join n d (b,x) := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [g]
    simp [h,Fin.castSucc_ne_last]
  simp only [loc_apply,g,u,(join n d).injective.eq_iff,
    auxHom_apply,kronecker_apply,Matrix.one_apply]
  simp [eq_comm,mul_ite]


def contactMap (d : ℕ) := (reindexAlgEquiv ℂ ℂ (cfgEquiv d)).symm.trans
    (flip (d:=d))

def contact (η : Bond d) := contactMap d η.h

lemma contact_norm (η : Bond d) : ‖contact η‖ ≤ ‖η.h‖ := by
  let m := reindex (cfgEquiv d).symm (cfgEquiv d).symm η.h
  have h := Cells.reindex_norm_le (cfgEquiv d).symm η.h
  change ‖reindex (Equiv.prodComm (Fin d) (Fin d)) (Equiv.prodComm (Fin d) (Fin d)) m‖ ≤ _
  exact (Cells.reindex_norm_le _ m).trans h

omit [NeZero d] in
lemma contact_tp2 (A B : One d) : contactMap d (tp2 A B) = B ⊗ₖ A := by
  have h : (reindexAlgEquiv ℂ ℂ (cfgEquiv d)) (A ⊗ₖ B) = tp2 A B := by
    change toCfg (A ⊗ₖ B) = loc 0 A * loc 1 B
    rw [← toCfg_kron_one,← toCfg_one_kron,← toCfg_mul,← mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul]
  rw [← h,contactMap,AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply,flip_kron]

lemma detach_old (η : Bond d) (j : Fin n) :
    detach (n+1) d (η.bondF 0 (n+2) (j.val:ℤ)) =
      siteHom (Fin d) _ (η.bondF 0 (n+1) (j.val:ℤ)) := by
  rw [Bond.bondF,Bond.bondF,dite_eq_left (by omega),dite_eq_left (by omega),sub_zero,
    Int.toNat_natCast,complete_two η.h]
  simp only [map_sum,map_smul]
  apply sum_congr rfl
  intro v _
  apply congrArg (fun X => cf v η.h • X : Joint (Fin d) d (n+1) → Joint (Fin d) d (n+1))
  rw [padL_tp2 (by omega),padL_tp2 (by omega),map_mul,map_mul]
  change detach (n+1) d (loc j.castSucc.castSucc _) *
    detach (n+1) d (loc j.succ.castSucc _) = _
  rw [detach_loc,detach_loc]
  rfl

lemma detach_edge (η : Bond d) :
    detach (n+1) d (η.bondF 0 (n+2) (n:ℤ)) = thA (Fin.last n) (contact η) := by
  rw [Bond.bondF,dite_eq_left (by omega),sub_zero,Int.toNat_natCast,
    contact,complete_two η.h]
  simp only [map_sum,map_smul]
  apply sum_congr rfl
  intro v _
  apply congrArg (fun X => cf v η.h • X : Joint (Fin d) d (n+1) → Joint (Fin d) d (n+1))
  rw [padL_tp2 (by omega),map_mul,contact_tp2,thA_kron]
  change detach (n+1) d (loc (Fin.last n).castSucc _) *
    detach (n+1) d (loc (Fin.last (n+1)) _) = _
  rw [detach_loc,detach_final,auxHom_apply,siteHom_apply,← mul_kronecker_mul,
    ← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,Matrix.one_mul,Matrix.mul_one]

lemma detach_energy (η : Bond d) :
    detach (n+1) d (η.HZ 0 (n+2)) = free η (Fin d) n +
      thA (Fin.last n) (contact η) := by
  rw [HZ_bonds,Fin.sum_univ_castSucc,map_add,map_sum,free,HZ_bonds,map_sum]
  simp only [Fin.val_castSucc,Fin.val_last,detach_old,detach_edge]


def bindLast (n d : ℕ) (α : Type) :
    (α × Fin d) × Cfg d n ≃ α × Cfg d (n+1) :=
  (Equiv.prodAssoc α (Fin d) (Cfg d n)).trans
    ((Equiv.refl α).prodCongr (join n d))

def pull (n d : ℕ) (α : Type) [Fintype α] [DecidableEq α] :=
  reindexAlgEquiv ℂ ℂ (bindLast n d α).symm

omit [NeZero d] [Nonempty α] in
lemma pull_partition (H : Joint α d (n+1)) (β : ℝ) :
    partition (pull n d α H) β = partition H β := by
  unfold partition
  rw [show weight (pull n d α H) β = pull n d α (weight H β) from
    weight_hom (pull n d α).toAlgHom H β]
  exact trace_submatrix_equiv (bindLast n d α) _

omit [NeZero d] [Nonempty α] in
lemma pull_site (H : Obs d (n+1)) :
    pull n d α (siteHom α _ H) = eB2 α (detach n d H) := by
  ext ⟨⟨a,i⟩,x⟩ ⟨⟨b,j⟩,y⟩
  change siteHom α _ H (a,join n d (i,x)) (b,join n d (j,y)) = _
  rw [eB2_apply,siteHom_apply,kronecker_apply,Matrix.one_apply,mul_comm]
  rfl

omit [NeZero d] [Nonempty α] in
lemma pull_term (X : Term α d) (i : Fin n) :
    pull n d α (thA i.castSucc X) = eA2 (Fin d) (thA i X) := by
  ext ⟨⟨a,j⟩,x⟩ ⟨⟨b,k⟩,y⟩
  change thA i.castSucc X (a,join n d (j,x)) (b,join n d (k,y)) = _
  rw [eA2_apply]
  have h (a : Fin d) (x : Cfg d n) : join n d (a,x) i.castSucc = x i :=
    Fin.snoc_castSucc (α:=fun _ => Fin d) a x i
  simp only [thA_apply,thF,h,update_join]
  by_cases hj : j = k <;> simp [hj]

omit [Nonempty α] in
lemma pull_free (η : Bond d) :
    pull (n+1) d α (free η α (n+1)) = free η (α × Fin d) n +
      eB2 α (thA (Fin.last n) (contact η)) := by
  rw [free,pull_site,detach_energy,map_add,free,eB2_site,free]

def single (η : Bond d) (β : ℝ) (X : Term α d) (n : ℕ) :=
  value η β (thA (0 : Fin (n+1)) X)

def edge (η : Bond d) (β : ℝ) (n : ℕ) :=
  value η β (thA (Fin.last n) (contact η))

theorem step_identity (η : Bond d) (β : ℝ) (X : Term α d) (n : ℕ) :
    single η β X (n+1) * edge η β n =
      value η β (eA2 (Fin d) (thA (0 : Fin (n+1)) X) +
        eB2 α (thA (Fin.last n) (contact η))) := by
  have he : (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc := rfl
  rw [single,he,edge,← value_right α η β (thA (Fin.last n) (contact η)),value,value,value,← pull_partition _ β,
    ← pull_partition (free η α (n+1)) β,map_add,pull_free,pull_term,
    add_right_comm,add_assoc]
  have hn := partition_ne_zero _ β (free_herm (α:=α) (n:=n+1) η)
  rw [← pull_partition _ β,pull_free] at hn
  exact div_mul_div_cancel₀ hn

end Kpz.ThermalDefect
