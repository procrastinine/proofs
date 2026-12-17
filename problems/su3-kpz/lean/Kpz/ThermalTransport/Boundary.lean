import Kpz.ThermalTransport.Sweep
import Kpz.Singlet.Anchored
import Kpz.Rows.RowK

/-!
# Errors at the two ends of a finite sweep

The weak commutator identity in tracial space implies an exact
identity for local observables. Its error involves only two bond
commutators, two one-site partial traces, and differences of
consecutive truncations. No factor proportional to the volume
appears when passing to a second Hilbert norm.
-/

noncomputable section

open Kpz.Setting Kpz.Rows Kpz.Singlet
open scoped InnerProductSpace

namespace Kpz.ThermalTransport

variable {d : ℕ} [NeZero d] (η : Bond d)

/-- Remove a site by the tracial conditional expectation. -/
def eraseSite (i : ℤ) : Loc d →ₗ[ℂ] Loc d where
  toFun v := ⟨EL (Ns i) v,by
    obtain ⟨n,hn⟩ := v.2
    have h := EL_mem (Ns i ∩ Iv (-(n:ℤ)) (2*n+1)) (v:Hs d)
    rw [← EL_EL_inter,EL_of_mem hn] at h
    exact mem_Loc_of_mem (HL_mono Set.inter_subset_right h)⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Commutator with a single interaction on the local algebra. -/
def singleBond (i : ℤ) : Loc d →ₗ[ℂ] Loc d where
  toFun v := ⟨adB η i v,by
    obtain ⟨n,hn⟩ := v.2
    refine mem_Loc_of_mem (a := -((n:ℤ)+i.natAbs+1)) (r := 2*(n+i.natAbs+1)+1)
      (HL_mono ?_ (adB_mem η hn i))
    intro x hx
    simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,Iv,
      Set.mem_ofPred_eq] at *
    omega⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

namespace Boundary

def box (n : ℕ) : Set ℤ := Iv (-(n:ℤ)) (2*n+1)

theorem mono {m n : ℕ} (h : m ≤ n) : box m ⊆ box n :=
  Iv_subset (by omega) (by push_cast; omega)

def P (n : ℕ) : Hs d →ₗ[ℂ] Loc d := truncate (-(n:ℤ)) (2*n+1)

theorem P_eq (n : ℕ) : P (d := d) n = truncBox 0 n := by
  rw [P,truncBox,zero_sub]

theorem mem (n : ℕ) (v : Hs d) : (P n v : Hs d) ∈ HL (box n) := EL_mem _ _

/-- Commutators on the two bonds crossing the boundary of the box. -/
def ends (n : ℕ) : Loc d →ₗ[ℂ] Loc d := singleBond η (-(n:ℤ)-1) + singleBond η n

def boundaryOp (n : ℕ) : Hs d →L[ℂ] Hs d := adB η (-(n:ℤ)-1) + adB η n

def interior (n : ℕ) : Hs d →L[ℂ] Hs d :=
  ∑ i ∈ Finset.Ico (-(n:ℤ)) (n:ℤ), adB η i

theorem interior_symm (n : ℕ) (v w : Hs d) :
    ⟪interior η n v,w⟫_ℂ = ⟪v,interior η n w⟫_ℂ := by
  simp only [interior,sum_apply,sum_inner,inner_sum,adB_symm]

theorem boundaryOp_symm (n : ℕ) (v w : Hs d) :
    ⟪boundaryOp η n v,w⟫_ℂ = ⟪v,boundaryOp η n w⟫_ℂ := by
  simp only [boundaryOp,add_apply,inner_add_left,inner_add_right,adB_symm]

theorem interior_mem {n : ℕ} {v : Hs d} (hv : v ∈ HL (box n)) :
    interior η n v ∈ HL (box n) := by
  rw [interior,sum_apply]
  refine Submodule.sum_mem _ fun i hi => HL_mono ?_ (adB_mem η hv i)
  rw [Finset.mem_Ico] at hi
  intro x hx
  simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,box,Iv,
    Set.mem_ofPred_eq] at hx ⊢
  omega

theorem ends_mem {n : ℕ} {v : Hs d} (hv : v ∈ HL (box (n+1))) :
    boundaryOp η n v ∈ HL (box (n+1)) := by
  rw [boundaryOp,add_apply]
  refine Submodule.add_mem _ (HL_mono ?_ (adB_mem η hv _)) (HL_mono ?_ (adB_mem η hv _))
  all_goals
    intro x hx
    simp only [Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff,box,Iv,
      Set.mem_ofPred_eq] at hx ⊢
    omega

theorem ends_vanish (n : ℕ) (y : Hs d) : boundaryOp η (n+1) (P n y) = 0 := by
  rw [boundaryOp,add_apply,adB_eq_zero η (mem n y),
    adB_eq_zero η (mem n y),add_zero]
  all_goals simp only [box,Iv,Set.mem_ofPred_eq]; omega

theorem split {n : ℕ} {v : Hs d} (hv : v ∈ HL (box n)) :
    η.Kfun v = interior η n v + boundaryOp η n v := by
  have hs : Finset.Ico (-(n:ℤ)-1) (-(n:ℤ)+(↑(2*n+1):ℤ)+1) =
      insert ((n:ℤ)+1) (insert (-(n:ℤ)-1) (insert (n:ℤ) (Finset.Ico (-(n:ℤ)) n))) := by
    ext i
    simp only [Finset.mem_Ico,Finset.mem_insert]
    omega
  have he : adB η ((n:ℤ)+1) v = 0 := by
    apply adB_eq_zero η hv <;> simp only [box,Iv,Set.mem_ofPred_eq] <;> omega
  rw [Kfun_eq_sum_adB η hv,hs,Finset.sum_insert,Finset.sum_insert,Finset.sum_insert,he,
    interior,boundaryOp,add_apply,sum_apply]
  · abel
  all_goals simp only [Finset.mem_insert,Finset.mem_Ico]; omega


theorem project {y z : Hs d}
    (h : ∀ v ∈ Loc d, ⟪η.Kfun v,y⟫_ℂ = ⟪v,z⟫_ℂ) (n : ℕ) :
    EL (box n) z = interior η n (P n y) +
      EL (box n) (boundaryOp η n (P (n+1) y)) := by
  refine ext_inner_left ℂ fun v => ?_
  have hm := mem n v
  have hi := interior_mem η hm
  have he := ends_mem η (HL_mono (mono (Nat.le_succ n)) hm)
  have hh := h _ (mem_Loc_of_mem hm)
  rw [split η hm,inner_add_left] at hh
  have h₀ : EL (box n) (interior η n (P n y)) = interior η n (P n y) :=
    EL_of_mem (interior_mem η (mem _ _))
  rw [← inner_EL_symm]
  change ⟪(P n v : Hs d),z⟫_ℂ = _
  rw [← hh,inner_add_right,← inner_EL_symm (box n) v (boundaryOp _ _ _)]
  have hi' : ⟪(P n v : Hs d),interior η n (P n y)⟫_ℂ = ⟪v,interior η n (P n y)⟫_ℂ := by
    change ⟪EL (box n) v,_⟫_ℂ = _
    rw [inner_EL_symm,h₀]
  rw [← hi',← interior_symm,← boundaryOp_symm]
  change _ = ⟪_,EL (box n) y⟫_ℂ + ⟪_,EL (box (n+1)) y⟫_ℂ
  change boundaryOp η n (EL (box n) v) ∈ HL (box (n+1)) at he
  rw [← inner_EL_symm,EL_of_mem hi,← inner_EL_symm,EL_of_mem he]
  rfl

theorem remove_ends {n : ℕ} {v : Loc d} (hv : (v:Hs d) ∈ HL (box (n+1))) :
    P n v = eraseSite (-(n:ℤ)-1) (eraseSite ((n:ℤ)+1) v) := by
  apply Subtype.ext
  change EL (box n) (v:Hs d) = EL (Ns (-(n:ℤ)-1)) (EL (Ns ((n:ℤ)+1)) (v:Hs d))
  have h : Ns (-(n:ℤ)-1) ∩ Ns ((n:ℤ)+1) ∩ box (n+1) = box n := by
    ext i
    simp only [Ns,Set.mem_inter_iff,box,Iv,Set.mem_ofPred_eq]
    omega
  rw [EL_EL_inter,← h,← EL_EL_inter,EL_of_mem hv]

/-- The local commutator error is a difference of boundary operations
acting on two tails of the tracial vector. -/
theorem error {y z : Hs d} (h : ∀ v ∈ Loc d, ⟪η.Kfun v,y⟫_ℂ = ⟪v,z⟫_ℂ) (n : ℕ) :
    P (n+1) z - η.Kloc (P (n+1) y) =
      eraseSite (-(↑(n+1):ℤ)-1) (eraseSite ((↑(n+1):ℤ)+1)
        (ends η (n+1) (P (n+2) y - P n y))) -
      ends η (n+1) (P (n+1) y - P n y) := by
  have hm : (ends η (n+1) (P (n+2) y - P n y) : Hs d) ∈ HL (box (n+2)) :=
    ends_mem η (n := n+1) (Submodule.sub_mem _ (mem _ _) (HL_mono (mono (by omega)) (mem _ _)))
  rw [← remove_ends hm]
  apply Subtype.ext
  change EL (box (n+1)) z - η.Kfun (P (n+1) y) =
    EL (box (n+1)) (boundaryOp η (n+1) ((P (n+2) y:Hs d) - P n y)) -
      boundaryOp η (n+1) ((P (n+1) y:Hs d) - P n y)
  rw [project η h,split η (mem _ _),map_sub (boundaryOp _ _),map_sub (boundaryOp _ _),
    ends_vanish,sub_zero,sub_zero]
  abel

end Boundary
end Kpz.ThermalTransport
