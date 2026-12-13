module

public import Squeezing.RadiusProfiles

@[expose] public section

/-!
# Exact bond weights for the two finite-range geometries
-/

noncomputable section
namespace Squeezing.Radius
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert GraphEnergy
open Conjecture Exchange CollectiveTraces QuarticThermal
open scoped InnerProductSpace

variable {N : ℕ} {A B W : Mat N} {d F K Δ : ℝ} {S : Single}

namespace Cells
open GraphEnergy.Torus (Point step step_neg interval interval_size point_card)
variable {D L s M R n u k : ℕ}


open GraphEnergy.Torus (cube cube_card)

variable [NeZero L] [NeZero s] [NeZero R]

theorem cube_entry (e : Fin N ≃ Sites D L s) (h : R ≤ L) (i j : Fin N) :
    (cubeWalk D R s).kernel e i j =
      if (e i).1 - (e j).1 ∈ cube D L R then weight D R s else 0 := by
  let w := cubeWalk D R s
  have he (x : Sites D R s) :
      e ((w.move x).route e i) = e i - liftSites h x := by
    rw [Move.route_at,cube_displacement h,sub_eq_add_neg]
  split
  · rename_i hx
    let z := e i-e j
    have hz (l : Fin D) : (z.1 l).val < R :=
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hx l)).2
    let x : Sites D R s := (fun l => ⟨(z.1 l).val,hz l⟩,z.2)
    have hy : liftSites h x = z := Prod.ext (funext fun _ => Fin.ext rfl) rfl
    have hr : (w.move x).route e i = j := by
      apply e.injective
      rw [he,hy]
      exact sub_sub_cancel _ _
    have hu : Function.Injective fun a => (w.move a).displacement L := by
      intro a b hab
      change ((cubeWalk D R s).move a).displacement L =
        ((cubeWalk D R s).move b).displacement L at hab
      rw [cube_displacement h,cube_displacement h,neg_inj] at hab
      exact (liftSites h).injective hab
    rw [←hr]
    exact w.entry e hu i x
  rename_i hx
  by_contra hk
  obtain ⟨x,rfl⟩ := w.support e hk
  apply hx
  have hh : e i - e ((w.move x).route e i) = liftSites h x := by
    rw [he,sub_sub_cancel]
  change (e i - e ((w.move x).route e i)).1 ∈ _
  rw [hh]
  exact Fintype.mem_piFinset.mpr fun l =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(x.1 l).isLt⟩

def oneSlot (e : Fin N ≃ Point D L) : Fin N ≃ Sites D L 1 where
  toFun i := (e i,0)
  invFun x := e.symm x.1
  left_inv _ := e.symm_apply_apply _
  right_inv _ := Prod.ext (e.apply_symm_apply _) (Subsingleton.elim _ _)

theorem one_slot_cube (e : Fin N ≃ Point D L) (h : R ≤ L) :
    (cubeWalk D R 1).kernel (oneSlot e) = cubeAverage e R := by
  ext i j
  rw [cube_entry _ h]
  simp only [oneSlot,Equiv.coe_fn_mk,cubeAverage,block,Matrix.of_apply,uniformWeight,
    cube_card D h,weight,slots,mul_one]

theorem triangle_system (e : Fin N ≃ Point D L) (h : R ≤ L) (hΔ : Δ < 1) :
    System D R 1 Δ (stiffness Δ) (profile (cubeAverage e R) 1) := by
  rw [←one_slot_cube e h]
  exact cube_system _ h hΔ

theorem slot_entry (e : Fin N ≃ Sites D L s) (i j : Fin N) :
    (cubeWalk D 1 s).kernel e i j =
      if (e i).1 = (e j).1 then (s:ℝ)⁻¹ else 0 := by
  have hx (x : Point D L) : x ∈ cube D L 1 ↔ x = 0 := by
    constructor
    · intro h
      funext l
      have hl : (x l).val < 1 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h l)).2
      exact Fin.ext (show (x l).val = 0 by omega)
    rintro rfl
    exact Fintype.mem_piFinset.mpr fun l => Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp⟩
  rw [cube_entry e (R:=1) (NeZero.pos L)]
  simp only [hx,sub_eq_zero,weight,slots,one_pow,one_mul]

omit [NeZero R] in
theorem walk_apply_real {ι : Type} [Fintype ι] (w : Walk D R s ι) (e : Fin N ≃ Sites D L s)
    (i : Fin N) (f : Fin N → ℝ) :
    ∑ j, w.kernel e i j * f j = ∑ k, w.weight k * f ((w.move k).route e i) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul,smul_eq_mul] using
    w.apply e i (fun j => (f j:ℂ))

omit [NeZero R] in
theorem cell_profile {ι : Type} [Fintype ι] (w : Walk D R s ι) (e : Fin N ≃ Sites D L s)
    (i j : Fin N) :
    profile ((cubeWalk D 1 s).kernel e) (w.kernel e) i j =
      ∑ k, w.weight k *
        (if (e i).1 + ((w.move k).displacement L).1 = (e j).1 then (s:ℝ)⁻¹ else 0) := by
  let a := (cubeWalk D 1 s).kernel e
  let z := ∑ k, w.weight k *
    (if (e i).1 + ((w.move k).displacement L).1 = (e j).1 then (s:ℝ)⁻¹ else 0)
  have he (l) : ∑ q, a l i * w.kernel e l q * a q j = a l i * z := by
    simp only [mul_assoc,←Finset.mul_sum]
    rw [walk_apply_real w e l (fun q => a q j)]
    by_cases hl : (e l).1 = (e i).1
    · congr 1
      simp only [a,slot_entry,Move.route_at,Prod.fst_add,hl,z]
    simp only [a,slot_entry,ite_eq_right hl,zero_mul]
  rw [profile_apply]
  change ∑ l, ∑ q, a l i * w.kernel e l q * a q j = z
  simp only [he,←Finset.sum_mul]
  rw [show ∑ l, a l i = 1 from Walk.cols _ _ _,one_mul]

variable [NeZero D]

def direction (a : Fin D × Bool) (L : ℕ) [NeZero L] : Point D L :=
  let z : Point D L := fun i => if i = a.1 then 1 else 0
  if a.2 then z else -z

/-- Each oriented edge between cells has weight 1/(2D) and couples
every pair of slots with an additional factor 1/s. -/
theorem neighbor_bond (e : Fin N ≃ Sites D L s) (i j : Fin N) :
    neighborBonds e i j =
      ∑ a : Fin D × Bool, if (e i).1 + direction a L = (e j).1 then
        ((2:ℝ)*D*s)⁻¹ else 0 := by
  rw [neighborBonds,cell_profile]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hx : (((neighbor D 1 s).move a).displacement L).1 = direction a L := by
    have hu : (((neighbor D 1 s).move a).base L).1 =
        fun i => if i = a.1 then (1:Fin L) else 0 := by
      funext i
      simp only [neighbor,Move.base]
      split <;> rfl
    simp only [Move.displacement,apply_ite Prod.fst,Prod.fst_neg,hu,direction]
    rfl
  rw [hx]
  split
  · change ((D:ℝ)*2)⁻¹ * (s:ℝ)⁻¹ = _
    rw [mul_comm (D:ℝ),mul_inv _ (s:ℝ)]
  rw [mul_zero]

end Cells
end Squeezing.Radius
