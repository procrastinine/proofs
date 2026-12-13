module

public import Squeezing.RadiusBonds

@[expose] public section

/-!
# Restriction of the nearest-neighbour quench to physical spin s/2 in each cell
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


open HybridQuench Mixed

variable {e : Fin N ≃ Sites D L s} {v : Space N} {p : Equiv.Perm (Fin N)}

def withinCells (e : Fin N ≃ Sites D L s) (p : Equiv.Perm (Fin N)) :=
  ∀ i, (e (p i)).1 = (e i).1

/-- The product of the symmetric spin spaces, represented as the common
fixed subspace of all permutations of the slots within each cell. -/
def symmetricSpace (e : Fin N ≃ Sites D L s) : Submodule ℂ (Space N) where
  carrier := {v | ∀ p, withinCells e p → permute p v = v}
  zero_mem' _ _ := map_zero _
  add_mem' hv hw p hp := by rw [map_add,hv p hp,hw p hp]
  smul_mem' z v hv p hp := by rw [map_smul,hv p hp]

def cellSpin (e : Fin N ≃ Sites D L s) (S : Single) (x : Point D L) : Op N :=
  ∑ j, site S (e.symm (x,j))

theorem site_relabel (p : Equiv.Perm (Fin N)) (S : Single) (i : Fin N) (v : Space N) :
    permute p (site S i v) = site S (p i) (permute p v) := by
  rw [site,site,smul_apply,smul_apply,map_smul]
  congr 1
  apply PiLp.ext
  intro x
  simp only [permute_apply,localOp_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he : Function.update (fun j => x (p j)) i b = fun j => Function.update x (p i) b (p j) := by
    funext j
    by_cases h : j = i <;> simp [Function.update,h]
  rw [he]

theorem commute_component (hp : ∀ i j, W (p i) (p j) = W i j) (S : Single) :
    Commute (permutation p) (component S W) := by
  apply ContinuousLinearMap.ext
  intro v
  change permute p (component S W v) = component S W (permute p v)
  simp only [component,sum_apply,smul_apply,mul_apply_eq_comp,map_sum,map_smul,site_relabel]
  refine Fintype.sum_equiv p _ _ fun i => Fintype.sum_equiv p _ _ fun j => ?_
  rw [hp]

theorem commute_H (hp : ∀ i j, W (p i) (p j) = W i j) (Δ : ℝ) :
    Commute (permutation p) (H W Δ) := by
  rw [H,GraphDynamics.xxz,V,one_smul,component_scale]
  exact (Commute.zero_right _).sub_right
    (commute_scalar ((commute_component hp X).add_right (commute_component hp Y) |>.add_right
      (commute_scalar (commute_component hp Z).symm _).symm).symm _).symm

theorem symmetric_plus (e : Fin N ≃ Sites D L s) : plusX N ∈ symmetricSpace e := by
  intro p _
  rw [←ket_up,HybridProduct.permute_ket]

theorem symmetric_apply {T : Op N} (h : ∀ p, withinCells e p → Commute (permutation p) T)
    (hv : v ∈ symmetricSpace e) : T v ∈ symmetricSpace e := by
  intro p hp
  have he : permute p (T v) = T (permute p v) := DFunLike.congr_fun (h p hp).eq v
  rw [he,hv p hp]

theorem symmetric_detector (hv : v ∈ symmetricSpace e) (u y z : ℝ) :
    ((u:ℂ) • jx N + transverse N y z) v ∈ symmetricSpace e := by
  refine symmetric_apply (fun p _ => ?_) hv
  exact (commute_scalar (jx_invariant N p).symm _).symm.add_right (transverse_invariant N y z p)

theorem symmetric_swap (hv : v ∈ symmetricSpace e) {i j : Fin N}
    (he : (e i).1 = (e j).1) : permute (Equiv.swap i j) v = v := by
  apply hv
  intro k
  by_cases hki : k=i
  · rw [hki,Equiv.swap_apply_left,he]
  by_cases hkj : k=j
  · rw [hkj,Equiv.swap_apply_right,he]
  rw [Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem spin_pair (hv : v ∈ symmetricSpace e) (x : Point D L) (i j : Fin s) :
    (site X (e.symm (x,i)) * site X (e.symm (x,j)) +
     site Y (e.symm (x,i)) * site Y (e.symm (x,j)) +
     site Z (e.symm (x,i)) * site Z (e.symm (x,j))) v =
      ((1/4 + if i=j then 1/2 else 0:ℂ)) • v := by
  let a := e.symm (x,i)
  let b := e.symm (x,j)
  have he : site X a * site X b + site Y a * site Y b + site Z a * site Z b =
      (1/4:ℂ) • HybridCap.dotOp a b := by
    simp only [site,GibbsSymmetry.scalar_mul,GibbsSymmetry.mul_scalar,HybridCap.dotOp]
    module
  rw [he,smul_apply]
  by_cases h : i = j
  · subst j
    change (1/4:ℂ) • HybridCap.dotOp a a v = _
    rw [HybridCap.pauli_same,ite_eq_left rfl]
    module
  have hab : a ≠ b := fun hh => h (congrArg Prod.snd (e.symm.injective hh))
  have hab' : (e a).1 = (e b).1 := by simp [a,b]
  rw [HybridCap.pauli_pair _ _ hab,symmetric_swap hv hab',ite_eq_right h]
  module

theorem cell_casimir (hv : v ∈ symmetricSpace e) (x : Point D L) :
    ((cellSpin e X x)^2 + (cellSpin e Y x)^2 + (cellSpin e Z x)^2) v =
      (((s:ℂ)/2)*((s:ℂ)/2+1)) • v := by
  simp only [cellSpin,sq,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib,sum_apply,
    spin_pair hv]
  simp only [←Finset.sum_smul,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  module

variable [NeZero D] [NeZero L] [NeZero s]

theorem nearest_commute (hp : withinCells e p) (Δ : ℝ) :
    Commute (permutation p) (H (neighborBonds e) Δ) := by
  apply commute_H
  intro i j
  rw [neighbor_bond,neighbor_bond,hp,hp]

theorem symmetric_H (hv : v ∈ symmetricSpace e) (Δ : ℝ) :
    H (neighborBonds e) Δ v ∈ symmetricSpace e :=
  symmetric_apply (fun _ hp => nearest_commute hp Δ) hv

theorem symmetric_flow (hv : v ∈ symmetricSpace e) (Δ t : ℝ) :
    flow (neighborBonds e) Δ t v ∈ symmetricSpace e :=
  symmetric_apply (fun _ hp => (propagator_commutes (nearest_commute hp Δ).symm t).symm) hv

theorem nearest_casimir (e : Fin N ≃ Sites D L s) (Δ t : ℝ) (x : Point D L) :
    ((cellSpin e X x)^2 + (cellSpin e Y x)^2 + (cellSpin e Z x)^2)
      (flow (neighborBonds e) Δ t (plusX N)) =
    (((s:ℂ)/2)*((s:ℂ)/2+1)) • flow (neighborBonds e) Δ t (plusX N) :=
  cell_casimir (symmetric_flow (symmetric_plus e) Δ t) x

end Cells
end Squeezing.Radius
