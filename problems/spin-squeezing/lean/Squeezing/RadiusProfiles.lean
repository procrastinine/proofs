module

public import Squeezing.RadiusObservation

@[expose] public section

/-!
# Overlapping cubic averages and the symmetric nearest-neighbour walk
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


variable [NeZero L] [NeZero s] [NeZero R]

/-- Average over all slots in a translated R-cube. -/
def cubeWalk (D R s : ℕ) [NeZero R] [NeZero s] : Walk D R s (Sites D R s) where
  move x := ⟨fun j => (x.1 j).val,fun j => (x.1 j).isLt.le,x.2,false⟩
  weight _ := weight D R s
  nn _ := weight_nn _ _ _
  mass := by
    have hp := slots_pos D (NeZero.pos R) (NeZero.pos s)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,point_card,Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hp.ne' : (slots D R s:ℝ) ≠ 0)

theorem cube_displacement (h : R ≤ L) (x : Sites D R s) :
    ((cubeWalk D R s).move x).displacement L = -liftSites h x := by
  change -(fun j => Fin.ofNat L (x.1 j).val,x.2) = _
  congr 1
  refine Prod.ext (funext fun j => Fin.ext ?_) rfl
  exact Nat.mod_eq_of_lt ((x.1 j).isLt.trans_le h)

theorem cube_rows (e : Fin N ≃ Sites D L s) (h : R ≤ L) :
    Averages ((cubeWalk D R s).kernel e) (weight D R s) := by
  have hp := slots_pos D (NeZero.pos R) (NeZero.pos s)
  refine Walk.averages _ e ?_ (weight_nn _ _ _)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hp)) (fun _ => le_rfl)
  intro x y hx
  simp only [cube_displacement h,neg_inj] at hx
  exact (liftSites h).injective hx

def stay (D R s : ℕ) [NeZero s] : Walk D R s Unit where
  move _ := ⟨fun _ => 0,fun _ => Nat.zero_le _,0,true⟩
  weight _ := 1
  nn _ := zero_le_one
  mass := by simp

theorem stay_kernel (e : Fin N ≃ Sites D L s) (R : ℕ) : (stay D R s).kernel e = 1 := by
  have h (k : Unit) (i : Fin N) : ((stay D R s).move k).route e i = i := by
    apply e.injective
    rw [Move.route_at,show ((stay D R s).move k).displacement L = 0 by
      simp [stay,Move.displacement,Move.base,Fin.ofNat_eq_cast]; rfl,add_zero]
  ext i j
  simp only [Walk.kernel,Matrix.of_apply,h,Fintype.sum_unique,Matrix.one_apply]
  rfl

theorem cube_model (D R s : ℕ) [NeZero R] [NeZero s] (hΔ : Δ < 1) :
    Model (cubeWalk D R s) (stay D R s) Δ (stiffness Δ) := by
  refine ⟨fun e h => cube_rows e h,?_⟩
  intro N L _ e _
  rw [stay_kernel]
  exact identity_mixer _ hΔ

theorem cube_system (e : Fin N ≃ Sites D L s) (h : R ≤ L) (hΔ : Δ < 1) :
    System D R s Δ (stiffness Δ) (profile ((cubeWalk D R s).kernel e) 1) := by
  have hx := System.lattice e h (cube_model D R s hΔ)
  rwa [stay_kernel] at hx

/-- A uniform choice among the 2D oriented nearest-neighbour steps.
Opposite steps may have the same endpoint on a small torus. -/
def neighbor (D R s : ℕ) [NeZero D] [NeZero R] [NeZero s] :
    Walk D R s (Fin D × Bool) where
  move a := ⟨fun j => if j = a.1 then 1 else 0,
    fun j => by split; exact NeZero.pos R; omega,0,a.2⟩
  weight _ := ((D:ℝ)*2)⁻¹
  nn _ := by positivity
  mass := by
    have := NeZero.pos D
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,mul_inv_cancel₀ (by positivity)]

variable [NeZero D]

theorem neighbor_symm (e : Fin N ≃ Sites D L s) :
    ((neighbor D R s).kernel e).IsSymm := by
  change ((neighbor D R s).kernel e).transpose = _
  rw [←Walk.reverse_kernel]
  ext i j
  simp only [Walk.kernel,Matrix.of_apply]
  let f : Equiv.Perm Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩
  exact Fintype.sum_equiv ((Equiv.refl (Fin D)).prodCongr f) _ _ fun _ => rfl

theorem neighbor_model (D R s : ℕ) [NeZero D] [NeZero R] [NeZero s] (hΔ : |Δ| < 1) :
    Model (cubeWalk D R s) (neighbor D R s) Δ (stiffness |Δ|) := by
  refine ⟨fun e h => cube_rows e h,?_⟩
  intro N L _ e _
  exact stochastic_mixer (neighbor_symm e) (Walk.nonneg _ e) (Walk.rows _ e) hΔ

def neighborBonds (e : Fin N ≃ Sites D L s) :=
  profile ((cubeWalk D 1 s).kernel e) ((neighbor D 1 s).kernel e)

theorem neighbor_system (e : Fin N ≃ Sites D L s) (hΔ : |Δ| < 1) :
    System D 1 s Δ (stiffness |Δ|) (neighborBonds e) :=
  System.lattice e (NeZero.pos L) (neighbor_model D 1 s hΔ)

end Cells
end Squeezing.Radius
