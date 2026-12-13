module

public import Quench.Network.SectorGround

/-!
# Energy eigenvectors and the cyclic charges of their Fourier coefficients
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Fourier

open scoped Classical
open Potts Matrix Filter Topology

variable {J E : Type*} {Q : ℕ} [NeZero Q] [Fintype J] [DecidableEq J]
local notation "R" => ZMod Q
local notation "X" => J → R

variable [Fintype E] {P : Network J E} {s : ZMod Q}

variable {e : ℝ} {v : (J → ZMod Q) → ℂ}

def Eigen (P : Network J E) (e : ℝ) (v : X → ℂ) : Prop :=
  (P.H R).map Complex.ofReal *ᵥ v = (e : ℂ) • v

def Charge (s : R) (v : X → ℂ) : Prop :=
  ∀ (a : X) (b : R), v (fun j => a j + b) = ZMod.stdAddChar (s*b) * v a

def coeff (v : X → ℂ) (s : R) (k : Sector J s) := (table J Q *ᵥ v) k.val

theorem Eigen.block_action (h : Eigen P e v) (s : R) :
    (block P s).map Complex.ofReal *ᵥ coeff v s = (↑(P.shift-e):ℂ) • coeff v s := by
  have he := congrArg (fun w => table J Q *ᵥ w) ((raw_iff P).mpr h)
  rw [mulVec_mulVec, change_back,← mulVec_mulVec,mulVec_smul] at he
  funext k
  exact (restrict_action P _ k).symm.trans (congrFun he k.val)

theorem synthesis {u : Sector J s → ℂ}
    (h : (block P s).map Complex.ofReal *ᵥ u = (↑(P.shift-e):ℂ) • u) :
    Eigen P e (table J Q *ᵥ extend u) := by
  refine (raw_iff P).mp ?_
  rw [mulVec_mulVec,change_basis,← mulVec_mulVec,extend_action,h,← mulVec_smul]
  refine congrArg _ ?_
  funext k
  by_cases hk : total k = s <;> simp [extend,hk]

theorem synthesis_charge (u : Sector J s → ℂ) :
    Charge s (table J Q *ᵥ extend u) := by
  intro a b
  rw [wave_expansion,wave_expansion,mul_sum]
  exact sum_congr rfl fun k _ => by rw [rotate,k.property,mul_assoc]

theorem Charge.zero (hc : Charge s v) {k : X} (hk : total k + s ≠ 0) :
    (table J Q *ᵥ v) k = 0 := by
  let τ := (Equiv.refl J).arrowCongr (Equiv.addRight (1:R))
  have hh : ZMod.stdAddChar (total k+s) * (table J Q *ᵥ v) k = 1 * (table J Q *ᵥ v) k := by
    rw [one_mul,mulVec,dotProduct,mul_sum]
    conv_rhs => rw [← Equiv.sum_comp τ]
    refine sum_congr rfl fun a _ => ?_
    rw [entry,entry]
    change _ = wave k (fun j => a j+1) * v (fun j => a j+1)
    rw [rotate,hc _ 1,AddChar.map_add_eq_mul,mul_one,mul_one]
    ring
  have hn : ZMod.stdAddChar (total k+s) ≠ 1 :=
    fun h => hk (ZMod.injective_stdAddChar (h.trans (ZMod.stdAddChar.map_zero_eq_one).symm))
  exact (mul_eq_mul_right_iff.mp hh).resolve_left hn

namespace Lowest

variable (F : Lowest P s)

def physical := table J Q *ᵥ extend F.vec

theorem physical_eigen : Eigen P F.energy F.physical := synthesis F.eigen_complex

theorem physical_charge : Charge s F.physical := synthesis_charge F.vec

theorem physical_zero [Nonempty J] : 0 < (F.physical 0).re := by
  let : Nonempty (Sector J s) := inhabited _
  rw [physical,wave_expansion,Complex.re_sum]
  exact sum_pos (fun k _ => by simpa [vec] using F.pos k) univ_nonempty

theorem physical_ne [Nonempty J] : F.physical ≠ 0 := fun h => by
  have hp := F.physical_zero
  simp [h] at hp

end Lowest

end Quench.FK.Network.Fourier
end
