module

public import Quench.Network.Dual

/-!
# The Fourier transformation intertwines the two positive generators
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

variable [Fintype E] (P : Network J E)

theorem physical_entry (a k : X) :
    ((P.raw R).map Complex.ofReal * table J Q) a k =
      (fieldWeight P k : ℂ) * wave k a +
        (∑ e, (P.exchange e : ℂ) * (q R * (δ (a (P.ends e).1) (a (P.ends e).2) : ℂ))) *
          wave k a := by
  rw [Matrix.mul_apply,← field_wave]
  simp only [Matrix.map_apply,raw_apply,Complex.ofReal_add,add_mul,sum_add_distrib,table]
  refine congrArg (_ + ·) ?_
  rw [sum_eq_single a]
  · simp [δ_self,Complex.ofReal_sum,Complex.ofReal_mul]
  · intro b _ he
    simp [δ,Ne.symm he]
  simp

theorem dual_entry (a k : X) :
    (table J Q * (dual P Q).map Complex.ofReal) a k =
      (fieldWeight P k : ℂ) * wave k a +
        (∑ e, (P.exchange e : ℂ) * (q R * (δ (a (P.ends e).1) (a (P.ends e).2) : ℂ))) *
          wave k a := by
  rw [Matrix.mul_apply,← bond_wave]
  simp only [Matrix.map_apply,dual,Complex.ofReal_add,mul_add,sum_add_distrib,table]
  refine congrArg (· + _) ?_
  rw [sum_eq_single k]
  · simp [δ_self,mul_comm]
  · intro l _ he
    simp [δ,he]
  simp

theorem change_basis (Q : ℕ) [NeZero Q] :
    (P.raw (ZMod Q)).map Complex.ofReal * table J Q = table J Q * (dual P Q).map Complex.ofReal := by
  ext a k
  exact (physical_entry P a k).trans (dual_entry P a k).symm

theorem change_back (Q : ℕ) [NeZero Q] :
    table J Q * (P.raw (ZMod Q)).map Complex.ofReal = (dual P Q).map Complex.ofReal * table J Q := by
  have hd : (dual P Q)ᵀ = dual P Q := by ext i j;exact dual_symm P j i
  have h := congrArg Matrix.transpose (change_basis P Q)
  rwa [transpose_mul,transpose_mul,table_symm,← Matrix.transpose_map,← Matrix.transpose_map,
    raw_symm,hd] at h

end Quench.FK.Network.Fourier
end
