module

public import Squeezing.GraphEnergyTorque

@[expose] public section

/-!
# A cubic identity for infinitesimal rotation

A same-axis quadratic observable has only frequencies zero and plus
or minus two under rotation about a coordinate axis. We express this
as an identity in the adjoint action so no spin eigenbasis is needed.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

open Conjecture
open Complex (I)

variable {N : ℕ} {D E F : Op N} {A : Single}

def Harmonic (D E : Op N) := ad D (ad D (ad D E)) = (4:ℂ) • ad D E

theorem Harmonic.fixed (h : ad D E = 0) : Harmonic D E := by
  rw [Harmonic,h,map_zero,map_zero]
  module

theorem Harmonic.add (h : Harmonic D E) (h' : Harmonic D F) : Harmonic D (E+F) := by
  rw [Harmonic,map_add,map_add,map_add,h,h',smul_add]

theorem Harmonic.scale (h : Harmonic D E) (z : ℂ) : Harmonic D (z • E) := by
  rw [Harmonic,map_smul,map_smul,map_smul,h,smul_comm]

theorem Harmonic.sum {ι : Type*} [Fintype ι] {f : ι → Op N}
    (h : ∀ i, Harmonic D (f i)) : Harmonic D (∑ i, f i) := by
  rw [Harmonic,map_sum,map_sum,map_sum,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => h i

theorem Harmonic.pair (he : ad D (ad D E) = E) (hf : ad D (ad D F) = F) :
    Harmonic D (E*F) := by
  simp only [Harmonic,ad_mul,map_add,he,hf]
  module

theorem Harmonic.component
    (h : ∀ i j, Harmonic D (site A i*site A j)) (T : Mat N) :
    Harmonic D (GraphEnergy.component A T) :=
  Harmonic.sum fun i => Harmonic.sum fun j => (h i j).scale (T i j:ℂ)

theorem harmonic_fixed (h : ∀ i, ad D (site A i) = 0) (T : Mat N) :
    Harmonic D (component A T) := by
  refine Harmonic.component (fun i j => .fixed ?_) T
  rw [ad_mul,h,h,zero_mul,mul_zero,zero_add]

theorem harmonic_rotating (h : ∀ i, ad D (ad D (site A i)) = site A i) (T : Mat N) :
    Harmonic D (component A T) :=
  Harmonic.component (fun i j => .pair (h i) (h j)) T

theorem opposite (h : ad D E = I • F) (g : ad D F = -(I • E)) :
    ad D (ad D E) = E ∧ ad D (ad D F) = F := by
  constructor
  · rw [h,map_smul,g,smul_neg,smul_smul,Complex.I_mul_I]; module
  rw [g,map_neg,map_smul,h,smul_smul,Complex.I_mul_I]; module

theorem harmonic_x (x y z : Mat N) : Harmonic (jx N) (V x y z) := by
  have hh (i : Fin N) := opposite (D:=jx N) (E:=site Y i) (F:=site Z i)
    (site_relations i).xy (site_relations i).xz
  exact ((harmonic_fixed (A:=X) (D:=jx N) (fun i => (site_relations i).xx) x).add
    (harmonic_rotating (A:=Y) (fun i => (hh i).1) y)).add
      (harmonic_rotating (A:=Z) (fun i => (hh i).2) z)

theorem harmonic_y (x y z : Mat N) : Harmonic (jy N) (V x y z) := by
  have hh (i : Fin N) := opposite (D:=jy N) (E:=site Z i) (F:=site X i)
    (site_relations i).yz (site_relations i).yx
  exact ((harmonic_rotating (A:=X) (D:=jy N) (fun i => (hh i).2) x).add
    (harmonic_fixed (A:=Y) (fun i => (site_relations i).yy) y)).add
      (harmonic_rotating (A:=Z) (fun i => (hh i).1) z)

theorem harmonic_z (x y z : Mat N) : Harmonic (jz N) (V x y z) := by
  have hh (i : Fin N) := opposite (D:=jz N) (E:=site X i) (F:=site Y i)
    (site_relations i).zx (site_relations i).zy
  exact ((harmonic_rotating (A:=X) (D:=jz N) (fun i => (hh i).1) x).add
    (harmonic_rotating (A:=Y) (fun i => (hh i).2) y)).add
      (harmonic_fixed (A:=Z) (fun i => (site_relations i).zz) z)

end Squeezing.GraphEnergy
