module

public import Quench.Network.Spectrum
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# All ring lengths, including one and two sites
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


theorem ring_connected (n : ℕ) : (uniform (finRotate n)).Connected := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n =>
    let p := uniform (finRotate (n+1))
    let r := links p.ends (univ.filter fun e => 0 < p.exchange e)
    have he (i : Fin (n+1)) : r i (finRotate (n+1) i) :=
      links_le.mp (le_refl r) i (mem_filter.mpr ⟨mem_univ i,one_pos⟩)
    have ha (i : Fin (n+1)) : r 0 i := by
      obtain ⟨k,hk⟩ := i
      induction k with
      | zero => exact r.refl _
      | succ k ih =>
        have hh := Nat.lt_of_succ_lt_succ hk
        exact r.trans (ih (Nat.lt_succ_of_lt hh)) ((finRotate_of_lt hh) ▸ he ⟨k,_⟩)
    intro i j
    exact r.trans (r.symm (ha i)) (ha j)

theorem finite_alphabet [Nonempty J] (hc : P.Connected) (hp : ∀ j, 0 < P.field j)
    (q : ℕ) (hq : 2 ≤ q) :
    ∃ a b : ℝ, IsLeast {e | isLevel P (Fin q) e} a ∧
      IsLeast {e | a < e ∧ isLevel P (Fin q) e} b ∧
      Module.finrank ℂ (Module.End.eigenspace
        ((P.H (Fin q)).map Complex.ofReal).toLin' (b:ℂ)) = q - 1 ∧
      ∀ (e : ℝ) (v : (J → Fin q) → ℂ), a < e → v ≠ 0 →
        (P.H (Fin q)).map Complex.ofReal *ᵥ v = (e : ℂ) • v →
        (∀ x c, v (fun i => x i+c) = v x) →
        Real.exp (b-e) ≤ 1-Slab.reset P (Fin q) := by
  cases q with
  | zero => omega
  | succ m =>
    obtain ⟨a,b,ha,hb,h,hs⟩ := full_matrix hc hp hq
    exact ⟨a,b,ha,hb,h,hs⟩

end Quench.FK.Network.Fourier
end
