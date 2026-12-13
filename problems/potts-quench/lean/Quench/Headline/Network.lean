module

public import Quench.Headline.Energy
public import Quench.Network.Rings

/-!
# From the two lowest eigenvalues on any positive network to finite Potts rings
-/

@[expose] public section
noncomputable section

open Filter Topology Matrix Real

namespace Quench.Headline

open FK (Network links links_le)
open FK.Network.Fourier (isLevel finite_alphabet ring_connected)

variable {n m : ℕ}

theorem graph_eq (P : Network (Fin n) (Fin m)) (q : ℕ) :
    networkHamiltonian q P.ends P.exchange P.field = P.H (Fin q) := by
  have he (e) : (1 - equalBond q (P.ends e).1 (P.ends e).2) =
      - FK.spatial (Fin q) (P.ends e) := by
    ext a b
    by_cases h : a = b
    · subst b
      by_cases hj : a (P.ends e).1 = a (P.ends e).2 <;>
        simp [equalBond,FK.spatial,Potts.q,Potts.δ,hj]
    · simp [equalBond,FK.spatial,h]
  have ht (j : Fin n) : 1 - transverse q j = -FK.transverse (Fin q) j := by
    rw [transverse_eq,FK.transverse,neg_sub]
  simp only [networkHamiltonian,he,ht,Network.H,
    smul_neg,Finset.sum_neg_distrib,neg_add_rev]
  exact add_comm _ _

theorem graph_connected (P : Network (Fin n) (Fin m)) (hc : connected P.ends P.exchange) :
    P.Connected := by
  classical
  let r := links P.ends (Finset.univ.filter fun e => 0 < P.exchange e)
  have h : Relation.EqvGen.setoid (fun i j => ∃ e, 0 < P.exchange e ∧ P.ends e = (i,j)) ≤ r := by
    apply Setoid.eqvGen_le
    rintro i j ⟨e,he,hh⟩
    have hh' := links_le.mp (le_refl r) e (Finset.mem_filter.mpr ⟨Finset.mem_univ e,he⟩)
    rw [hh] at hh'
    exact hh'
  exact fun i j => h (hc i j)

theorem ring_levels (q n : ℕ) (hq : 2 ≤ q) (hn : 0 < n) :
    let A := periodicRing q n
    IsLeast {E | energyOf A E} (ringGround q n) ∧
      IsLeast {E | ringGround q n < E ∧ energyOf A E} (ringExcited q n) ∧
      Module.finrank ℂ (Module.End.eigenspace
        (A.map Complex.ofReal).toLin' (ringExcited q n:ℂ)) = q - 1 := by
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero q := ⟨by omega⟩
  obtain ⟨a,b,ha,hb,hd,_⟩ := finite_alphabet (ring_connected n) (fun _ => one_pos) q hq
  simp only [isLevel,FK.Network.uniform_H,← periodic_eq] at ha hb
  have ha' : ringGround q n = a := ha.csInf_eq
  have hb' : ringExcited q n = b := by rw [ringExcited,ha']; exact hb.csInf_eq
  dsimp only
  rw [ha',hb']
  refine ⟨ha,hb,?_⟩
  rw [periodic_eq,← FK.Network.uniform_H]
  exact hd

end Quench.Headline
end
