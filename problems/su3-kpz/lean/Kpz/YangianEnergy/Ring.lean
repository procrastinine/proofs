import Kpz.YangianEnergy.Symmetry

/-!
# Conserved energy current on a ring

For every rational square, all Hermitian invariant bonds that pass the
test have a conserved energy current. The proof applies more generally
to any bond satisfying the local Reshetikhin identity. It gives the
continuity equation for each current density as well as conservation
of their sum.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax
open Kpz.CurrentBound (tp)
open scoped Kronecker

namespace Kpz.Yangian

variable {d L N : ℕ} [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)} {h Y : Two d}

namespace Periodic

variable (hL : 4 ≤ L)

def link (h : Two d) (i : Fin L) : ChainOp d L := pair (next_ne hL i).symm h

lemma link_eq (h : Two d) {i j : Fin L} (e : i + 1 = j) (hij : i ≠ j) :
    link hL h i = pair hij h := by
  subst j
  rfl

def hamiltonian (h : Two d) : ChainOp d L := ∑ i, link hL h i

def energyCurrent (h : Two d) : ChainOp d L := ∑ i, Periodic.current (link hL h) i

lemma link_star (hh : hᴴ = h) (i : Fin L) : (link hL h i)ᴴ = link hL h i := by
  rw [link, pair_star, hh]

theorem energyCurrent_star (hh : hᴴ = h) : (energyCurrent hL h)ᴴ = energyCurrent hL h := by
  rw [energyCurrent, conjTranspose_sum]
  exact sum_congr rfl fun i _ => current_star (link_star hL hh) i

theorem energyCurrent_tp {U : One d} (hu : Commute h (U ⊗ₖ U)) :
    Commute (energyCurrent hL h) (tp U) :=
  Commute.sum_left _ _ _ fun i _ => current_comm (fun _ => pair_tp _ hu) i

theorem energyCurrent_charge {q : One d} (hq : Commute h (total q)) :
    Commute (energyCurrent hL h) (∑ i, loc i q) :=
  Commute.sum_left _ _ _ fun i _ => current_comm (fun _ => pair_charge _ hq) i

theorem energyCurrent_group (hi : Invariant V h) (γ : FreeGroup (Fin N → ℝ)) :
    Commute (energyCurrent hL h) (tp (V.grp γ)) :=
  energyCurrent_tp hL (hi.tensor_group γ)

theorem link_away (h : Two d) (i j : Fin L) (hm : j ≠ i - 1) (he : j ≠ i)
    (hp : j ≠ i + 1) : Commute (link hL h j) (link hL h i) := by
  exact pair_disjoint _ _ he hp (fun hz => hm (eq_sub_of_add_eq hz))
    (fun hz => he (add_right_cancel hz)) h h

end Periodic

open Periodic

theorem Reshetikhin.periodic (hr : Reshetikhin h Y) (hL : 4 ≤ L) :
    Identities (link hL h) (link hL Y) where
  away := link_away hL h
  difference i := by
    have he := local_difference hr (prev_ne hL i)
      (next_prev_ne hL i).symm (next_ne hL i).symm
    rw [link_eq hL h (sub_add_cancel i 1) (prev_ne hL i),
      link_eq hL Y (sub_add_cancel i 1) (prev_ne hL i)]
    exact he

theorem Reshetikhin.energy_ring (hr : Reshetikhin h Y) (hL : 4 ≤ L)
    (hh : hᴴ = h) (hi : Invariant V h) :
    (∀ i, (Periodic.current (link hL h) i)ᴴ = Periodic.current (link hL h) i) ∧
    Commute (hamiltonian hL h) (energyCurrent hL h) ∧
    ∀ γ, Commute (energyCurrent hL h) (tp (V.grp γ)) :=
  ⟨current_star (link_star hL hh), (hr.periodic hL).conserved hL, energyCurrent_group hL hi⟩

theorem RationalSquare.energy_ring [NeZero d] (Q : RationalSquare V) (hL : 4 ≤ L)
    {v : Fin N → ℝ} {σ : ℝ} (hv : v ≠ 0) (hi : Invariant V h) (hh : hᴴ = h)
    (ht : Test V h σ (V.act v)) :
    (∀ i, (Periodic.current (link hL h) i)ᴴ = Periodic.current (link hL h) i) ∧
    Commute (hamiltonian hL h) (energyCurrent hL h) ∧
    ∀ γ, Commute (energyCurrent hL h) (tp (V.grp γ)) :=
  (Q.reshetikhin_of_test hv hi hh ht).energy_ring hL hh hi

theorem TensorSquare.energy_ring [NeZero d] {n : ℕ} {S : TensorSquare V (Fin n)}
    {η : Fin n → ℝ} {κ : ℝ} (ha : S.graph.IsAcyclic) (hr : S.Rule η κ) (hL : 4 ≤ L) :
    (∀ i, (Periodic.current (link hL (S.bond η)) i)ᴴ = Periodic.current (link hL (S.bond η)) i) ∧
    Commute (hamiltonian hL (S.bond η)) (energyCurrent hL (S.bond η)) ∧
    ∀ γ, Commute (energyCurrent hL (S.bond η)) (tp (V.grp γ)) := by
  obtain ⟨_, hs⟩ := S.symmetric_root
  obtain ⟨_, _, _, he⟩ := S.reshetikhin ha hr hs
  exact he.energy_ring hL (S.bond_herm η) (S.bond_inv η)

end Kpz.Yangian
