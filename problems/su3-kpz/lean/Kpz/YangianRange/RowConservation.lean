import Kpz.YangianRange.RowGenerator
import Kpz.YangianRange.RowSupport

/-!
# From formal end variations to conservation in the bulk

Suppose a row admits variations at its two ends over a formal
extension. We apply the differentiated identity to a single spin and
test it against the adjoint of the local commutator itself. Enlarging
the end margins by the interaction range suffices, including the
additional test produced by differentiation.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Row

open Periodic Cells

variable {N d n L m k : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) [NeZero d]

abbrev full (L : ℕ) [NeZero L] := walk Q (0:Fin L) L

def hamiltonian (L : ℕ) : Obs d L := interval (toCfg Q.h8) L

omit [NeZero d] in
lemma phys_ad (X Y : Obs d L) : adM (phys X) (phys Y) = phys (adM X Y) := by
  simp only [phys, ad_apply, map_sub, map_mul]

omit [NeZero d] in
lemma jacobi {ι : Type} [Fintype ι] [DecidableEq ι] (X Y Z : Mat ι) :
    adM (adM X Y) Z = adM X (adM Y Z) - adM Y (adM X Z) := by
  simp only [ad_apply]
  noncomm_ring

lemma interior_deriv [NeZero L] {X : Obs d L} (hx : Interior 1 X) :
    adM (generator (full Q L)) (phys X) = phys (adM (hamiltonian Q L) X) := by
  cases L with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    have hh : Commute (phys X) (thA (0 : Fin (n+1)) Q.h8) :=
      commute_siteHom_thA (fun a b => hx.1 0 (by simp) a b) _
    rw [full, walk_generator, hamiltonian, ← phys_ad, ad_apply, ad_apply,
      add_mul, mul_add, hh.eq, add_sub_add_left_eq_sub]

lemma generator_comm [NeZero L] {F X : Obs d L} (hx : Interior 1 X)
    (hy : Interior 1 (adM F X)) :
    adM (adM (phys F) (generator (full Q L))) (phys X) =
    phys (adM (adM F (hamiltonian Q L)) X) := by
  rw [jacobi, jacobi F, interior_deriv Q hx, phys_ad F, phys_ad F,
      interior_deriv Q hy]
  simp only [phys, map_sub]

def Tested (k : ℕ) (F : Obs d L) [NeZero L] : Prop :=
  ∀ O B : Obs d L, Interior k O → Interior k B →
    ∀ u, Weak (full Q L u) (phys F) (phys O) (phys B)

theorem local_commutes [NeZero L] {F : Obs d L} {r : ℕ}
    (ht : Tested Q k F) (hf : LocalAction m r F) (i : Fin L)
    (hi : k+r+m+2 ≤ i.val) (hi' : i.val+(k+r+m+2) < L) (X : One d) :
    Commute (adM F (hamiltonian Q L)) (loc i X) := by
  let j := k+r
  let P := loc i X
  let O := loc (i+1) X
  let C := adM (adM F (hamiltonian Q L)) P
  have hp : Interior (j+1+1+m) P := Interior.local_spin i (by dsimp [j]; omega)
    (by dsimp [j]; omega) X
  have hq : Interior (j+1+m+1) P := hp.weaken (by omega)
  have hF := hf (j+1+1) (by dsimp [j]; omega) P hp
  have hc : Interior (j+1) C := by
    rw [show C = _ from jacobi F (hamiltonian Q L) P]
    exact (hf (j+1) (by dsimp [j]; omega) _ (hq.grow (toCfg Q.h8))).sub
      (hF.grow (toCfg Q.h8))
  have hi1 : i.val+1 < L := by omega
  have hi2 : (i+1).val = i.val+1 := by
    rw [show i+1 = ((i.val+1:ℕ):Fin L) by simp, Fin.val_natCast, Nat.mod_eq_of_lt hi1]
  have ho : Interior k O := Interior.local_spin _ (by omega) (by omega) X
  have hb := hc.adjoint
  have hw := ht O Cᴴ ho (hb.weaken (by dsimp [j]; omega))
  have hg := interior_deriv Q (hb.weaken (show 1 ≤ j+1 by omega))
  have hz : Weak (full Q L 0) (phys F) (phys O) (adM (generator (full Q L)) (phys Cᴴ)) := by
    rw [hg]
    exact ht O _ ho ((hb.grow (toCfg Q.h8)).weaken (by dsimp [j]; omega)) 0
  have ha := conservation (walk_smooth Q _ _) (walk_unit Q _ _) hw hz
  have hd : sweep (full Q L 0) (phys O) = phys P := position Q i hi1 X
  rw [hd, generator_comm Q (hp.weaken (by omega)) (hF.weaken (by omega))] at ha
  change trace (phys Cᴴ * phys C) = 0 at ha
  have hz' : C = 0 := by
    by_contra he
    have hu : phys C ≠ 0 := fun hl => he (siteHom_injective (α:=Fin d)
      (hl.trans (map_zero _).symm))
    have hn := re_ntr_conjTranspose_mul_self_pos (phys C) hu
    unfold phys at hn ha
    rw [conjTranspose_siteHom, ntr_eq_zero_of_trace _ ha, Complex.zero_re] at hn
    exact lt_irrefl _ hn
  exact sub_eq_zero.mp hz'

variable {F : ∀ L, Obs d L} {A : Obs d (m+1)}

/-- Only the interior test and its first variation at zero are used.
Having a splitting at the formal parameter gives them simultaneously. -/
def EndVariation (F : ∀ L, Obs d L) : Prop :=
  ∃ k, ∀ᶠ L in atTop, ∀ [NeZero L], ∀ O B : Obs d L,
    Interior k O → Interior k B → FormalSplit (full Q L) (phys (F L)) (phys O) (phys B)

theorem interior_hamiltonian (he : Ends (fun L => F L - interval A L))
    (hs : EndVariation Q F) : InteriorCommutes F (hamiltonian Q) := by
  obtain ⟨r,hr⟩ := action he
  obtain ⟨k,hk⟩ := hs
  refine ⟨k+r+m+2, ?_⟩
  filter_upwards [hr, hk, eventually_ge_atTop 1] with L hL ht h
  have : NeZero L := ⟨by omega⟩
  exact fun i hi hi' X => local_commutes Q
    (show Tested Q k (F L) from fun O B ho hb => (ht O B ho hb).weak) hL i hi hi' X

theorem interior_commutes (η : Bond d) (hη : η.h = toCfg Q.h8)
    (he : Ends (fun L => F L - interval A L)) (hs : EndVariation Q F) :
    InteriorCommutes F (η.HZ 0) := by
  obtain ⟨k,hk⟩ := interior_hamiltonian Q he hs
  refine ⟨k, ?_⟩
  filter_upwards [hk, eventually_ge_atTop 1] with L hL h
  cases L with
  | zero => omega
  | succ n =>
    rw [bond_interval, hη]
    exact hL

end Kpz.Yangian.Range.Row
