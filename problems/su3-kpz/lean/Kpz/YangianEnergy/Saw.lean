import Kpz.YangianEnergy.Around

/-!
# A periodic boost with a single seam

Use the integer coordinates of the sites and set the boost coefficient
to zero at a chosen cut j. The discrete gradient is one except at
site zero. Consequently the boost of any flow is its successor plus
a correction supported at the seam at site zero.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

open scoped Kronecker

namespace Periodic

variable {d L : ℕ} [NeZero L]

def ramp (j i : Fin L) : ℂ := (i.val : ℂ) - j.val

def saw (hL : 4 ≤ L) (h : Two d) (j : Fin L) : ChainOp d L :=
  ∑ i, ramp j i • link hL h i

lemma ramp_diff (j i : Fin L) :
    ramp j i - ramp j (i-1) = 1 - (if i = 0 then (L:ℂ) else 0) := by
  unfold ramp
  by_cases hi : i = 0
  · subst i
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
    simp only [Fin.val_zero, zero_sub, Fin.coe_neg_one, ↓reduceIte]
    push_cast
    ring
  · have hv : 1 ≤ i.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hi)
    rw [ite_eq_right hi, Fin.val_sub_one_of_ne_zero hi, Nat.cast_sub hv]
    push_cast
    ring

lemma saw_spin (hL : 4 ≤ L) {h : Two d} {q : One d} (hc : Commute h (total q)) (j : Fin L) :
    Commute (saw hL h j) (charge q) :=
  Commute.sum_left _ _ _ fun i _ => (link_charge hL hc i).smul_left _

lemma saw_local (hL : 4 ≤ L) (h : Two d) (j i : Fin L) :
    Local i 2 (ramp j i • link hL h i) :=
  fun X hx => (local_link hL h i X hx).smul_right _

lemma saw_action {r : ℕ} (hL : 4 ≤ L) {h : Two d} {X : ChainOp d L}
    {M : Fin L → ChainOp d L} (hb : Boost (link hL h) X M r) (j : Fin L) :
    adM (saw hL h j) X = (∑ i, M i) - (L:ℂ) • M 0 := by
  rw [saw, hb.weighted]
  simp only [ramp_diff, sub_smul, one_smul, sum_sub_distrib, ite_smul, zero_smul,
    sum_ite_eq', mem_univ, ↓reduceIte]

end Periodic

namespace RationalSquare

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) [NeZero d] [NeZero L] {c : Flows}

/-- The correction is a scalar multiple of one local flux. -/
def seamFlux (c : Flows) : ChainOp d L :=
  -Complex.I • Q.flowMotion (0 : Fin L) c

omit [NeZero d] in
theorem seamFlux_around (hL : 4 ≤ L) (c : Flows) :
    Around (0 : Fin L) (2 * width c) (Q.seamFlux c) := by
  intro i hi Z
  apply Commute.smul_right
  refine Commute.sum_right c.support (fun n => c n • Q.motion n (0:Fin L)) _ fun n hn => ?_
  have h : n+2 ≤ width c := width_le.mp le_rfl n hn
  have he := Q.motion_range hL (Z ⊗ₖ (1 : One d)) n (hi.mono (by omega))
  rw [link, pair_kron, loc_one, mul_one] at he
  exact he.smul_right _

theorem saw_flow (hL : 4 ≤ L) (hc : width c + 1 ≤ L) (j : Fin L) :
    -Complex.I • adM (saw hL Q.h8 j) (Q.flow L c) =
      Q.flow L (shift c) - (L:ℂ) • Q.seamFlux c := by
  rw [saw_action hL (Q.flow_boost hL hc), Q.flow_successor, seamFlux, smul_sub,
    smul_comm (-Complex.I) (L:ℂ)]

end RationalSquare
end Kpz.Yangian
