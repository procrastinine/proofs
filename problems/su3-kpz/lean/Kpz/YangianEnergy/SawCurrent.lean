import Kpz.YangianEnergy.SawSpin

/-!
# Exact boost of a local spin current

Jacobi's identity for a long arc gives the desired transformation at
one cut up to an observable supported at the opposite seam. Since the
difference also has support at the first cut and trace zero, the two
local expressions agree exactly.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

namespace Periodic

variable {d L : ℕ} [NeZero L]

omit [NeZero L] in
lemma current_jacobi {A B F G J K P Z R : ChainOp d L} {z : ℂ}
    (hb : -Complex.I • adM B F = G - z • R)
    (hf : Complex.I • adM F A = K - J)
    (hg : Complex.I • adM G A = Z - P) :
    P + Complex.I • adM B J =
      Z + Complex.I • (adM B K - adM F (Complex.I • adM B A) - z • adM R A) := by
  have h := congrArg (adM A) hb
  rw [map_smul, map_sub, map_smul, ad_skew A, ad_skew A G, ad_skew A R,
    ad_bracket, smul_neg, neg_smul, neg_neg, smul_sub, ← map_smul, hf,
    map_sub, ← map_smul, smul_neg] at h
  have he : adM G A = -(adM B K - adM B J) + adM F (Complex.I • adM B A) + z • adM R A := by
    linear_combination (norm := abel) h
  rw [he, smul_add, smul_add, smul_neg, smul_sub] at hg
  rw [smul_sub, smul_sub]
  linear_combination (norm := abel) hg

theorem cut_boost [NeZero d] {r : ℕ} (hL : 4 ≤ L) {h : Two d} {q : One d}
    {F G : Fin L → ChainOp d L} {R : ChainOp d L} {z : ℂ}
    (hh : Commute h (total q))
    (hf : ∀ i, Local i r (F i)) (hfc : ∀ i, Commute (F i) (charge q))
    (hg : ∀ i, Local i (r+1) (G i)) (hgc : ∀ i, Commute (G i) (charge q))
    (hr : Around 0 (2*r) R)
    (j : Fin L) (hj : Apart (4*r+8) j 0)
    (hb : -Complex.I • adM (saw hL h j) (∑ i, F i) = (∑ i, G i) - z • R) :
    Complex.I • adM (saw hL h j) (cutCurrent F q j) = -cutCurrent G q j := by
  let B := saw hL h j
  let J := cutCurrent F q
  let K := cutCurrent G q
  have hJ (i) : Around i r (J i) := cut_around hf hfc i
  have hK (i) : Around i (r+1) (K i) := cut_around hg hgc i
  have ha (i) : Around i (r+2) (adM B (J i)) := (hJ i).sum_ad (saw_local hL h j)
  have he := current_jacobi hb (arc_continuity hfc j) (arc_continuity hgc j)
  rw [saw_arc hL hh] at he
  have hm : Around 0 3 (ramp j (-1) • outgoing hL h q (-1)) := by
    rw [← cut_bond hL hh, ← zero_sub (1:Fin L)]
    exact ((cut_around (local_link hL h) (link_charge hL hh) (0-1)).next).smul _
  have hn : Around j (r+2) (K j + Complex.I • adM B (J j)) :=
    ((hK j).enlarge (by omega)).add ((ha j).smul _)
  have hs : Around 0 (2*r+4) (K j + Complex.I • adM B (J j)) := by
    unfold K B J
    rw [he, ← zero_sub (1:Fin L)]
    have hu := (hK (0-1)).next
    have hv := (ha (0-1)).next
    exact (hu.enlarge (by omega)).add
      ((((hv.enlarge (by omega)).sub ((hm.sum_ad hf).enlarge (by omega))).sub
        (((hr.arc_ad 0 j q).smul z).enlarge (by omega))).smul _)
  have hz : trace (K j + Complex.I • adM B (J j)) = 0 := by
    rw [trace_add, trace_cut, trace_smul, ad_apply, trace_sub, trace_mul_comm, sub_self,
      smul_zero, add_zero]
  exact eq_neg_of_add_eq_zero_right (hn.zero hs (hj.mono (by omega)) hz)

end Periodic

namespace RationalSquare

open Periodic

variable {N d L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows}

def currentAt (c : Flows) (v : Fin N → ℝ) (j : Fin L) :=
  cutCurrent (fun i => Q.flowDensity i c) (V.act v) j

theorem currentAt_around (c : Flows) (v : Fin N → ℝ) (j : Fin L) :
    Around j (width c) (Q.currentAt c v j) :=
  cut_around (Q.flow_local c) (fun i => Q.flowDensity_direction c i v) j

theorem saw_current (hL : 4 ≤ L) (hc : width c + 1 ≤ L) (v : Fin N → ℝ)
    (j : Fin L) (hj : Apart (4*width c+8) j 0) :
    Complex.I • adM (saw hL Q.h8 j) (Q.currentAt c v j) =
      -Q.currentAt (shift c) v j := by
  have he := Q.saw_flow hL hc j
  rw [Q.flow_density_sum, Q.flow_density_sum (shift c)] at he
  exact cut_boost hL (Q.invariant.act v)
    (Q.flow_local c) (fun i => Q.flowDensity_direction c i v)
    (fun i => (Q.flow_local (shift c) i).widen (width_shift c))
    (fun i => Q.flowDensity_direction (shift c) i v) (Q.seamFlux_around hL c) j hj he

end RationalSquare
end Kpz.Yangian
