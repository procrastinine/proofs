import Kpz.ThermalFlow.FiniteTransport

/-!
# Independence of the zero of energy

The conservation test uses commutators and hence ignores scalars.
Subtracting the trace per translate gives the centered density used
for the hierarchy expansion. The measured periodic chain can still
be taken with the original energy at every temperature.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.ThermalCurrent Kpz.ThermalTransport
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block Periodic RootConstruction

variable {N d m L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v : Fin N → ℝ}


lemma Represents.center_test (ha : Represents V A F) :
    PairTest V (interval (traceFree A)) v ↔ PairTest V F v := by
  rw [(Represents.self (traceFree_spin ha.spin)).test_local,ha.test_local,
    traceFree,ad_apply,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,sub_sub_sub_cancel_right,ad_apply]

lemma periodicSum_traceFree [NeZero L] (hL : m+1 ≤ L) :
    periodicSum L (traceFree A) = periodicSum L A - ((L:ℂ) * ntr A) • 1 := by
  rw [traceFree,map_sub,map_smul]
  have e : periodicSum L (1 : Obs d (m+1)) = (L:ℂ) • (1 : Obs d L) := by
    rw [periodicSum_apply]
    simp only [Kpz.Experiment.pad_identity (by omega : 0+(m+1) ≤ L) 0,map_one,
      sum_const,card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  rw [e,smul_smul,mul_comm]

lemma periodicPair_traceFree (hL : m+1 ≤ L) (q : One d) (β t : ℝ) (x : ℤ) :
    periodicPair (traceFree A) q q β t x L = periodicPair A q q β t x L := by
  have hn : L ≠ 0 := by omega
  let _ : NeZero L := ⟨hn⟩
  simp only [periodicPair,dite_eq_left hn,periodicSum_traceFree hL,sitePair_offset]

theorem SiteTransport.of_traceFree {Q : RationalSquare V} {c : Flows} {n : ℕ} [NeZero n]
    {hc : width c + 1 ≤ n} {q : One d} {β : ℝ} {X : Spectrum} {Y : Correlation}
    (H : SiteTransport (traceFree A) q Q hc v β X Y) : SiteTransport A q Q hc v β X Y := by
  refine { H with periodic := ?_ }
  intro b hb t x
  refine (H.periodic b hb t x).congr' ?_
  filter_upwards [eventually_ge_atTop (m+1)] with L hL
  rw [periodicPair_traceFree (hL.trans (Nat.le_mul_of_pos_left _ (by omega : 0 < b)))]

/-- Bulk nontriviality is required only after removing the trace, so
a sum of constants and boundary terms is excluded. All observables
use the original density `A`. -/
theorem Represents.full_transport (ha : Represents V A F) (hh : Aᴴ = A)
    (hv : V.act v ≠ 0) (hp : PairTest V F v) (hn : ¬ Ends (interval (traceFree A))) :
    ∃ (t : ℝ) (ht : 0 < t) (Q : RationalSquare (Rescale.representation V ht.ne')) (c : Flows),
      c ≠ 0 ∧ width c ≤ m+1 ∧
      Ends (fun L => interval (traceFree A) L - combination (Density Q) L c) ∧
      (Q.thermalZeros c).Subsingleton ∧ (0 ∈ Q.thermalZeros c ↔ c 0 = 0) ∧
      ∀ w : Fin N → ℝ, V.act w ≠ 0 → ∀ {n : ℕ} [NeZero n] (hc : width c + 1 ≤ n) (β : ℝ),
        ∃ (X : Spectrum) (Y : Correlation),
          SiteTransport A (V.act w) Q hc (t⁻¹ • w) β X Y ∧
          (β ∉ Q.thermalZeros c → Laws X Y) := by
  obtain ⟨t,ht,Q,c,h0,hw,he,hs,hz,H⟩ := (Represents.self (traceFree_spin ha.spin)).transport
    (traceFree_herm hh) (traceFree_trace A) hv (ha.center_test.mpr hp) hn
  refine ⟨t,ht,Q,c,h0,hw,he,hs,hz,?_⟩
  intro w hw' n _ hc β
  obtain ⟨X,Y,hx,hl⟩ := H w hw' hc β
  exact ⟨X,Y,hx.of_traceFree,hl⟩

end Kpz.Yangian.Range
