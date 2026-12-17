import Kpz.ThermalFlow.StackMean

/-!
# Spin commutators of the incoming endpoint

Adding one sweep conjugates the previous endpoint by a single local
gate. A commutator on a previous register passes through that gate,
while the new register contributes at most twice its commutator with
the gate times the norm of the previous endpoint.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.Rows.Finite
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian.Cells
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Kpz.ThermalFlow

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Turn Laurent

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Set (Mat α)} {T : Set (Mat γ)} {P : Obs d n}
    {U : Joint α d n} {W : Joint γ d n} {M L E : ℝ}


variable [NeZero d] [Nonempty α] [Nonempty γ] {B D : ℝ}

lemma entry_smooth {Y : Joint α d n} {Z : Joint γ d n}
    (hu : Uᴴ * U = 1) (h : Slow S E U)
    (hy : Slow S (E*B) Y) (hz : Slow T (2*D*E) Z) (hw : ‖Z‖ ≤ D)
    (hB : 0 ≤ B) (he : 0 ≤ E) :
    Slow (join S T) (2*(B+D)*E) (eA2 γ Y + (eA2 γ U)ᴴ * eB2 α Z * eA2 γ U) := by
  have hu' := left_unitary γ hu
  have hn := norm_unitary hu'
  rintro _ (⟨b,hb,rfl⟩|⟨b,hb,rfl⟩)
  · let F := auxHom (α × γ) (Cfg d n) (auxHom α γ b)
    have hf : ‖adM F (eA2 γ U)‖ ≤ E := (ad_left ..).trans (h b hb)
    have H := ad_sandwich (by rw [l2_opNorm_conjTranspose,hn]) hn
      ((unitary_ad F hu').trans hf) hf (eB2 α Z)
    rw [ad_eq_zero (commute_eB2 Z b).symm.eq,norm_zero,add_zero] at H
    rw [map_add]
    have h' := H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((norm_eB2 α _).trans hw) (by norm_num)) he)
    exact (norm_add_le ..).trans ((add_le_add ((ad_left ..).trans (hy b hb)) h').trans
      (by nlinarith [mul_nonneg hB he]))
  rw [map_add,ad_eq_zero (commute_eA2 Y b).symm.eq,zero_add]
  refine (ad_conj hu' (commute_eA2 U b).symm _).trans ?_
  exact ((ad_right ..).trans (hz b hb)).trans (by nlinarith [mul_nonneg hB he])

theorem stack_entry {η : Bond d} {R : Gate α d} (H : Train η R)
    (hu : Slow S E (R.Rg (endSite false n)))
    (hc : Slow S (E*H.B) (H.C n false))
    (he : 0 ≤ E) (p : ℕ) :
    Slow (tests S p) (2*((p:ℝ)*H.B)*E) ((H.stackTrain p).C n false) := by
  induction p with
  | zero => exact fun _ h => (Set.notMem_empty _ h).elim
  | succ p ih =>
    have hb := ((H.stackTrain p).local_term n false).bound
    rw [Train.stackTrain_cost] at hb
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ H.B]
    exact entry_smooth (R.Rg_unitary _).1 hu hc ih hb (H.local_term n false).nonneg he

end Kpz.ThermalFlow
