import Kpz.YangianRange.CrossingFactors

/-!
# Contraction of a row against a second row in reverse order

For opposite gates the two rows cancel. At shifted parameters,
their auxiliary trace with an arbitrary test is a scalar. Both
facts follow by removing one site at a time.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

def back (R : Two d) (m : ℕ) : register d m := monodromy (fun _ => R) (List.finRange m)

omit [NeZero d] in
lemma back_zero (R : Two d) : back R 0 = 1 := by simp [back,monodromy]

omit [NeZero d] in
lemma back_one (d m : ℕ) : back (d:=d) 1 m = 1 := by simp [back,monodromy]

lemma back_first (R : Two d) (m : ℕ) :
    back R (m+1) = thA 0 R * pad (m+1) 1 (back R m) := by
  rw [back,back,pad_product _ _ Fin.succ (by omega) (fun i => by simp [add_comm]),
    List.finRange_succ,monodromy_cons]

lemma back_last (R : Two d) (m : ℕ) :
    back R (m+1) = pad (m+1) 0 (back R m) * thA (Fin.last m) R := by
  rw [back,back,pad_product _ _ Fin.castSucc (by omega) (fun i => by simp),
    List.finRange_succ_last,monodromy_append]
  simp [monodromy]

omit [NeZero d] in
lemma back_sym {R : Two d} (hr : Conserves V R) (m : ℕ) : Symmetric V (back R m) := by
  intro a
  unfold back monodromy
  apply Commute.list_prod_right
  intro X hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact joint_commutes (hr a).symm i

lemma regular_back {R : ℂ → Two d} (hr : AnalyticAt ℂ R 0) (m : ℕ) :
    AnalyticAt ℂ (fun z => back (R z) m) 0 := by
  induction m with
  | zero => simpa only [back_zero] using (analyticAt_const (𝕜:=ℂ) (E:=ℂ) (x:=0)
      (v:=(1 : register d 0)))
  | succ m ih =>
    simp only [back_last]
    exact (regular_pad ih (m+1) 0).fun_mul (regular_vertex hr (Fin.last m))

variable {R W : Two d}

lemma run_back (h : R * W = 1) (m : ℕ) : run R m * back W m = 1 := by
  induction m with
  | zero => rw [run_zero,back_zero,one_mul]
  | succ m ih =>
    rw [run_first,back_first,← mul_assoc,mul_assoc (pad _ _ _) (thA _ _),← map_mul (thA _),h,
      map_one,mul_one,← pad_mul _ _ (by omega),ih,pad_one]

lemma back_run (h : W * R = 1) (m : ℕ) : back W m * run R m = 1 := by
  induction m with
  | zero => rw [run_zero,back_zero,one_mul]
  | succ m ih =>
    rw [run_last,back_last,← mul_assoc,mul_assoc (pad _ _ _) (thA _ _),← map_mul (thA _),h,
      map_one,mul_one,← pad_mul _ _ (by omega),ih,pad_one]

lemma row_contract {c : ℂ} (h : ∀ U, channel R W U = (ntr U * c) • 1)
    (m : ℕ) (U : One d) :
    channel (run R m) (back W m) U = (ntr U * c^m) • 1 := by
  induction m with
  | zero => rw [run_zero,back_zero,unit_channel,pow_zero,mul_one]
  | succ m ih =>
    rw [run_last,back_last,channel_last h,ih,prefixPad,map_smul,padL_one,smul_smul,
      pow_succ,← mul_assoc (ntr U),mul_comm c]

end Kpz.Yangian.Range.Crossing
