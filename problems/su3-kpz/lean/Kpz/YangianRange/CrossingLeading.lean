import Kpz.YangianRange.CrossingRow

/-!
# The leading error commutes with the auxiliary spin

For an invariant density with an ordered-spin difference, the
intertwining defect of its row commutator is itself an insertion
difference. The same is true after subtracting any symmetric
insertion. The trace projection and the one-spin pairing then
force the first nonzero coefficient to commute with the auxiliary
representation.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalTransport.Auxiliary Kpz.Setting
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Range.Crossing

open Periodic Block Row

variable {N d m n L o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

omit [NeZero d] in
lemma defect_commutator {D J H M X : register d m} {z : ℂ} (hd : Commute X D)
    (hh : Commute X H) (hm : defect z D J H M = 0) :
    defect z D J H (adM X M) = z • adM (adM J X) M := by
  have ht : adM X (H*M+M*H) = H * adM X M + adM X M * H := by
    rw [map_add,ad_mul,ad_mul,ad_eq_zero hh.eq,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
  have h := congrArg (adM X) hm
  rw [defect,map_add,map_smul,map_sub,ht,map_zero] at h
  rw [defect,ad_comm hd.symm.eq,ad_derivation J X,add_sub_assoc,smul_add,← add_assoc]
  exact by linear_combination (norm := abel) h

omit [NeZero d] in
lemma phys_source (V : Rep G (Fin d)) (A : Obs d m) (a : Fin N) :
    Commute (phys A) (source V m a) := (aux_site_comm _ _).symm

omit [NeZero d] in
lemma phys_edge {A : Obs d m} (ha : SpinInvariant V A) (a : Fin N) :
    Commute (phys A) (edge V m a) := by
  unfold edge twist
  exact Commute.sum_right _ _ _ fun b _ => Commute.sum_right _ _ _ fun c _ =>
    ((phys_source V A c).mul_right ((ha b).map (siteHom (Fin d) _))).smul_right _

variable {A : Obs d (m+1)} {R : Two d} {z : ℂ}

theorem variation_density (hz : z ≠ 0) (hr : Conserves V R) (he : relation V V.T z⁻¹ R)
    (ha : SpinInvariant V A) (a : Fin N) {B : Obs d m}
    (hb : adM A (ordered V (V.T a) (m+1)) = coboundary d m B) :
    variation V z a (adM (phys A) (run R (m+1))) =
      cut R ((-(z/2)) • adM (phys B) (run R m)) := by
  rw [variation,defect_commutator (phys_source V A a) (phys_edge ha a)
    (variation_run hz hr he (m+1) a),ad_skew (current _ _ _),current,map_smul,
    phys_ad,hb,← neg_smul,ad_smul_left,shift_commutator,smul_smul,map_smul]
  rw [show z * -(1/2 : ℂ) = -(z/2) by ring]

omit [NeZero d] in
lemma var_smul (V : Rep G (Fin d)) (a : Fin N) (z c : ℂ) (X : register d m) :
    variation V z a (c • X) = c • variation V z a X := by
  simp only [variation,defect,map_smul,mul_smul_comm,smul_mul_assoc,
    ← smul_add,← smul_sub,smul_comm z c]

omit [NeZero d] in
lemma var_regular (V : Rep G (Fin d)) (a : Fin N) {Y : ℂ → register d m}
    (hy : AnalyticAt ℂ Y 0) : AnalyticAt ℂ (fun z => variation V z a (Y z)) 0 := by
  exact (regular_ad (ι:=Fin d × Cfg d m) analyticAt_const hy).fun_add
    (analyticAt_id.fun_smul ((regular_ad (ι:=Fin d × Cfg d m) analyticAt_const hy).fun_sub
      ((analyticAt_const.fun_mul hy).fun_add (hy.fun_mul analyticAt_const))))

omit [NeZero d] in
lemma probe_source (V : Rep G (Fin d)) (a b : Fin N) (X : register d m) :
    spinProbe (V.T b) (adM (source V m a) X) = adM (V.T a) (spinProbe (V.T b) X) := by
  have h : adM (source V m a) (phys (sumSpin (V.T b) m) * X) =
      phys (sumSpin (V.T b) m) * adM (source V m a) X := by
    rw [ad_mul,ad_eq_zero (phys_source V _ _).symm.eq,Matrix.zero_mul,zero_add]
  rw [probe_apply,← h,probe_apply,source,aux_mean]

end Kpz.Yangian.Range.Crossing
