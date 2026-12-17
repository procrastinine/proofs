import Kpz.YangianRange.CanonicalTrace

/-!
# The balance equation from the interval criterion

Insert a canonical test matrix in the interior and move a basis
spin through the remaining interval on its right. The repeated
coefficient is the trace pairing of the test matrix with the
one-density balance equation. Its residual is also canonical, so
we may use its own adjoint as the test matrix.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A X : Obs d (m+1)} {q : One d} {k : ℕ} {U W : Obs d k} {H : Obs d L}

def residual (V : Rep G (Fin d)) (A : Obs d (m+1)) (q : One d) (b : Fin N) : Obs d (m+1) :=
  (V.cT:ℂ) • adM A (sumSpin (adM (V.T b) q) (m+1)) +
    ∑ a, ntr (loc 0 (V.T b) * adM A (sumSpin (V.T a) (m+1))) •
      loc 0 (adM (V.T a) q)

lemma Canonical.residual_zero (ha : Canonical A) (V : Rep G (Fin d)) (q : One d)
    (b : Fin N) : Canonical (residual V A q b) := by
  have hg (a : Fin N) : (siteMU (0:Fin (m+1))).ptr (loc 0 (adM (V.T a) q)) = 0 := by
    apply Canonical.loc_zero
    rw [ad_apply,ntr_sub,ntr_mul_comm,sub_self]
  have hh := ha.spin (adM (V.T b) q)
  unfold Canonical at hh ⊢
  simp only [residual,MU.ptr_add,MU.ptr_smul,MU.ptr_sum,hg,hh,smul_zero,
    Finset.sum_const_zero,add_zero]

lemma trace_loc_spin {Y : One d} (hy : ntr Y = 0) (i : Fin L) (q : One d) :
    ntr (loc i Y * sumSpin q L) = ntr (Y*q) := by
  have h := (Canonical.loc_zero hy 0).probe_spin (o:=i.val) (L:=L) (by omega) q
  rw [padL_loc (by omega) 0 _ i rfl,loc_mul_loc,ntr_loc] at h
  exact h

lemma Canonical.read_residual (ha : Canonical A) (hx : Canonical X)
    (he : H - interval A L = padL d 0 L 0 k U + padL d 0 L (L-k) k W)
    (hl : k ≤ o) (hr : o+k+m < L) (i : Fin L) (hi : k ≤ i.val) (hi' : i.val+k+m < L)
    (b : Fin N) : separatedPair V q H (padL d 0 L o (m+1) X) (loc i (V.T b)) =
      ntr (X * residual V A q b) := by
  have hb (Y : One d) : ntr (loc i (V.T b) * adM H (sumSpin Y L)) =
      ntr (loc 0 (V.T b) * adM A (sumSpin Y (m+1))) := by
    have h := (Canonical.loc_zero (V.ntr_T b) m).probe_ad ha he hi hi' Y
    rw [padL_loc (by omega) 0 _ i rfl] at h
    exact h
  simp only [separatedPair,hx.probe_ad ha he hl hr,hx.probe_spin (show o+m < L by omega),
    trace_loc_spin (V.ntr_T b),V.trace_orth,hb,residual,Matrix.mul_add,mul_smul_comm,
    Finset.mul_sum,ntr_add,ntr_smul,ntr_sum,Finset.sum_add_distrib,
    mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
  exact congrArg₂ (· + ·) (mul_comm _ _) (sum_congr rfl fun _ _ => mul_comm _ _)

theorem PairTest.balance {F : ∀ L, Obs d L} {v : Fin N → ℝ} (ht : PairTest V F v)
    (he : Ends (fun L => F L - interval A L)) (ha : Canonical A) :
    Balance V A (V.act v) := by
  obtain ⟨k,U,W,h⟩ := he
  intro b
  let X := residual V A (V.act v) b
  change X = 0
  have hx := (ha.residual_zero V (V.act v) b).star
  have hz : ntr (Xᴴ * X) = 0 := by
    refine ht.left (k:=k+m) ⟨k,U,W,h⟩ hx.trace (V.ntr_T b) k ?_
    filter_upwards [h,eventually_ge_atTop (2*k+m+1)] with L hL hs i hi hi'
    exact ha.read_residual hx hL le_rfl (by omega) i (by omega) (by omega) b
  exact ms_eq_zero.mp (by rw [ms,hz]; rfl)

end Kpz.Yangian.Range
