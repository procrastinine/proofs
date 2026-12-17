import Kpz.YangianRange.DistantBessel
import Kpz.YangianRange.DistantRange

/-!
# A local test by separated pairs

One probe is fixed at a prescribed distance from an endpoint. A
second probe ranges through the interior. The Hamiltonian need
only be a translation sum up to two fixed endpoint corrections.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v : Fin N → ℝ}
variable {X : Obs d n} {Y : One d} {k : ℕ} {z : ℂ}

def separatedPair (V : Rep G (Fin d)) (q : One d) (F X Y : Obs d L) : ℂ :=
  ∑ a, (ntr (X * adM F (sumSpin (adM (V.T a) q) L)) * ntr (Y * sumSpin (V.T a) L) +
        ntr (X * sumSpin (adM (V.T a) q) L) * ntr (Y * adM F (sumSpin (V.T a) L)))

theorem PairTest.left (ht : PairTest V F v) (he : Ends (fun L => F L - interval A L))
    (hx : ntr X = 0) (hy : ntr Y = 0) (o : ℕ)
    (h : ∀ᶠ L in atTop, ∀ i : Fin L, k ≤ i.val → i.val+k < L →
      separatedPair V (V.act v) (F L) (padL d 0 L o n X) (loc i Y) = z) : z = 0 := by
  obtain ⟨r,hr⟩ := he.reach
  let p := o+n+r
  have hz : -Complex.I * z = 0 := by
    refine repeated_zero (D:=fun L => adM (F L) (ordered V (V.act v) L))
      (X:=fun L => padL d 0 L o n X) (p:=p+r+k) (r:=k) ht hy (ms_nonneg X) ?_
    filter_upwards [hr,h,eventually_ge_atTop p] with L hF hL hp
    have hfit : o+n ≤ L := by unfold p at hp; omega
    refine ⟨ms_pad hfit _,Or.inl ((pad_before _).weaken (by unfold p; omega)),?_⟩
    intro i hi hi'
    have hafter := (loc_after i Y).weaken (q:=p+r) (by omega)
    rw [distant_trace hp ((pad_before X).weaken (by unfold p; omega))
      (hafter.weaken (by omega)) ((ntr_pad hfit X).trans hx) ((ntr_loc i Y).trans hy)
      (hF.before (pad_before X)) (hF.after hafter)]
    exact congrArg (-Complex.I * ·) (hL i (by omega) hi')
  exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

theorem PairTest.right (ht : PairTest V F v) (he : Ends (fun L => F L - interval A L))
    (hx : ntr X = 0) (hy : ntr Y = 0)
    (h : ∀ᶠ L in atTop, ∀ i : Fin L, k ≤ i.val → i.val+k < L →
      separatedPair V (V.act v) (F L) (loc i Y) (padL d 0 L (L-n) n X) = z) : z = 0 := by
  obtain ⟨r,hr⟩ := he.reach
  have hz : -Complex.I * z = 0 := by
    refine repeated_zero (D:=fun L => adM (F L) (ordered V (V.act v) L))
      (X:=fun L => padL d 0 L (L-n) n X) (p:=k) (r:=n+r+r+k) ht hy (ms_nonneg X) ?_
    filter_upwards [hr,h,eventually_ge_atTop (n+r)] with L hF hL hp
    have hfit : L-n+n ≤ L := by omega
    refine ⟨ms_pad hfit _,Or.inr ((pad_after _).weaken (by omega)),?_⟩
    intro i hi hi'
    let p := i.val+1+r
    have hafter := (pad_after (o:=L-n) (n:=L) X).weaken (q:=p+r) (by unfold p; omega)
    have hbefore := (loc_before i Y).weaken (q:=p) (by unfold p; omega)
    rw [(commute_separate hbefore (hafter.weaken (by omega))).symm.eq,
      distant_trace (show p ≤ L by unfold p; omega) hbefore (hafter.weaken (by omega))
        ((ntr_loc i Y).trans hy) ((ntr_pad hfit X).trans hx)
        (hF.before (loc_before i Y)) (hF.after hafter)]
    exact congrArg (-Complex.I * ·) (hL i hi (by omega))
  exact (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

end Kpz.Yangian.Range
