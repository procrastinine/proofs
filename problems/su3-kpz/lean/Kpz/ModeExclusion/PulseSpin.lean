import Kpz.ModeExclusion.PulseScale
import Kpz.Profile.LimitShift
import Kpz.Profile.LimitStacking
import Kpz.Profile.WaveUnitary

/-!
# Spin cuts for signed products

The spin cut of a product is the transferred charge of its ordered
rows. It is also determined by the gradient of a single-site observable,
because the centred Hilbert space has no translation-fixed vectors.
In particular, two commuting products have the same cut in either order.
-/
noncomputable section

open Matrix Finset Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.LaxFamily
open scoped InnerProductSpace

namespace Kpz.ModeExclusion.Quantum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {T U : Hs d →L[ℂ] Hs d} {A B : Fin n → Hs d}

theorem Regular.identity : Regular (1 : Hs d →L[ℂ] Hs d) := by
  refine ⟨(unitary _).one_mem,fun _ hx => hx,?_⟩
  rw [star_one]
  exact fun _ hx => hx

theorem Regular.act_id (x : TraceSpace d) :
    (Regular.identity (d := d)).act x = x := by
  ext1 z
  rw [act_apply]
  congr 1
  exact Subtype.ext (show star (1 : Hs d →L[ℂ] Hs d) z.val = z.val by rw [star_one]; rfl)

theorem Regular.mul (ht : Regular T) (hu : Regular U) : Regular (T*U) := by
  refine ⟨(unitary _).mul_mem ht.unit hu.unit,fun _ hx => ht.forwards _ (hu.forwards _ hx),?_⟩
  rw [star_mul]
  exact fun _ hx => hu.backwards _ (ht.backwards _ hx)

theorem Regular.act_mul (ht : Regular T) (hu : Regular U) (x : TraceSpace d) :
    (ht.mul hu).act x = ht.act (hu.act x) := by
  ext1 z
  rw [act_apply,act_apply,act_apply]
  congr 1
  exact Subtype.ext (show star (T*U) z.val = star U (star T z.val) by rw [star_mul]; rfl)

/-- A row acts on observables and transfers each physical spin through the cut. -/
structure SpinRow (S : Kpz.LaxFamily.Setting n d) (T : Hs d →L[ℂ] Hs d)
    (A : Fin n → Hs d) : Prop where
  regular : Regular T
  multiplicative : regular.Multiplicative
  shifts : ShComm T
  centered : ∀ i, A i ∈ H0
  preserves : ∀ x ∈ H0, T x ∈ H0
  gradient : ∀ i, qv (S.V.T i) 0 - T (qv (S.V.T i) 0) = A i - Sh (-1) (A i)

namespace SpinRow

theorem identity (S : Kpz.LaxFamily.Setting n d) : SpinRow S 1 0 := by
  refine ⟨Regular.identity,fun x y => Regular.act_id _,fun _ _ => rfl,
    fun _ => Submodule.zero_mem _,fun _ hx => hx,fun i => ?_⟩
  simp

theorem compose (ht : SpinRow S T A) (hu : SpinRow S U B) :
    SpinRow S (T*U) (fun i => T (B i) + A i) := by
  refine ⟨ht.regular.mul hu.regular,?_,?_,fun i => H0.add_mem
    (ht.preserves _ (hu.centered i)) (ht.centered i),
    fun _ hx => ht.preserves _ (hu.preserves _ hx),?_⟩
  · intro x y
    rw [Regular.act_mul ht.regular hu.regular, hu.multiplicative x y, ht.multiplicative]
    rfl
  · intro k x
    change T (U (Sh k x)) = _
    rw [hu.shifts,ht.shifts]
    rfl
  · intro i
    have he := congrArg T (hu.gradient i)
    rw [map_sub,map_sub,ht.shifts] at he
    change _ - T (U _) = _
    rw [map_add,show qv (S.V.T i) 0 - T (U (qv (S.V.T i) 0)) =
      (qv (S.V.T i) 0 - T (qv (S.V.T i) 0)) +
        (T (qv (S.V.T i) 0) - T (U (qv (S.V.T i) 0))) by abel,ht.gradient,he]
    abel

theorem unique (h : SpinRow S T A) (h' : SpinRow S T B) : A = B := by
  funext i
  have he := (h.gradient i).symm.trans (h'.gradient i)
  apply sub_eq_zero.mp
  apply centered_fixed (H0.sub_mem (h.centered i) (h'.centered i))
  rw [map_sub]
  exact (sub_eq_sub_iff_sub_eq_sub.mp he).symm

theorem plane (ht : SpinRow S T A) (hu : SpinRow S U B)
    (hc : Commute T U) (i : Fin n) : U (A i) - A i = T (B i) - B i := by
  have h := hu.compose ht
  rw [←hc.eq] at h
  have e := congrFun (h.unique (ht.compose hu)) i
  exact sub_eq_sub_iff_add_eq_add.mpr e

theorem reverse (h : SpinRow S T A) (hp : ∀ x ∈ H0, star T x ∈ H0) :
    SpinRow S (star T) (fun i => -(star T (A i))) := by
  have hs : ShComm (star T) := by
    intro k x
    rw [← h.regular.right_inv x]
    rw [← h.shifts,h.regular.left_inv,h.regular.left_inv]
  refine ⟨h.regular.flip,h.multiplicative.flip,hs,
    fun i => H0.neg_mem (hp _ (h.centered i)),hp,?_⟩
  intro i
  have he := congrArg (fun z => (star T) z) (h.gradient i)
  rw [map_sub,map_sub,h.regular.left_inv,hs] at he
  rw [map_neg,neg_sub_neg,← neg_sub,he,neg_sub]

end SpinRow

end Kpz.ModeExclusion.Quantum
