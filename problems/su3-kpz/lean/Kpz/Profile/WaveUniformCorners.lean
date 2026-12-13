import Kpz.Profile.WaveUniformCrossing
import Kpz.Profile.WaveUniformRational

/-!
# The two cuts across a finite rectangle

Write P Q for the product in the first order and R S for the
reordered one. The relative matrix is R⁻¹P = S Q⁻¹. Its derivative
therefore compares one incoming family with the *other* outgoing
family. The two input sums alone would have zero covariance.
-/

noncomputable section

open Matrix Set Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {ι : Type} {n : ℕ} {R : ℝ} {s : ι → RowLabel}

def IsLine (P : Plane (Fin n)) : Prop := ∃ v : Ray n, vᴴ * v = 1 ∧ P.val = v * vᴴ

def Argument.opposite (z : Argument R) : Argument R where
  value w := -z.value w
  slope := -z.slope
  measurable := z.measurable.neg
  regular := z.regular.neg
  zero := by simp [z.zero]
  derivative := by simpa using! z.derivative.neg
  diameter t ht := by simp [z.diameter t ht]

lemma IsLine.patch_add {P : Plane (Fin n)} (h : IsLine P) (z w : ℂ) :
    patch P.val z * patch P.val w = patch P.val (z+w) := by
  obtain ⟨v,hv,he⟩ := h
  rw [he]
  exact site_add hv _ _

def rail (hs : ∀ i, Small R (s i)) (L : List ι) (p : ι → Plane (Fin n)) (w : ℂ) :=
  (L.map fun i => patch (p i).val ((Argument.rational R (s i) (hs i)).value w)).prod

def back (hs : ∀ i, Small R (s i)) (L : List ι) (p : ι → Plane (Fin n)) (w : ℂ) :=
  (L.reverse.map fun i => patch (p i).val (-(Argument.rational R (s i) (hs i)).value w)).prod

def spin (s : ι → RowLabel) (p : ι → Plane (Fin n)) (i : ι) :=
  ((s i).r:ℂ) • ((p i).val - (n:ℂ)⁻¹ • (1 : SquareMatrix n))

def current (s : ι → RowLabel) (L : List ι) (p : ι → Plane (Fin n)) := (L.map (spin s p)).sum

variable (hs : ∀ i, Small R (s i)) (L : List ι) (p : ι → Plane (Fin n)) (w : ℂ)

lemma back_cons (i : ι) : back hs (i::L) p w =
    back hs L p w * patch (p i).val (-(Argument.rational R (s i) (hs i)).value w) := by
  simp [back]

lemma rail_inverse (hp : ∀ i, IsLine (p i)) : back hs L p w * rail hs L p w = 1 := by
  induction L with
  | nil => simp [back,rail]
  | cons i L ih =>
    rw [back_cons]
    change _ * (patch _ _ * rail hs L p w) = _
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (patch _ _),(hp i).patch_add,neg_add_cancel,
      show patch (p i).val 0 = 1 by simp [patch],Matrix.one_mul,ih]

lemma rail_append (M : List ι) :
    rail hs (L ++ M) p w = rail hs L p w * rail hs M p w := by simp [rail]

lemma rail_origin : rail hs L p 0 = 1 := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change patch _ _ * rail hs L p 0 = _
    rw [(Argument.rational R (s i) (hs i)).zero,ih]
    simp [patch]

lemma rail_scalar (hw : ‖w‖ ≤ 1) (hn : (R:ℂ)*w ≠ 0) :
    rail hs L p w = (L.map fun i => prefactor n (hs i) w).prod •
      product s L p (((R:ℂ)*w)⁻¹) := by
  induction L with
  | nil => simp [rail]
  | cons i L ih =>
    change patch _ _ * rail hs L p w = _
    rw [ih,patch_factor _ (hs i) hw hn,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rfl

lemma rail_reorder {M : List ι} {T : (ι → Plane (Fin n)) → ι → Plane (Fin n)}
    (hT : Reorders s L M T) (hr : 0 < R) (hw : ‖w‖ ≤ 1) :
    rail hs M (T p) w = rail hs L p w := by
  by_cases he : w = 0
  · rw [he,rail_origin,rail_origin]
  have hn := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') he
  rw [rail_scalar _ _ _ w hw hn,rail_scalar _ _ _ w hw hn,hT.factors,
    (hT.perm.map (fun i => prefactor n (hs i) w)).prod_eq]

lemma rail_analytic (hn : 0 < n) (hp : ∀ i, IsLine (p i)) :
    Holomorphic (rail hs L p) (current s L p) R := by
  induction L with
  | nil =>
    exact ⟨fun i j => contDiffOn_const,rfl,
      fun i j => by simpa [current] using! (hasDerivAt_const (0:ℂ) ((1 : SquareMatrix n) i j)),
      fun _ _ => det_one,fun _ _ => by simp [rail]⟩
  | cons i L ih =>
    obtain ⟨v,hv,he⟩ := hp i
    have h : Holomorphic
        (fun w => patch (p i).val ((Argument.rational R (s i) (hs i)).value w)) (spin s p i) R := by
      rw [spin,he]
      exact site_analytic hn (Argument.rational R (s i) (hs i)) hv
    exact h.mul ih

lemma back_analytic (hn : 0 < n) (hp : ∀ i, IsLine (p i)) :
    Holomorphic (back hs L p) (-current s L p) R := by
  induction L with
  | nil =>
    rw [show current s [] p = 0 from rfl,neg_zero]
    exact ⟨fun i j => contDiffOn_const,rfl,
      fun i j => by simpa using! (hasDerivAt_const (0:ℂ) ((1 : SquareMatrix n) i j)),
      fun _ _ => det_one,fun _ _ => by simp [back]⟩
  | cons i L ih =>
    obtain ⟨v,hv,he⟩ := hp i
    have h : Holomorphic
        (fun w => patch (p i).val (-(Argument.rational R (s i) (hs i)).value w)) (-spin s p i) R := by
      rw [spin,he,← neg_smul,← Complex.ofReal_neg]
      exact site_analytic hn (Argument.rational R (s i) (hs i)).opposite hv
    rw [show back hs (i::L) p = _ from funext (back_cons hs L p · i)]
    change Holomorphic _ (-(spin s p i + current s L p)) R
    rw [neg_add_rev]
    exact ih.mul h

def relative (hs : ∀ i, Small R (s i)) (L M : List ι)
    (T : (ι → Plane (Fin n)) → ι → Plane (Fin n)) (p : ι → Plane (Fin n)) (w : ℂ) :=
  back hs M (T p) w * rail hs L p w

def difference (s : ι → RowLabel) (L M : List ι)
    (T : (ι → Plane (Fin n)) → ι → Plane (Fin n)) (p : ι → Plane (Fin n)) :=
  current s L p - current s M (T p)

variable {L} {M : List ι} {T : (ι → Plane (Fin n)) → ι → Plane (Fin n)}

theorem relative_equal (hT : Reorders s (L ++ M) (M ++ L) T)
    (hp : ∀ i, IsLine (p i)) (hq : ∀ i, IsLine (T p i))
    (hr : 0 < R) (hw : ‖w‖ ≤ 1) :
    relative hs L M T p w = rail hs L (T p) w * back hs M p w := by
  have h := rail_reorder hs _ p w hT hr hw
  rw [rail_append,rail_append] at h
  have hg := congrArg (fun A => back hs M (T p) w * A * back hs M p w) h
  rw [← Matrix.mul_assoc,rail_inverse _ _ _ _ hq,Matrix.one_mul,
    Matrix.mul_assoc (back hs M (T p) w),Matrix.mul_assoc,
    mul_eq_one_comm.mp (rail_inverse hs M p w hp),Matrix.mul_one] at hg
  exact hg.symm

theorem relative_analytic (hn : 0 < n) (hp : ∀ i, IsLine (p i))
    (hq : ∀ i, IsLine (T p i)) :
    Holomorphic (relative hs L M T p) (difference s L M T p) R := by
  rw [difference,sub_eq_neg_add]
  exact (back_analytic hs M (T p) hn hq).mul (rail_analytic hs L p hn hp)


include hs in
theorem difference_equal (hT : Reorders s (L ++ M) (M ++ L) T)
    (hp : ∀ i, IsLine (p i)) (hq : ∀ i, IsLine (T p i)) (hr : 0 < R) (hn : 0 < n) :
    difference s L M T p = current s L (T p) - current s M p := by
  have hl := relative_analytic (L := L) (M := M) (T := T) hs p hn hp hq
  have hm := (rail_analytic hs L (T p) hn hq).mul (back_analytic hs M p hn hp)
  ext i j : 1
  apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'))
  rw [sub_eq_add_neg (current s L (T p))]
  change (((Complex.I*R) • difference s L M T p) i j) = (((Complex.I*R) • (current s L (T p) + -current s M p)) i j)
  apply HasDerivAt.unique (hl.derivative i j)
  apply (hm.derivative i j).congr_of_eventuallyEq
  filter_upwards [Metric.closedBall_mem_nhds (0:ℂ) zero_lt_one] with z hz
  rw [relative_equal hs p z hT hp hq hr (by simpa only [Metric.mem_closedBall,dist_zero_right] using hz)]

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
