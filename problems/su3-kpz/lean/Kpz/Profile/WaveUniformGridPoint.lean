import Kpz.Profile.WaveUniformVisit

/-!
# The common Hilbert space of the finite grid

All vertices are square integrable functions on the same space
of input lines and flags. Comparable vertices have a squared
distance given by a difference of variances. Incomparable
neighbours can be compared by the two edges of a single cell.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → ι → Line n} {U V : Ω → RotationGroup n}
  {L : List ι} {i : ι} {R : ℝ} {s : ι → RowLabel}

variable [IsProbabilityMeasure μ] (hs : ∀ i, Small R (s i))
  (hi : Function.Injective fun i => (s i).v) (w : ℂ) (j : Fin n)

namespace Draw

variable (h : Draw μ p U V)

include h in
lemma vertex_mem (A : List ι) : MemLp (fun x => vertex hs hi w j A (p x,U x)) 2 μ := by
  classical
  by_cases hd : A.Nodup
  · let T := Visit.path n hi hd
    have he := ((T.draw h).logCut_section hs w j A [] (by simpa)).1
    simp only [List.append_nil,logCut_nil,sub_zero,Function.comp_apply] at he
    simp only [vertex,dite_eq_left hd]
    exact he
  simp [vertex,hd]

def point (h : Draw μ p U V) (A : List ι) : Lp ℝ 2 μ :=
  (h.vertex_mem hs hi w j A).toLp (fun x => vertex hs hi w j A (p x,U x))

lemma point_sq (A B : List ι) :
    ‖h.point hs hi w j A - h.point hs hi w j B‖^2 =
      ∫ x, (vertex hs hi w j A (p x,U x) - vertex hs hi w j B (p x,U x))^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (h.point hs hi w j A) (h.point hs hi w j B),
    (h.vertex_mem hs hi w j A).coeFn_toLp,(h.vertex_mem hs hi w j B).coeFn_toLp] with x hx ha hb
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,hx,Pi.sub_apply]
  unfold point
  rw [ha,hb]

lemma point_perm {A B : List ι} (hr : 0 < R) (hw : ‖w‖ ≤ 1) (hd : A.Nodup)
    (hp : A.Perm B) : h.point hs hi w j A = h.point hs hi w j B := by
  have he := h.point_sq hs hi w j A B
  simp_rw [vertex_perm hs hi w j hr hw hd hp,sub_self] at he
  simpa only [zero_pow (by decide : 2 ≠ 0),integral_zero,pow_eq_zero_iff (by decide : 2 ≠ 0),
    norm_eq_zero,sub_eq_zero] using he

lemma comparable (hr : 0 < R) (hw : ‖w‖ ≤ 1) (A B : List ι) (hd : (A++B).Nodup) :
    ‖h.point hs hi w j (A++B) - h.point hs hi w j B‖^2 = logVariance hs w j A := by
  let T := Visit.path n hi hd
  rw [h.point_sq]
  refine Eq.trans ?_ ((T.draw h).logCut_section hs w j A B hd).2
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h₁ z := (T.order.factors (p x) z).symm
  have hu := vertex_read hs hi w j hr hw hd (p x,U x) (T.change (p x)) h₁
  have hv := vertex_read hs hi w j hr hw hd.of_append_right
    (p x,U x) (T.change (p x)) (T.product_start (p x))
  exact congrArg (· ^ 2) (congrArg₂ (· - ·) hu hv)

theorem across {A B : List ι} (hr : 0 < R) (hw : ‖w‖ ≤ 1) (hn : 1 < n)
    (D : Rectangle n s L A) (hd : ((L++A)++B).Nodup) (c : ℝ)
    {H : ℝ} (hL : moveSum hs w L / n ≤ H) (hA : moveSum hs w A / n ≤ H) :
    ‖h.point hs hi w j (L++B) - h.point hs hi w j (A++B)‖^2 ≤
      3*(pathCost hs w c n H L + pathCost hs w c n H A + c^2 * (((n:ℝ)-1)/n^2 *
        (duration n s L + duration n s A - 2*D.covariance))) := by
  let T := Visit.path n hi hd
  have hq : Separated s (L++A) := D.distinct.imp fun e h => e (hi h)
  have hb : B.Disjoint (L++A) :=
    fun i hx hy => (List.nodup_append.mp hd).2.2 i hy i hx rfl
  rw [h.point_sq]
  refine Eq.trans_le ?_ ((T.draw h).cell_gap hs w j c hn D hq hb hd.of_append_right hr hL hA).2
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact congrArg (· ^ 2) (vertex_across hs hi w j hr hw D hd T (p x,U x))

end Draw

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
