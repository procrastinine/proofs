import Kpz.Profile.WaveSquareDominator
import Kpz.Profile.WaveSquareRedraw

/-!
# One moment bound for a triple of independent redraws
-/

noncomputable section

open MeasureTheory Filter Matrix Real
open scoped ENNReal Topology Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Disk Square.Disk.Table Square.Resampling

namespace Replacement

variable {n : ℕ} [NeZero n] {l L u y r t h : ℝ} {e : Bool}


omit [NeZero n] in
lemma Small.mono {p : Span n} {C X : Edge n} {A : Table n} {M T : ℝ}
    (h : Small e p C X A r L M) (hm : M ≤ T) : Small e p C X A r L T :=
  ⟨h.toFits,h.wide,h.large.trans hm,h.dimension.trans hm,h.coeff,h.upper,h.linear.trans hm,
    fun z hz => (h.error z hz).trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _)),
    fun z hz => (h.inverse z hz).trans hm,fun z hz => (h.square z hz).trans hm,
    fun z hz => (h.part z hz).trans hm⟩

structure Subdivision (L l : ℝ) where
  r : ℝ
  u : ℝ
  y : ℝ
  pos : 0 < r
  small : r ≤ 1/(2000*L)
  left : 0 ≤ u
  right : 0 ≤ y
  total : u+r^2+y=l

def commonLaw (n : ℕ) [NeZero n] (i : Subdivision L l) := bankLaw n i.u i.y l

instance (i : Subdivision L l) : IsProbabilityMeasure (commonLaw n i) := by
  unfold commonLaw; infer_instance

omit [NeZero n] in
def ensemble (e : Bool) (p : Draw n) := close e (plug e p)

omit [NeZero n] in
def admissible (e : Bool) (i : Subdivision L l) (p : Bank n) (M : ℝ) : Prop :=
  Small e p.2.2.2 (base i.r p).1 p.2.2.1 (ensemble e (base i.r p)) i.r L M ∧
    ∀ j, Small e p.2.2.2 (redo i.r j p).1 (fresh j p)
      (ensemble e (redo i.r j p)) i.r L M

theorem joint_window (n : ℕ) [NeZero n] (hL : 1 ≤ L) (hl : 0 ≤ l) (hl' : l ≤ L)
    (e : Bool) :
    ∃ M : Subdivision L l → Bank n → ℝ, Windowed (commonLaw n) M ∧
      ∀ i, ∀ᵐ p ∂commonLaw n i, admissible e i p (M i p) := by
  let μ := commonLaw n (L:=L) (l:=l)
  have g := dominator n hL hl hl' e (I:=Subdivision L l)
    Subdivision.pos Subdivision.small Subdivision.left Subdivision.right Subdivision.total μ
  have hb (i : Subdivision L l) : MeasurePreserving (fun p : Bank n => p.2.2.1)
      (μ i) (axisLaw n 1) :=
    measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)
  have hx (i : Subdivision L l) (j : Bool) :
      MeasurePreserving (fresh j) (μ i) (axisLaw n 1) :=
    measurePreserving_fst.comp (bank_link n i.pos i.u i.y l j)
  obtain ⟨M,hM,hm⟩ := g (fun i => base i.r) (fun _ p => p.2.2.1)
    (fun i => bank_base n i.pos _ _ _) hb (fun _ _ => rfl)
  have hg (j : Bool) := g (fun i => redo i.r j) (fun _ => fresh j)
    (fun i => bank_redo n i.pos _ _ _ j) (fun i => hx i j) (fun _ _ => rfl)
  obtain ⟨T,hT,ht⟩ := hg false
  obtain ⟨U,hU,hu⟩ := hg true
  refine ⟨_,(hM.add hT).add hU,fun i => ?_⟩
  filter_upwards [hm i,ht i,hu i] with p h₁ h₂ h₃
  have a := h₁.pos
  have b := h₂.pos
  have c := h₃.pos
  refine ⟨h₁.mono (by linarith),fun j => ?_⟩
  cases j
  · exact h₂.mono (by linarith)
  exact h₃.mono (by linarith)

theorem window_error {M : Subdivision L l → Bank n → ℝ} (h : Windowed (commonLaw n) M) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i,
      Integrable (fun p => (2*(M i p)^23)^2) (commonLaw n i) ∧
        (∫ p, (2*(M i p)^23)^2 ∂commonLaw n i) ≤ c := by
  obtain ⟨c,hc⟩ := h.bound 46
  have he (x : ℝ) : (2 * x^23)^2 = 4*‖x‖^46 := by
    rw [Real.norm_eq_abs,Even.pow_abs (by decide : Even 46)]
    ring
  refine ⟨4*|c|,by positivity,fun i => ?_⟩
  simp_rw [he]
  refine ⟨((h.moments i).powers 46).const_mul _,?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((hc i).trans (le_abs_self _)) (by norm_num)

end Replacement

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
