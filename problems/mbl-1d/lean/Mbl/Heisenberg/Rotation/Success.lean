module

public import Mbl.Heisenberg.Rotation.Screen
public import Mbl.Heisenberg.Trees.Certificate

/-!
# Success on all subintervals

The success conditions on a root are inherited by every subinterval.
They imply nonvanishing of each denominator and a bound for the sum
of the logarithmic losses of any expansion term. The local probability
estimate uses these conditions only at strictly shorter scales.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Mbl.Intervals Mbl.Probability.Front MeasureTheory Real

variable {b : Grid} {d : Data b} {F : Corrections b} {I J : Span}
  {W T K Q : ℝ} {q : ℕ} {ω : Sample} {A : Family b q}

/-- The cleared region includes the sites needed by preliminary secant comparisons. -/
def Data.clear (d : Data b) (I : Span) (ω : Sample) : Prop :=
  d.good (I.lo-2*R) (I.hi+2*R) ω

lemma Data.clear.mono (h : d.clear I ω) (hw : J.Within I) : d.clear J ω := by
  unfold Span.Within at hw
  exact fun k hk hl hr => h k hk (by omega) (by omega)

structure Success (A : Family b q) (d : Data b) (F : Corrections b) (K : ℝ)
    (I : Span) (ω : Sample) : Prop where
  clear : d.clear I ω
  passes : ∀ J, J.Valid b → J.Within I → ω ∉ A.failure d F K J

namespace Success

lemma mono (h : Success A d F K I ω) (hw : J.Within I) : Success A d F K J ω :=
  ⟨h.clear.mono hw,fun L hl hL => h.passes L hl (hL.trans hw)⟩

lemma nonzero (h : Success A d F K I ω) {g : Key b} (hg : g.Valid) (hw : g.span.Within I) :
    g.value d F ω ≠ 0 := Family.nonzero hg (h.passes g.span hg.interval hw)

/-- The logarithmic loss budget charged to one unit of tree weight. -/
def budget (q : ℕ) (K : ℝ) := (q:ℝ) * ((3+4*R) * tariff q K)

theorem cost {C : Certificate b q} (h : Success C.toFamily d F K I ω) (hk : 0 ≤ K)
    {X : Tree b} (hX : X.Valid) (hw : X.span.Within I) (s : Config b.volume) :
    X.cost (loss d F ω) s ≤ budget q K * X.weight := by
  have ht := tariff_nonneg q hk
  refine C.bound _ hX.span _ _ (by positivity) (loss_nonneg _ _ _) ?_ ?_ X hX rfl s
  · intro g hg hi
    exact Family.loss_single hk hg (h.passes _ hg.interval (hi.trans hw))
  intro J hJ hi l hl u hu
  have hh := Family.loss_sum (h.passes _ hJ (hi.trans hw)) hl
    ((C.toFamily.mem_lists).mpr (Or.inl hu))
  exact hh.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left ht (by norm_num [R])) (Nat.cast_nonneg _))

end Success

namespace Family

/-- Earlier tests at the same location. -/
def prior (A : Family b q) (d : Data b) (F : Corrections b) (K : ℝ) (I : Span) : Set Sample :=
  {ω | d.clear I ω} ∩ ⋂ J ∈ Span.shorter b I I.len, (A.failure d F K J)ᶜ

lemma prior_success (h : ω ∈ A.prior d F K I) (hi : J.Within I)
    (hl : J.len < I.len) : Success A d F K J ω := by
  refine ⟨Data.clear.mono h.1 hi,?_⟩
  intro L hv hw
  exact Set.mem_iInter₂.mp h.2 L
    (Span.mem_shorter.mpr ⟨hv,hw.length.trans_lt hl,hw.trans hi⟩)

lemma prior_measurable (hd : Prepared d W T K Q) (hf : F.Local) (hq : 3 ≤ q)
    (hI : I.Valid b) :
    MeasurableSet[localSpace field ((I.expand b (3*R)).sites b)] (A.prior d F K I) := by
  refine MeasurableSet.inter ?_ (Finset.measurableSet_biInter _ fun J hj => ?_)
  · have he : {ω | d.clear I ω} =
        ⋂ k ∈ b.cells.filter (fun k => I.lo-2*R ≤ k ∧ k ≤ I.hi+2*R), (d.fault k)ᶜ := by
      ext ω
      simp only [Data.clear,Data.good,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_compl_iff,
        mem_filter]
      exact ⟨fun h k hk => h k hk.1 hk.2.1 hk.2.2,fun h k hk hl hr => h k ⟨hk,hl,hr⟩⟩
    rw [he]
    refine Finset.measurableSet_biInter _ fun k hk => ?_
    obtain ⟨hk,hl,hr⟩ := mem_filter.mp hk
    have hs : b.around k R ⊆ (I.expand b (3*R)).sites b := by
      intro z hz
      obtain ⟨hv,hz₁,hz₂⟩ := b.mem_around.mp hz
      have hc := b.mem_cells.mp (b.cell_mem hv)
      exact Span.mem_sites.mpr ⟨hv,by simp only [Span.expand]; omega⟩
    exact localSpace_mono hs _ (hd.fault_local k hk).compl
  · obtain ⟨hv,_,hw⟩ := Span.mem_shorter.mp hj
    exact localSpace_mono ((hw.trans (hI.within_expand (3*R))).sites_subset b) _
      (failure_measurable hd hf hq hv).compl

/-- This condition on the diagonal corrections is deterministic. Its
proof can use the loss budget on the very interval being estimated. -/
def Regular (A : Family b q) (d : Data b) (F : Corrections b) (K : ℝ) : Prop :=
  ∀ J, J.Valid b → ∀ x y, Success A d F K J x → Success A d F K J y → d.same x y →
    F.Regular K J x y

theorem prior_bound (hd : Prepared d W T K Q) (hf : F.Local) (hq : 3 ≤ q)
    (hI : I.Valid b) (hr : A.Regular d F K) : Prior d F K I (A.prior d F K I) where
  measurable := localSpace_le field_le _ _ (prior_measurable hd hf hq hI)
  good _ hx := hx.1
  regular x hx y hy he J hJ hi hl :=
    hr J hJ x y (prior_success hx hi hl) (prior_success hy hi hl) he

end Family

end Mbl.Heisenberg.Rotation
