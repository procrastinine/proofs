import Kpz.Headline.TraceTwin
import Kpz.Headline.TraceNeighbour

/-!
# Products of independent measurements

When the two laws describe the same samples, one can test their
discrepancy after inserting an independent spatial translation. The
cost of the resulting test is controlled by the sum of the two budgets.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}


namespace Correlation

open Kpz.Profile.Cut.JointRows


variable {f a w : Ω → ℂ} {g b z : ℝ × Y → ℂ} {ε H H' R N δ K L : ℝ}

def Dual (X : Type*) [MeasurableSpace X] [Nonempty X]
    (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ) (J : JointRows hS q Q κ)
    (f : Ω → ℂ) (g : ℝ × Y → ℂ) (N δ R : ℝ) : Prop :=
  ∃ (u : SignedLaw X) (A P T : Ω → ℝ) (V : ℝ × Y → X → ℂ)
    (h : Measurement u F A P T), u.Realization J V N (N^δ) R ∧
    h.mean = f ∧ pull N (u.mean V) = g

omit [NeZero (d-1)] [IsMarkovKernel κ] in
lemma Dual.both (ha : Dual X F J f g N δ R) (hb : Dual X F J a b N δ K) :
    Dual (Bool × X) F J (f*a) (g*b) N δ (R+K) := by
  obtain ⟨u,A,P,T,V,h,hv,rfl,rfl⟩ := ha
  obtain ⟨v,B,U,S,W,k,hw,rfl,rfl⟩ := hb
  refine ⟨u.both v,_,_,_,_,h.both k,hv.both hw,h.mean_both k,?_⟩
  rw [hv.mean_both hw]
  rfl

omit [NeZero (d-1)] in
lemma Dual.matched [SFinite D.ν] (ha : Dual X F J f g N δ R) (hi : Isometry D F Q)
    (hr : 1 ≤ R) (ht : TestScale N δ) (hb : LawBudget Q H) :
    Match D.ν (lattice κ N) f g (listBudget R H N δ) := by
  obtain ⟨u,A,P,T,V,h,hv,rfl,rfl⟩ := ha
  exact Correlation.matched hi h hv hr ht hb

omit [NeZero (d-1)] in
lemma Dual.probes [SFinite D.ν] (ha : Dual X F J f g N δ R) (hi : Isometry D F Q)
    (hr : 1 ≤ R) (ht : TestScale N δ) (hb : LawBudget Q H)
    (hf : total D.ν f ≤ L) (hg : total (lattice κ N) g ≤ L) :
    Probe D.ν f L ∧ Probe (lattice κ N) g L := by
  have hm := ha.matched hi hr ht hb
  obtain ⟨u,A,P,T,V,h,hv,rfl,rfl⟩ := ha
  exact ⟨⟨h.mean_measurable,h.mean_bound,hm.left,hf⟩,
    ⟨pull_measurable (quantum_measurable hv.measurable) _,fun p =>
      meanProduct_bound _ _ hv.unit _,hm.right,hg⟩⟩

lemma listBudget_monotone (hR : 1 ≤ R) (h : R ≤ K) (hH : 1 ≤ H) (hn : 1 ≤ N) (δ : ℝ) :
    listBudget R H N δ ≤ listBudget K H N δ := by
  have := moment18_nonneg
  unfold listBudget
  gcongr

omit [NeZero (d-1)] in
lemma Dual.transfer [SFinite D.ν] (ha : Dual X F J a b N δ R) (hf : Dual X F J f g N δ K)
    (hi : Isometry D F Q) (hr : 1 ≤ R) (hk : 1 ≤ K) (ht : TestScale N δ)
    (hb : LawBudget Q H) (hH : 1 ≤ H) (he : listBudget (R+K) H N δ ≤ ε)
    (hf' : Probe D.ν f L) (hg' : Probe (lattice κ N) g L)
    (hw : Close D.ν a w H') (hz : Close (lattice κ N) b z H') :
    Integrable (value f w) D.ν ∧ Integrable (value g z) (lattice κ N) ∧
    |(∫ y, value f w y ∂D.ν)-(∫ y, value g z y ∂lattice κ N)| ≤ 2*(ε+H'*√(2*L)) := by
  have h₁ := ha.matched hi hr ht hb
  have h₂ := (ha.both hf).matched hi (by linarith) ht hb
  exact Match.transfer hf' hg'
    (h₁.mono ((listBudget_monotone hr (by linarith : R ≤ R+K) hH ht.scale δ).trans he))
    (h₂.mono he) hw hz

variable {C : Cutoff} {B u v s x t : ℝ}
  {hb : UniformBounds C d B} {G : Ω → Fin (d-1) → ℝ × ℝ → ℂ}

def signal (C : Cutoff) (G : Ω → Fin (d-1) → ℝ × ℝ → ℂ)
    (e x t : ℝ) (y : Ω) :=
  Complex.exp (-chargeLoss C G e x t y + (reading C G e x t y : ℂ)*Complex.I)

lemma strip_mean (hf : Version D F G) (w : Cell.Window C d B s N) (x t : ℝ) :
    (strip hf.measurable hf.unit w x t).mean = signal C G s x t := by
  funext y
  rw [Measurement.mean,(strip hf.measurable hf.unit w x t).exponent]
  simp [signal]

lemma window_dual (hf : Version D F G) (h : J.VectorTheory hb H δ L)
    (hs : 4 < s) (hn : s^L ≤ N) (hv : 4 < v) (hv' : v ≤ 2*s) (x t : ℝ) :
    Dual (Cell.Mark d) G J (signal C G v⁻¹ x t)
      (pull N (J.windowMean hb (inv_pos.mpr (by linarith : 0 < v)) N x t))
      N δ (H*((1+|x|+|t|)*v)^6) := by
  have h' := h.scales _ hs _ hn
  have w := h'.window (inv_pos.mpr (by linarith : 0 < v)) (small_inv hv)
    (h.power.wide hs hn (by linarith) hv')
  have hr := J.realization w (zero_lt_one.trans_le h'.test.lower)
    h'.large (h.power.separated hs hn hv') x t
  rw [div_inv_eq_mul] at hr
  exact ⟨_,_,_,_,_,strip hf.measurable hf.unit w x t,hr,strip_mean hf w x t,rfl⟩

lemma paired_dual (hf : Version D F G) (h : J.VectorTheory hb H δ L)
    (hs : 4 < s) (hn : s^L ≤ N) (hu : 4 < u) (hv : u ≤ v) (hv' : v ≤ 2*s) (x t : ℝ) :
    Dual (Bool × Cell.Mark d) G J
      (signal C G u⁻¹ x t * signal C G v⁻¹ (-x) (-t))
      (pull N (J.windowMean hb (inv_pos.mpr (by linarith : 0 < u)) N x t *
        J.windowMean hb (inv_pos.mpr (by linarith : 0 < v)) N (-x) (-t)))
      N δ (pairSize H u v x t) := by
  have h₁ := window_dual hf h hs hn hu (hv.trans hv') x t
  have h₂ := window_dual hf h hs hn (hu.trans_le hv) hv' (-x) (-t)
  simp only [abs_neg] at h₂
  exact h₁.both h₂

set_option maxHeartbeats 750000 in
lemma paired_probes [SFinite D.ν] (hf : Version D F G) (hi : Isometry D G Q)
    (h : J.VectorTheory hb H δ L)
    (hu : 4 < u) (hn : u^L ≤ N) (hv : u ≤ v) (hv' : v ≤ 2*u)
    (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    Probe D.ν (signal C G u⁻¹ x t * signal C G v⁻¹ (-x) (-t)) (8*windowRemainder L H 3) ∧
    Probe (lattice κ N) (pull N
      (J.windowMean hb (inv_pos.mpr (by linarith : 0 < u)) N x t *
       J.windowMean hb (inv_pos.mpr (by linarith : 0 < v)) N (-x) (-t)))
      (8*windowRemainder L H 3) := by
  have h₁ := h.window hu hn le_rfl (by linarith)
  have h₂ := h.window hu hn hv hv'
  have hd := paired_dual hf h hu hn hu hv hv' x t
  have hs := h.scales _ hu _ hn
  have hr := pairSize_one h.one hu v x t
  have hw : 1+|x|+|t| ≤ 3*u^(1/32:ℝ) := by
    linarith [one_le_rpow (by linarith : 1 ≤ u) (by norm_num : (0:ℝ) ≤ 1/32)]
  have ha : 1 ≤ (3:ℝ) := by norm_num
  have hc := continuum_neighbour h hu hv hv' ha hw
  have hw' := remainder_positive h.power.growth h.one ha
  have hq := mul_le_of_le_one_right hw'.le
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ u) (by norm_num : -(1/3:ℝ) ≤ 0))
  have hd' : total D.ν (signal C G u⁻¹ x t * signal C G v⁻¹ (-x) (-t)) ≤
      7*windowRemainder L H 3 := by
    rw [← strip_mean hf h₁ x t,←strip_mean hf h₂ (-x) (-t),←Measurement.mean_both,
      (classical hi _).2]
    exact hc.trans (by linarith only [hq])
  refine hd.probes hi hr hs.test hs.budget (by linarith only [hd',hw']) ?_
  have hp := (abs_le.mp (hd.matched hi hr hs.test hs.budget).error).1
  have he := pair_budget hu hv hv' h.power.growth h.power.positive h.power.error h.one ha hn hw
  linarith only [hp,hd',he,hq]

lemma pairSize_ceiling (hh : 1 ≤ H) (hu : 4 < u) (hv : u ≤ v) (hv' : v ≤ s)
    (hx : |x| ≤ 1) (ht : |t| ≤ 1) :
    pairSize H u v x t ≤ 2*H*(3*s)^6 := by
  rw [pairSize,mul_assoc 2 H,two_mul]
  have hs : 0 < s := by linarith
  have hv₀ : 0 < v := by linarith
  have hu₀ : 0 < u := by linarith
  gcongr <;> linarith

omit [IsMarkovKernel κ] in
lemma four_budget (h : J.VectorTheory hb H δ L)
    (hu : 4 < u) (hv : u ≤ v) (hv' : v ≤ s) (hn : s^L ≤ N)
    (hx : |x| ≤ 1) (ht : |t| ≤ 1) {a : ℝ} (ha : |a| ≤ 1) :
    listBudget (pairSize H s s a 0 + pairSize H u v x t) H N δ ≤
      windowRemainder L H 5*s^(-(1/6:ℝ)) := by
  have hs : 4 < s := by linarith
  have hp : 1 ≤ (5:ℝ) := by norm_num
  have hs' : 1 ≤ s := by linarith
  have hx' : 1+|(4:ℝ)|+|(0:ℝ)| ≤ 5*s^(1/32:ℝ) := by
    norm_num
    linarith [one_le_rpow hs' (by norm_num : (0:ℝ) ≤ 1/32)]
  have hk := pair_budget hs le_rfl (by linarith) h.power.growth h.power.positive
    h.power.error h.one hp hn hx'
  refine le_trans (listBudget_monotone ?_ ?_ h.one (h.scales _ hs _ hn).test.scale _) (hk.trans ?_)
  · linarith only [pairSize_one h.one hs s a 0,pairSize_one h.one hu v x t]
  · refine le_trans (add_le_add (pairSize_ceiling h.one hs le_rfl le_rfl ha (by norm_num))
      (pairSize_ceiling h.one hu hv hv' hx ht)) ?_
    unfold pairSize
    norm_num
    have hz : 0 ≤ H*s^6 := by have := h.one; positivity
    linarith only [hz]
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hs' (by norm_num))
      (remainder_positive h.power.growth h.one hp).le

end Correlation
end Kpz.Headline.Static
