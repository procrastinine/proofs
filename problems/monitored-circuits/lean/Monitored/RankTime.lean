module

public import Monitored.Ports
public import Monitored.Survival
public import Monitored.Reference
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# First rank loss to one for exact budgets of two-site Haar gates
-/

@[expose] public section
noncomputable section

open Finset Real

namespace Monitored.Row

namespace Cylinder

open MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator

variable {n k m t : ℕ} {z : Tape} {D : Type*} [Fintype D] [DecidableEq D]

abbrev localHaar (n : ℕ) (D : Type*) [Fintype D] [DecidableEq D] (z : Tape) :=
  haarGates (physical D n (program n z))

abbrev localEncoded (n : ℕ) (D : Type*) [Fintype D] [DecidableEq D] (z : Tape) :=
  haarEncoded (Basis n D) (physical D n (program n z))

def mixedEvent (z : Tape) (g : Gates (physical D n (program n z))) (r : Pins n D) :=
  let M := (pins (program n z) r).kraus (entries _ g)
  flag (1 < (M * M.conjTranspose).rank)

def refEvent (B : Matrix (Basis n D) (Fin 2) ℂ) (z : Tape)
    (g : Gates (physical D n (program n z)) × Gate (Basis n D)) (r : Pins n D) :=
  let M := (pins (program n z) r).encoded B (encodedEntries _ _ g)
  flag (1 < (reference M).rank)

theorem mixed_event (hn : 2 ≤ n) (hz : ∀ r ∈ z, Allowed n k m r) (d : D)
    (hd : 2 ≤ Fintype.card D) :
    ∀ᵐ g ∂localHaar n D z, ∀ r : Pins n D, mixedEvent z g r = crossing n (rows z) := by
  have H := Wiring.Record.mixed_input_all_ae (I := Basis n D) (O := Basis n D)
    (G := graph n (program n z)) (ι := physical D n (program n z))
    (μ := localHaar n D z) d Measure.AbsolutelyContinuous.rfl
  filter_upwards [H] with g hg r
  have h := hg (pins (program n z) r)
  dsimp only [mixedEvent, crossing] at h ⊢
  rw [h, ← width_positive hn hz]
  congr 1
  apply propext
  constructor
  · contrapose!
    intro he
    rw [Nat.eq_zero_of_le_zero he,pow_zero]
  · intro he
    exact hd.trans (Nat.le_self_pow he.ne' _)

theorem qubit_event (hn : 2 ≤ n) (hz : ∀ r ∈ z, Allowed n k m r) (d : D)
    (hd : 2 ≤ Fintype.card D) {B : Matrix (Basis n D) (Fin 2) ℂ}
    (hB : B.conjTranspose * B = 1) :
    ∀ᵐ g ∂localEncoded n D z, ∀ r : Pins n D, refEvent B z g r = crossing n (rows z) := by
  have H := Wiring.Record.qubit_all_ae (O := Basis n D) (G := graph n (program n z))
    (ι := physical D n (program n z)) (μ := localEncoded n D z) d hd B hB
    Measure.AbsolutelyContinuous.rfl
  filter_upwards [H] with g hg r
  have h := (hg (pins (program n z) r)).2
  dsimp only [refEvent, crossing] at h ⊢
  rw [h, ← width_positive hn hz]
  split <;> rename_i he <;> simp [he,Nat.pos_iff_ne_zero]

instance (n : ℕ) (D : Type*) : MeasurableSpace (Pins n D) := ⊤

abbrev Readout (n : ℕ) (D : Type*) [DecidableEq D] [Fintype D] :=
  ∀ z : Tape, Gates (physical D n (program n z)) → ProbabilityMeasure (Pins n D)

abbrev EncodedReadout (n : ℕ) (D : Type*) [DecidableEq D] [Fintype D] :=
  ∀ z : Tape, Gates (physical D n (program n z)) × Gate (Basis n D) →
    ProbabilityMeasure (Pins n D)

def rankSurvival (R : Readout n D) (k m t : ℕ) :=
  sample n k m t fun z =>
    ∫ g, (∫ r, mixedEvent z g r ∂(R z g).toMeasure) ∂localHaar n D z

def qubitSurvival (B : Matrix (Basis n D) (Fin 2) ℂ) (R : EncodedReadout n D) (k m t : ℕ) :=
  sample n k m t fun z =>
    ∫ g, (∫ r, refEvent B z g r ∂(R z g).toMeasure) ∂localEncoded n D z

theorem sample_eq {f g : Tape → ℝ}
    (h : ∀ z, z.length = t → (∀ r ∈ z, Allowed n k m r) → f z = g z) :
    sample n k m t f = sample n k m t g :=
  le_antisymm (sample_mono fun z ht hz => (h z ht hz).le)
    (sample_mono fun z ht hz => (h z ht hz).ge)

theorem average {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] (R : X → ProbabilityMeasure Y)
    {f : X → Y → ℝ} {c : ℝ} (h : ∀ᵐ x ∂μ, ∀ y, f x y = c) :
    (∫ x, (∫ y, f x y ∂(R x).toMeasure) ∂μ) = c := by
  have he : (fun x => ∫ y, f x y ∂(R x).toMeasure) =ᵐ[μ] fun _ => c := by
    filter_upwards [h] with x hx
    simp [hx]
  rw [integral_congr_ae he]; simp

/-- Pin values can be sampled after the gates, with any law including
the Born law on consistent outcomes. -/
theorem rank_law (hn : 2 ≤ n) (hd : 2 ≤ Fintype.card D) (R : Readout n D) (k m : ℕ) :
    rankSurvival R k m = survival n k m := by
  obtain ⟨d⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card D)
  funext t
  rw [rankSurvival, survival, rows_exact (by omega : 0 < n)]
  exact sample_eq fun z _ hz => average (R z) (mixed_event hn hz d hd)

theorem qubit_law (hn : 2 ≤ n) (hd : 2 ≤ Fintype.card D)
    {B : Matrix (Basis n D) (Fin 2) ℂ} (hB : B.conjTranspose * B = 1)
    (R : EncodedReadout n D) (k m : ℕ) :
    qubitSurvival B R k m = survival n k m := by
  obtain ⟨d⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card D)
  funext t
  rw [qubitSurvival, survival, rows_exact (by omega : 0 < n)]
  exact sample_eq fun z _ hz => average (R z) (qubit_event hn hz d hd hB)

/-- Control at one time implies two-sided control of every fixed
quantile, including the short-time end. -/
structure LinearSurvival (n : ℕ) (c : ℝ) (s : ℕ → ℝ) : Prop where
  positive (t : ℕ) : 0 ≤ s t
  monotone : Antitone s
  summable : Summable s
  lower : n*c ≤ ∑' t, s t
  upper : ∑' t, s t ≤ n/c
  short (b : ℕ) : c ≤ s (n/b) ^ b
  long (b : ℕ) : s (n*b) ≤ (1-c)^b

theorem at_one_scale (hn : 0 < n) (hm : m ≤ n) {c : ℝ} (hc : 0 < c)
    (hl : c ≤ survival n k m n) (hu : survival n k m n ≤ 1-c) :
    LinearSurvival n c (survival n k m) := by
  obtain ⟨hs,h₁,h₂⟩ := mean_bounds hn hm hc hl hu
  exact ⟨fun t => (between hn hm k t).1,decreasing hn hm k,hs,h₁,h₂,
    fun b => hl.trans ((decreasing hn hm k (Nat.div_mul_le_self n b)).trans
      (by_blocks hn hm k (n/b) b)),
    fun b => (by_blocks hn hm k n b).trans
      (pow_le_pow_left₀ (between hn hm k n).1 hu _)⟩

theorem LinearSurvival.quantiles {c ε : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ b : ℕ, 1 ≤ b ∧ ∀ n s, LinearSurvival n c s →
      1-ε < s (n/b) ∧ s (n*b) < ε := by
  obtain ⟨b,hb,h₁,h₂⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr he')
      (by linarith : 1-ε < 1)).eventually_lt_const hc).and
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hc')
        (by linarith : 1-c < 1)).eventually_lt_const he))).exists
  refine ⟨b,hb,fun n s hs => ⟨?_,(hs.long b).trans_lt h₂⟩⟩
  by_contra! h
  exact h₁.not_ge ((hs.short b).trans (pow_le_pow_left₀ (hs.positive _) h _))

/-- Both experiments, every pin law, and arbitrary local dimension
at least two. Only independent percolation occurs in the hypotheses. -/
theorem haar_linear_time (a : Scales) (k m : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, ∃ hn : 0 < n, m n ≤ n ∧ armTest n (k n) (m n) n a hn)
    (hbox : ∀ᶠ n in atTop, c ≤ bernoulliSurvival n (k n) (m n) n ∧
      bernoulliSurvival n (k n) (m n) n ≤ 1-c) :
    ∀ᶠ n in atTop, ∀ (D : Type*) [Fintype D] [DecidableEq D], 2 ≤ Fintype.card D →
      (∀ R : Readout n D, LinearSurvival n (c/2) (rankSurvival R (k n) (m n))) ∧
      (∀ B : Matrix (Basis n D) (Fin 2) ℂ, B.conjTranspose * B = 1 →
        ∀ R : EncodedReadout n D, LinearSurvival n (c/2) (qubitSurvival B R (k n) (m n))) := by
  have hh := (a.decay.bound_limit 4 (2*1)).eventually_lt_const (half_pos hc)
  filter_upwards [ht,hbox,compare a 1 (by decide),hh,eventually_ge_atTop 2]
    with n h₁ h₂ h₃ h₄ hsize
  obtain ⟨hn,hm,he⟩ := h₁
  have hs := abs_le.mp ((h₃ hn _ _ _ hm (by simp) he).trans h₄.le)
  have ht' : LinearSurvival n (c/2) (survival n (k n) (m n)) :=
    at_one_scale hn hm (half_pos hc) (by linarith) (by linarith)
  intro D _ _ hd
  constructor
  · intro R
    rw [rank_law hsize hd]
    exact ht'
  · intro B hB R
    rw [qubit_law hsize hd hB]
    exact ht'

end Cylinder

end Monitored.Row
