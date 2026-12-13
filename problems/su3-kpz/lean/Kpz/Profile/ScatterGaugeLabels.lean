import Kpz.Profile.ScatterGaugeDiffuse
import Kpz.Profile.ScatterGaugeNull
import Kpz.Profile.ScatterGaugeGrid

/-!
# Embedding time marks in the same word as a spatial grid

Scaling by the width of a band commutes with the shear after changing
the time parameter. Thus the labels in the classical comparison give
exactly the rows of the signed Poisson sample at every lattice scale.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T u x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω} [IsMarkovKernel κ]
  {C : Cutoff} {a : Fin (d-1)} {p : Place}
  {e : Fin m → ℝ} {i : Fin m}

def timeLabel (f : Family e η) (x : Point d m) : RowLabel :=
  ⟨e x.1.1*x.2.2,e x.1.1*max 1 x.2.1,mul_pos (f.pos _) (zero_lt_one.trans_le (le_max_left _ _))⟩

variable {z : Point d m}

lemma label_coordinates (f : Family e η) (hz : z ∈ reliable C d e) (s : ℝ) :
    let p := move (s*e z.1.1) z.2
    (moved (timeLabel f z) s).r = e z.1.1*p.1 ∧
    (moved (timeLabel f z) s).v = rapidityAt e s z := by
  have hh := (source_supported hz).1
  have hw : max 1 z.2.1 = z.2.1 := max_eq_right hh.1
  simp only [moved,timeLabel,divisor,rapidityAt,move,den,square,hw,mul_assoc]
  constructor
  · ring
  ring

lemma label_small (f : Family e η) (hz : z ∈ reliable C d e) (hs : |s| ≤ 1) :
    (moved (timeLabel f z) s).r ≤ 1 := by
  rw [(label_coordinates f hz s).1]
  obtain ⟨hc,hr⟩ := source_supported hz
  have he : e z.1.1 ≤ 1/128 := (f.small _).trans f.limit
  have hu := (moved_bound (f.pos _) hs hc (he.trans (by norm_num : (1:ℝ)/128 ≤ 1/32))
    le_rfl hr).1
  exact (mul_le_mul_of_nonneg_left hu.2 (f.pos _).le).trans (by linarith)

lemma label_row (f : Family e η) (hz : z ∈ reliable C d e) (N s : ℝ) :
    let l := moved (timeLabel f z) s
    selectedRow e N s z = ((z.1.2,Scatter.width N l-1),N*l.v) := by
  intro l
  simp only [l,Scatter.width,(label_coordinates f hz s).1,(label_coordinates f hz s).2,
    selectedRow,timeMark,rapidityAt,mul_assoc]

variable {α : Type} [Fintype α] {σ : Sample (Point d m)}

def labels (l : α → RowLabel) (f : Family e η) (σ : Sample (Point d m)) :
    α ⊕ Fin σ.1 → RowLabel := Sum.elim l (fun i => timeLabel f (σ.2 i))

def colours (b : α → Fin (d-1)) (σ : Sample (Point d m)) :
    α ⊕ Fin σ.1 → Fin (d-1) := Sum.elim b (fun i => (σ.2 i).1.2)

lemma finite_geometry {a : α → RowLabel} (hs : ∀ i, (a i).r ≤ 1)
    (hi : Function.Injective (fun i => (a i).v)) :
    ∀ᶠ B : ℝ in atTop, ∀ N : ℝ, B ≤ N → Geometry a B N := by
  have hw (i : α) : ∀ᶠ B : ℝ in atTop, 1 ≤ B * (a i).r :=
    (tendsto_id.atTop_mul_const (a i).positive).eventually_ge_atTop 1
  have hg (i j : α) : ∀ᶠ B : ℝ in atTop, i ≠ j → 1 ≤ B * |(a j).v - (a i).v| := by
    by_cases h : i = j
    · exact .of_forall fun _ hn => False.elim (hn h)
    exact ((tendsto_id.atTop_mul_const
      (abs_pos.mpr (sub_ne_zero.mpr (fun he => h (hi he.symm))))).eventually_ge_atTop 1).mono
        (fun _ hh _ => hh)
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_all.mpr hw,
    eventually_all.mpr (fun i => eventually_all.mpr (hg i))] with B hb hr hv N hn
  exact ⟨hb,hn,hs,hr,hv⟩

variable [NeZero (d-1)] [NeZero m]

theorem geometry_ae (C : Cutoff) (f : Family e η) (hs : |s| ≤ 1)
    {l : α → RowLabel} (h : Geometry (fun i => moved (l i) s) B N) :
    ∀ᵐ σ ∂ensemble C d f, (∀ i : Fin σ.1, σ.2 i ∈ reliable C d e) ∧
      ∀ᶠ U : ℝ in atTop, ∀ M : ℝ, U ≤ M →
        Geometry (fun i => moved (labels l f σ i) s) U M := by
  classical
  filter_upwards [sample_avoids (timeLaw C d f) (rapidityAt_measurable d e s)
    (rapidityAt_diffuse C d f s) (reliable_measurable C d e) (ae_reliable C d f)
      (fun j => (moved (l j) s).v)] with σ hσ
  obtain ⟨hg,hi,hh⟩ := hσ
  refine ⟨hg,finite_geometry ?_ ?_⟩
  · rintro (i|j)
    · exact h.small i
    exact label_small f (hg j) hs
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (by by_contra hn;exact h.distinct hn he)
  · exact False.elim (hh j i (((label_coordinates f (hg j) s).2.symm).trans he.symm))
  · exact False.elim (hh i j (((label_coordinates f (hg i) s).2.symm).trans he))
  exact congrArg Sum.inr (hi (((label_coordinates f (hg i) s).2.symm).trans
    (he.trans (label_coordinates f (hg j) s).2)))

end Kpz.Profile.Gauge.Shear
