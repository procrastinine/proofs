import Kpz.Profile.ScatterGaugeTemporalAmount

/-!
# Sending the spatial mesh and cutoff parameters to their limits

For each finite geometric sequence of cutoffs one first takes the
lattice size to infinity. The largest cutoff can then be reduced,
before the number of separated scales increases.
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

abbrev Stage := ℕ × ℝ × ℝ

def stages : Filter Stage := atTop.curry ((𝓝[>] 0).curry atTop)

def lattice (z : Stage) := z.2.2

def cutoffs (m : ℕ) (η : ℝ) : Fin m → ℝ := by
  classical
  exact if h : ∃ e : Fin m → ℝ, Family e η then h.choose else fun _ => 0

def widths (z : Stage) : Fin z.1 → ℝ := cutoffs z.1 z.2.1

lemma cutoffs_ok (hm : 1 ≤ m) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, Family (cutoffs m η) η := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/128))] with η hη hu
  have he := Family.exists_family hm hη (le_of_lt hu)
  unfold cutoffs
  rw [dite_eq_left he]
  exact he.choose_spec

lemma stage_ok (d : ℕ) :
    ∀ᶠ z in stages, Family (widths z) z.2.1 ∧ 0 < lattice z ∧
      ∀ i, 8 ≤ lattice z*widths z i ∧ (d:ℝ) ≤ lattice z*widths z i := by
  rw [stages,eventually_curry_iff]
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [eventually_curry_iff]
  filter_upwards [cutoffs_ok hm] with η hη
  exact (hη.scale_large d).mono fun N hn => ⟨hη,hn⟩

lemma lattice_limit : Tendsto lattice stages atTop := by
  intro s hs
  change ∀ᶠ _m : ℕ in atTop, ∀ᶠ _η : ℝ in 𝓝[>] 0, ∀ᶠ N : ℝ in atTop, N ∈ s
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hs

lemma scales_limit : Tendsto (fun z : Stage => (z.1:ℝ)) stages atTop := by
  apply tendsto_natCast_atTop_atTop.comp
  intro s hs
  change ∀ᶠ m : ℕ in atTop, ∀ᶠ _η : ℝ in 𝓝[>] 0, ∀ᶠ _N : ℝ in atTop, m ∈ s
  exact (show ∀ᶠ m : ℕ in atTop, m ∈ s from hs).mono
    fun _ hm => Eventually.of_forall fun _ => Eventually.of_forall fun _ => hm

lemma cutoff_limit : Tendsto (fun z : Stage => z.2.1) stages (𝓝[>] 0) := by
  intro s hs
  change ∀ᶠ _m : ℕ in atTop, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ _N : ℝ in atTop, η ∈ s
  exact Eventually.of_forall fun _ => (show ∀ᶠ η : ℝ in 𝓝[>] 0, η ∈ s from hs).mono
    fun _ hη => Eventually.of_forall fun _ => hη

lemma iterated {α β : Type*} {l : Filter α} {r : Filter β} {u : α → ℝ}
    {F : α × β → ℝ} {x : ℝ} (h : Tendsto u l (𝓝 x))
    (hf : ∀ᶠ a in l, Tendsto (fun b => F (a,b)) r (𝓝 (u a))) :
    Tendsto F (l.curry r) (𝓝 x) := by
  intro s hs
  obtain ⟨t,ht,ho,hx⟩ := mem_nhds_iff.mp hs
  refine (hf.and (h.eventually (ho.mem_nhds hx))).mono fun a ha => ?_
  exact ha.1.eventually (mem_of_superset (ho.mem_nhds ha.2) ht)

lemma shear_error_limit (n : ℕ) (D H T : ℝ) :
    Tendsto (fun z : Stage => shearError n z.1 D H z.2.1 T) stages (𝓝 0) := by
  have h₁ := (tendsto_const_nhds (x := 32*π*(H^2*(D+1)*n))).div_atTop scales_limit
  have h₂ := ((((cutoff_limit.mono_right nhdsWithin_le_nhds).pow 2).const_mul (9*H)).mul_const T).pow 2
  simpa [shearError] using h₁.add (h₂.const_mul 2)

end Kpz.Profile.Gauge.Shear
