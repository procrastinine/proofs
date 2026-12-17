import Kpz.ModeExclusion.GaugeArcPhysical

/-!
# A short-arc estimate for the spin response

The bound is uniform in the number of spatial cells and in the
modulating coefficients. The endpoint tolerance and the observed grid
are fixed before sampling. The intermediate geometry need only be good
on unboundedly many finite partitions of the arc.
-/
noncomputable section
open Set Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.CurrentBound
  Kpz.Setting Kpz.Transport Kpz.LaxFamily Kpz.Rows Kpz.Fibre Kpz.ZeroMomentum Real
open scoped ProbabilityTheory NNReal ComplexConjugate
namespace Kpz.Profile.Gauge.Shear
open Kpz.Profile.Gauge.Chain Scatter Scatter.Cell Cut Contact Contact.Scales Optical

variable {d n m : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {q Q : Matrix (Fin d) (Fin d) ℂ} {ε η N M T x t k s B : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Fin n → Kernel ℝ Ω} [∀ i, IsMarkovKernel (κ i)]
  {C : Cutoff} {p : Place}
  {e : Fin m → ℝ} 

variable (J : ∀ i, JointRows hS (S.V.T i) (probe S i) (κ i))

variable {j : ℕ} [NeZero j] {G : ℝ → ℝ} {D h R δ K ρ : ℝ} {u : Fin j → ℝ}

private lemma grid_small (hr : 1 ≤ R)
    {b : ℕ} (P : Ruler d b (R^2/j) ρ) (hρ : ρ ≤ 1 / (8*R))
    {v : Fin j × P.Slot → ℝ} (hv : ∀ i, v i ∈ Icc (1/16:ℝ) (1/8))
    (f : Family e η) (σ : Sample (Point d m)) :
    Small (labels (P.family v) f σ) Sum.inl R (16*((d:ℝ)+1)) ρ := by
  have hr' := zero_lt_one.trans_le hr
  refine ⟨hr,?_,P.positive,?_,?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hρ
  · change (∑ i, (4*(P.family v i).r/R)^2) ≤ _
    simp only [div_pow,mul_pow,←Finset.sum_div,← Finset.mul_sum,P.mass,Fintype.card_fin]
    have hj : 0 < (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne j)
    field_simp
    norm_num
  intro i
  have ha : |v i| ≤ 1 := by
    have hi := hv i
    rw [abs_of_nonneg (by linarith [hi.1] : 0 ≤ v i)]
    linarith [hi.2]
  change |v i * P.width i.2.1| ≤ ρ ∧ P.width i.2.1 ≤ ρ
  rw [abs_mul,abs_of_pos (P.pos _)]
  exact ⟨(mul_le_of_le_one_left (P.pos _).le ha).trans (P.upper _),P.upper _⟩

set_option maxHeartbeats 750000 in
theorem short_arc (hJ : ∀ i, (J i).Physical) (hP : S.h = swapM)
    (hg : ∀ i, CarrierLimit (J i) G) : ShortArc G := by
  have hd := S.two_le
  have : NeZero (d-1) := ⟨by omega⟩
  obtain ⟨D,hD,ht⟩ := arc_samples smoothCutoff J hJ hP
  obtain ⟨W,hW,hw⟩ := time_bound J hg
  let K := 16*((d:ℝ)+1)
  have hk : 1 ≤ K := by unfold K; linarith [Nat.cast_nonneg (α:=ℝ) d]
  let A := Tests.arcRate S K (2*(W+D))
  refine ⟨1+|A|,by positivity,?_⟩
  intro j _ u hu R h hr hh
  have hr' := zero_lt_one.trans_le hr
  have hj := Nat.pos_of_ne_zero (NeZero.ne j)
  have hv := fun i => (hu i).trans hk
  have hz : 0 < R^2 / j := by positivity
  apply le_of_forall_pos_le_add
  intro ε he
  have hb := on_arc J (C:=smoothCutoff) (D:=D) hg hw hu hr hh
    (show 0 < ε/4 by positivity) hv
  have hpositive : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hb⟩ := (hpositive.and hb).exists
  obtain ⟨b,ρ,P,v,B,hρ,hy,hg'⟩ :=
    spatial_grid (Fin j) d n hd hz (show 0 < 1/(8*R) by positivity) hδ
  have hc : Cells J (P.family v) (P.colours hd) (R^2/j) δ := by
    filter_upwards [hg'] with N hN s hs i r
    have hz' := (hN s hs).2 i (J i) r
    exact ⟨hz'.1,hz'.2.le⟩
  have hs : ∀ s ∈ Icc (0:ℝ) 1,
      ∃ B N, Geometry (fun i => moved (P.family v i) s) B N := by
    obtain ⟨N,hN⟩ := hg'.exists
    exact fun s hs => ⟨B,N,(hN s hs).1⟩
  obtain ⟨m,η,e,f,σ,hσ⟩ := ht hs hh hδ
  have g := hb _ _ hc f σ hσ (grid_small hr P hρ hy f σ)
  have hm := g.increment (word_perm _) hr (zero_le_one.trans hk) (by positivity) hh
  apply hm.trans
  rw [show 4*(ε/4) = ε by ring]
  exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((le_abs_self A).trans (le_add_of_nonneg_left zero_le_one)) hr'.le) hh.1) le_rfl

end Kpz.Profile.Gauge.Shear
