import Kpz.Profile.WaveSegmentEstimates
import Kpz.Profile.WaveSquareIntervals
import Kpz.Profile.WaveSquareAuxRadius

/-!
# High moments on an auxiliary rectangle

The two edge durations may differ. A single choice of the rank scale
works on the entire circle once the imaginary clocks are balanced.
-/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical

open Square Square.Rotation Square.Disk Square.Disk.Table

theorem high_of_clocks (n : ℕ) [NeZero n] {L : ℝ} (hL : 10^27 ≤ L) (hn : L^9 ≤ n)
    {T : Bool → ℝ} (ht : ∀ b, 0 ≤ T b) {a : ℂ} (ha : a ≠ 0)
    (hh : T false*a.im^2 ≤ 2*L ∧ T true*a⁻¹.im^2 ≤ 2*L ∧
      |T false*a.im^2-T true*a⁻¹.im^2| ≤ 0.41) :
    High (timed n T) L (extreme ∘ Table.loop 1 a) := by
  let m := ⌈32*L⌉₊
  let w := (n:ℝ)/(m:ℝ)
  let k := ⌊√w⌋₊
  have hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hm : 32*L ≤ (m:ℝ) := Nat.le_ceil _
  have hm₀ : 0 < (m:ℝ) := lt_of_lt_of_le (by positivity) hm
  have hm' : (m:ℝ) ≤ 34*L := by
    unfold m
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 32*L),hL]
  obtain ⟨hsize,hpow⟩ := length_large hL hn
  have s : RankScale m k w := by
    refine ⟨Nat.cast_pos.mp hm₀,?_,rfl⟩
    unfold w
    rw [le_div_iff₀ hm₀]
    linarith only [hsize,pow_le_pow_left₀ hm₀.le hm' 2]
  have P : Lattice n m w :=
    ⟨s.blocks,le_trans (by norm_num) s.width,mul_div_cancel₀ _ hm₀.ne'⟩
  have hf : ⌊L⌋₊ ≤ k := by
    apply Nat.floor_mono
    unfold w
    rw [Real.le_sqrt hp.le (by positivity),le_div_iff₀ hm₀]
    exact le_trans (by gcongr) hpow
  have hy : 16*w*T false*(near 1 a).im^2 ≤ n := by
    simp only [show (near 1 a).im^2 = a.im^2 by simp [near]]
    linarith only [mul_le_mul_of_nonneg_left hh.1 P.nonneg,
      mul_le_mul_of_nonneg_left hm P.nonneg, P.exact_size]
  have hz : 16*w*T true*(far 1 a).im^2 ≤ n := by
    simp only [show (far 1 a).im^2 = a⁻¹.im^2 by simp [far]]
    linarith only [mul_le_mul_of_nonneg_left hh.2.1 P.nonneg,
      mul_le_mul_of_nonneg_left hm P.nonneg, P.exact_size]
  have hd := Rotation.dimensions s P
  have he (b : Bool) : EdgeBounds n m w (T b) := edge_bounds (n:=n) (ht b) hd m w
  have hc := Rotation.Coefficients.continuous (Table.loop_continuous (n:=n) 1 a)
  have H := flag_moments ht P he hz hy (o:=false) (F:=Table.loop 1 a)
    (fun _ h => loop_joins h ha) hc.norm
  have H' := flag_moments ht P he hy hz (o:=true) (F:=fun A => (Table.loop 1 a A)⁻¹)
    (fun _ h => (loop_joins h ha).flip (h.unit 1 a)) hc.inv.norm
  have h₁ := H.norm s
  have h₂ := H'.norm s
  rw [abs_sub_comm] at h₂
  have hx : Measurable (extreme ∘ Table.loop (n:=n) 1 a) := hc.norm.sup hc.inv.norm
  have hmax := (h₁.add h₂ s.pos).mono ((hx.comp measurable_fst).aestronglyMeasurable)
  have hc' : |T false*(near 1 a).im^2-T true*(far 1 a).im^2| ≤ 0.41 := by
    simpa [near,far] using hh.2.2
  refine Control.descend (p:=Prod.fst)
    (((hmax ?_).restrict hf).relax (balanced_cap hp hm' hc')) measurePreserving_fst hx
  filter_upwards with p
  simp only [Function.comp_apply, extreme]
  rw [Real.norm_of_nonneg (le_max_of_le_left (norm_nonneg _)),
    Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

theorem auxiliary_high (n : ℕ) [NeZero n] {l L u : ℝ} (hL : 10^27 ≤ L) (hn : L^9 ≤ n)
    (hl₀ : 0 ≤ l) (hl₁ : l ≤ L) (hu₀ : 0 ≤ u) (hu : u ≤ l) (e : Bool) :
    ∃ R : ℝ, Real.exp (1/(100*L)) ≤ R ∧ R ≤ 100*L ∧ ∀ a : ℂ, ‖a‖ = R →
      High (timed n (update (fun _ => l) e u)) L
        (extreme ∘ Table.loop 1 (if e then a⁻¹ else a)) := by
  obtain ⟨R,hr,hm,hd⟩ := balanced_radius hL hl₀ hl₁ hu₀ hu
  have hp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hR : 1 ≤ R := (Real.one_le_exp (by positivity)).trans hr
  refine ⟨R,hr,hm,fun a ha => ?_⟩
  have hne : a ≠ 0 := norm_pos_iff.mp ((zero_lt_one.trans_le hR).trans_eq ha.symm)
  have ht := update_nonneg (T:=fun _ => l) (fun _ => hl₀) e hu₀
  obtain ⟨ht₁,ht₂,hv⟩ := balanced_imaginary hL hl₀ hl₁ hR hd ha
  cases e
  · exact high_of_clocks n hL hn ht hne ⟨ht₁,ht₂,hv⟩
  · apply high_of_clocks n hL hn ht (inv_ne_zero hne)
    rw [inv_inv]
    exact ⟨ht₂,ht₁,by rw [abs_sub_comm]; exact hv⟩

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne.Physical
