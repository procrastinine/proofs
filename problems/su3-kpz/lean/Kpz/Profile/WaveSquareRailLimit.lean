import Kpz.Profile.WaveSquareRail
import Kpz.Profile.WaveSquareBoards

/-!
# The incoming moments of the physical boards

As the widths and the spread of rapidities shrink, every mixed
moment has a limit determined by the duration. Arguments may be
complex and may be repeated in any order.
-/

noncomputable section

open Matrix Filter Metric MeasureTheory Kpz.Profile.Scatter Kpz.Lax
open scoped Topology ComplexConjugate Matrix.Norms.Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square

variable {n m : ℕ} [NeZero n] {b t u x : ℝ} {σ : ℕ → Type} 
  {s : ∀ j, σ j → RowLabel} {L : ∀ j, List (σ j)}

namespace Rail

def Shrinks (s : ∀ j, σ j → RowLabel) (b : ℝ) (L : ∀ j, List (σ j)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ i ∈ L j,
    |(s j i).v - b| ≤ ε ∧ (s j i).r ≤ ε

lemma Shrinks.disk (h : Shrinks s b L) (R : ℝ) :
    ∀ᶠ j in atTop, radius (s j) b R (L j) := by
  let ε := 1 / (2*(|R|+1))
  have he : 0 < ε := by unfold ε; positivity
  have hh : ε * |R| ≤ 1/2 := by
    unfold ε
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
    linarith
  filter_upwards [h ε he] with j hj i hi
  obtain ⟨hv,hr⟩ := hj i hi
  have hp := (s j i).positive
  have H {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ ε) : y * R ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (le_abs_self R) hy).trans
      ((mul_le_mul_of_nonneg_right hy' (abs_nonneg R)).trans hh)
  exact ⟨hp,H (abs_nonneg _) hv,H hp.le hr⟩

lemma Shrinks.local (h : Shrinks s b L) :
    ∀ U ∈ 𝓝 ((0,0):ℝ × ℝ), ∀ᶠ j in atTop, ∀ i ∈ L j, ((s j i).v-b,(s j i).r) ∈ U := by
  intro U hU
  obtain ⟨ε,he,hε⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [h (ε/2) (half_pos he)] with j hj i hi
  obtain ⟨hv,hr⟩ := hj i hi
  apply hε
  rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
    abs_of_pos (s j i).positive]
  exact ⟨hv.trans_lt (half_lt_self he),hr.trans_lt (half_lt_self he)⟩

lemma Shrinks.arguments (h : Shrinks s b L) (z : Fin m → ℂ) :
    ∀ U ∈ 𝓝 ((fun k => Complex.I*z k),(0:ℂ)),
      ∀ᶠ j in atTop, ∀ i ∈ L j,
        ((fun k => Disk.direction ((s j i).v-b) (s j i).r (z k)),((s j i).r:ℂ)) ∈ U := by
  let f := fun p : ℝ × ℝ => ((fun k => Disk.direction p.1 p.2 (z k)),(p.2:ℂ))
  have hc : ContinuousAt f (0,0) := by
    refine ContinuousAt.prodMk (continuousAt_pi.mpr fun k => ?_) continuousAt_snd.ofReal
    exact (Disk.direction_continuous (z k)).comp
      (f := fun p : ℝ × ℝ => (p,z k)) (continuous_id.prodMk continuous_const).continuousAt
  have ht : Tendsto f (𝓝 (0,0)) (𝓝 ((fun k => Complex.I*z k),(0:ℂ))) := by
    simpa [f,Disk.direction_zero] using hc.tendsto
  exact fun _ hU => h.local _ (ht hU)

omit [NeZero n] in
lemma identity {ι : Type} (s : ι → RowLabel) (b : ℝ) (L : List ι)
    (p : ι → Plane (Fin n)) (z : Fin m → ℂ) (k : Fin m) :
    path s b L p (z k) = Word.network L (fun i => (s i).r)
      (fun i j => Disk.direction ((s i).v-b) (s i).r (z j)) p k :=
  path_single _ _

theorem Shrinks.mixed [∀ j, Fintype (σ j)] (h : Shrinks s b L) (hl : ∀ j, (L j).Nodup)
    (ht : ∀ j, duration n (s j) (L j) = t)
    (w : Fin m → Bool) (z : Fin m → ℂ) (a c : Cfg n m) :
    Tendsto (fun j => ∫ p, ∏ k, Word.signed (w k)
        (path (s j) b (L j) p (z k) (a k) (c k)) ∂ArrayLaw n (σ j))
      atTop (𝓝 (Word.limiting n w (fun k => Complex.I*z k) (((n:ℝ)+1)*t) a c)) := by
  have hT (j) : Square.Increments.elapsed (L j) (fun i => (s j i).r ^ 2) = ((n:ℝ)+1)*t := by
    rw [time n (s j) (L j),ht]
  apply Tendsto.congr' _ (Word.mixed (r := fun j i => (s j i).r)
    (v := fun j i k => Disk.direction ((s j i).v-b) (s j i).r (z k))
    hl hT (h.arguments z) w a c)
  filter_upwards with j
  apply integral_congr_ae
  filter_upwards with p
  exact Finset.prod_congr rfl fun k _ => congrArg (fun A => Word.signed (w k) (A (a k) (c k)))
    (identity (s j) b (L j) p z k).symm

end Rail

namespace Mesh

variable (m : Mesh n u x)

theorem incoming :
    Rail.Shrinks (fun j => (m.P j).s) 0 (fun j => (m.P j).L) ∧
    Rail.Shrinks (fun j => (m.P j).s) 1 (fun j => (m.P j).M) := by
  have hu : Tendsto (fun j : ℕ => 1/((j:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · intro ε he
    filter_upwards [hu.eventually (gt_mem_nhds he)] with j hj i hi
    exact ⟨((m.fits j).2.2.2.1 i hi).trans hj.le,((m.fits j).2.2.1 i).trans hj.le⟩
  intro ε he
  filter_upwards [hu.eventually (gt_mem_nhds he)] with j hj i hi
  exact ⟨((m.fits j).2.2.2.2 i hi).trans hj.le,((m.fits j).2.2.1 i).trans hj.le⟩

end Mesh

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
