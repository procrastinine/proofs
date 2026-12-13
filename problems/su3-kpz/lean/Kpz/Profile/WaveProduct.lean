import Kpz.Profile.WaveLocalization
import Kpz.Profile.WaveBuffer

/-!
# Truncating a product one row at a time

The exact composition takes place in a fixed momentum fibre. After each
row we project the tracial vector onto the current interval enlarged by
that row's buffer. This constructs one vector independent of momentum.
The error for retained products is the sum of the individual fibre errors.
-/
noncomputable section
open Real Matrix MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace Kpz.Profile

open Kpz.Fibre Kpz.Setting Kpz.Rows Kpz.Transport
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
variable {X : Type*} [MeasurableSpace X] {T : X → Hs d →L[ℂ] Hs d} {b : X → ℕ}
variable {C N k : ℝ}

/-- A strongly measurable family of operators in the strong operator
topology acts measurably on a strongly measurable input. -/
lemma measurable_action {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [MeasurableSpace α] {A : X → E →L[ℂ] E} {g : α → X} {f : α → E}
    (hA : ∀ v, StronglyMeasurable (fun x => A x v))
    (hg : Measurable g) (hf : StronglyMeasurable f) :
    StronglyMeasurable (fun s => A (g s) (f s)) := by
  let u (n : ℕ) (s : α) := A (g s) (hf.approx n s)
  have hv : Tendsto u atTop (𝓝 fun s => A (g s) (f s)) :=
    tendsto_pi_nhds.mpr fun s => ((A (g s)).continuous.tendsto _).comp (hf.tendsto_approx s)
  refine stronglyMeasurable_of_tendsto _ (fun n => ?_) hv
  borelize E
  let a := hf.approx n
  have h : StronglyMeasurable (fun s : a.range × X => A s.2 s.1) :=
    stronglyMeasurable_uncurry_of_countable (ι := a.range)
      (u := fun i x => A x i) fun i => hA i
  exact h.comp_measurable (Measurable.prodMk
    (a.measurable.subtype_mk (h := fun s => SimpleFunc.mem_range_self a s)) hg)

def bufferedInterval (m : ℕ) := Iv (-(m:ℤ)) (2*m+1)

lemma bufferedInterval_mono {a b : ℕ} (h : a ≤ b) : bufferedInterval a ⊆ bufferedInterval b :=
  Iv_subset (by omega) (by omega)

/-- An operator assigned to each mark, together with enough space to
truncate it to high accuracy. -/
structure BufferedRows (T : X → Hs d →L[ℂ] Hs d) (b : X → ℕ) (C N : ℝ) : Prop where
  measurable : ∀ Y : Hs d, StronglyMeasurable fun x => T x Y
  length : Measurable b
  positive : ∀ x, 0 < b x
  decay : ∀ x, ∃ L : ℝ, 0 < L ∧ TracialDecay (T x) C L ∧ 300*L*log (2*N) ≤ b x

/-- The tracial approximation after a finite prefix of the sampled stream. -/
def localizedPrefix (q : Matrix (Fin d) (Fin d) ℂ) (T : X → Hs d →L[ℂ] Hs d) (b : X → ℕ) :
    ℕ → (ℕ → X) → Hs d
  | 0, _ => ev q
  | j+1, v => EL (bufferedInterval (bufferSum b (j+1,v))) (T (v j) (localizedPrefix q T b j v))

/-- The exact action in the fibre, in the same order as the truncations. -/
def fibrePrefix (q : Matrix (Fin d) (Fin d) ℂ) (T : X → Hs d →L[ℂ] Hs d) (k : ℝ) :
    ℕ → (ℕ → X) → Kf d
  | 0, _ => fibK k (ev q)
  | j+1, v => fibOp (T (v j)) k (fibrePrefix q T k j v)

theorem BufferedRows.localized_measurable (h : BufferedRows T b C N)
    (q : Matrix (Fin d) (Fin d) ℂ) :
    StronglyMeasurable (Function.uncurry (localizedPrefix q T b)) := by
  apply stronglyMeasurable_uncurry_of_countable
  intro j
  induction j with
  | zero => exact stronglyMeasurable_const
  | succ j ih =>
    have hb : Measurable (fun v : ℕ → X => bufferSum b (j+1,v)) :=
      (measurable_bufferSum h.length).comp (measurable_const.prodMk measurable_id)
    exact measurable_action (A := fun r => EL (bufferedInterval r))
      (fun _ => (continuous_of_discreteTopology).stronglyMeasurable) hb
      (measurable_action h.measurable (measurable_pi_apply j) ih)

theorem BufferedRows.localized_state (h : BufferedRows T b C N)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (j : ℕ) (v : ℕ → X) :
    localizedPrefix q T b j v ∈ HL (bufferedInterval (bufferSum b (j,v))) ∧
    localizedPrefix q T b j v ∈ H0 ∧ ‖localizedPrefix q T b j v‖ ≤ 1 := by
  induction j with
  | zero =>
    rw [localizedPrefix]
    refine ⟨?_, Kf_le_H0 (ev_mem_Kf htr), (norm_ev hH h0).le⟩
    simp only [bufferedInterval,bufferSum,Finset.range_zero,Finset.sum_empty,Nat.cast_zero,
      neg_zero,mul_zero,zero_add]
    exact Submodule.smul_mem _ _ (qv_mem 0)
  | succ j ih =>
    obtain ⟨L,_,hT,_⟩ := h.decay (v j)
    rw [localizedPrefix]
    refine ⟨EL_mem _ _,EL_mem_H0 _ (hT.centered _ ih.2.1),?_⟩
    exact (norm_EL_le _ _).trans (((T (v j)).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hT.contraction).trans ih.2.2))

theorem BufferedRows.fibre_error (h : BufferedRows T b C N)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (hC : 0 < C)
    (hn : 1 ≤ N) (hl : 1 ≤ log (2*N)) (hc : 18*C ≤ N)
    (j : ℕ) (v : ℕ → X) (hb : (bufferSum b (j,v) : ℝ) ≤ N^3) (k : ℝ) :
    ‖fibrePrefix q T k j v - fibK k (localizedPrefix q T b j v)‖ ≤ (j:ℝ)*N^(-140:ℝ) := by
  induction j with
  | zero => simp [localizedPrefix,fibrePrefix]
  | succ j ih =>
    rw [bufferSum_succ] at hb
    have hb' : (bufferSum b (j,v) : ℝ) ≤ N^3 := by
      push_cast at hb
      linarith [show (0:ℝ) ≤ (b (v j):ℝ) by positivity]
    obtain ⟨L,hL,hT,hb''⟩ := h.decay (v j)
    obtain ⟨hX,hX₀,hXn⟩ := h.localized_state hH h0 htr j v
    have he := hT.buffered hC hL hn hl hc hb'' hb k hX hX₀ hXn
    rw [fibrePrefix,localizedPrefix,bufferSum_succ,Nat.cast_succ,add_mul,one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (fibOp (T (v j)) k
        (fibK k (localizedPrefix q T b j v))) _).trans (add_le_add ?_ he)
    rw [← map_sub]
    exact ((fibOp (T (v j)) k).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) ((norm_fibOp_le _ _).trans hT.contraction)).trans
        (ih hb'))

private lemma charge_overlap_error {k : ℝ} {Y : Hs d} {v : Kf d}
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) :
    |(⟪fibK k (ev q), v⟫_ℂ).re - localAmplitude q Y k| ≤ ‖v - fibK k Y‖ := by
  have he : localAmplitude q Y k = (⟪fibK k (ev q), fibK k Y⟫_ℂ).re := by
    rw [Submodule.coe_inner, coe_fibK, fib_of_Kf k (ev_mem_Kf htr)]
    rfl
  rw [he, ← Complex.sub_re, ← inner_sub_right (𝕜 := ℂ) (fibK k (ev q)) v (fibK k Y)]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq ?_)
  rw [← Submodule.norm_coe, coe_fibK, fib_of_Kf k (ev_mem_Kf htr), norm_ev hH h0, one_mul]

theorem BufferedRows.amplitude_error (h : BufferedRows T b C N)
    (hH : qᴴ = q) (h0 : q ≠ 0) (htr : trace q = 0) (hC : 0 < C)
    (hn : 1 ≤ N) (hl : 1 ≤ log (2*N)) (hc : 18*C ≤ N)
    (s : Sample X) (hb : (bufferSum b s : ℝ) ≤ N^3) (k : ℝ) :
    |(⟪fibK k (ev q),fibrePrefix q T k s.1 s.2⟫_ℂ).re -
      localAmplitude q (localizedPrefix q T b s.1 s.2) k| ≤ N^(-120:ℝ) := by
  have hN := zero_lt_one.trans_le hn
  have hs : (s.1:ℝ) ≤ N^3 := le_trans (by exact_mod_cast length_le_bufferSum h.positive s) hb
  apply (charge_overlap_error hH h0 htr).trans
  apply (h.fibre_error hH h0 htr hC hn hl hc s.1 s.2 hb k).trans
  apply (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ N^(-140:ℝ))).trans
  rw [← Real.rpow_natCast,← Real.rpow_add hN]
  exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)

end Kpz.Profile
