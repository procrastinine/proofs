import Kpz.Profile.WaveUniformGridLaw

/-!
# Joining finite spatial readings

Several pieces taken at one rapidity may be joined. Their
durations add, while the phase error is bounded by the sum of
the errors of the pieces. Perturbations giving distinct labels
can be made at the same time on every piece.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n m : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω}
  {F : Ω → ℝ × ℝ → ℂ} {Q : SquareMatrix n} {s : Fin m → RowLabel} {L M : List (Fin m)}
  {δ ε a b h t u R q l : ℝ}

open Filter Kpz.Headline.Static
open scoped Topology

omit [MeasurableSpace Ω] in
lemma signal_append (F : Ω → ℝ × ℝ → ℂ) (s : Fin m → RowLabel) (L M : List (Fin m)) :
    signal F s (L++M) = signal F s L * signal F s M := by
  funext x
  simp [signal]

lemma duration_append (n : ℕ) (s : Fin m → RowLabel) (L M : List (Fin m)) :
    duration n s (L++M) = duration n s L + duration n s M := by
  simp [duration]

lemma displacement_mul (D : Cut Ω) (a t u : ℝ) :
    displacement D a (t+u) = displacement D a t * displacement D a u := by
  funext x
  simp [displacement,phase,add_mul,mul_add,Complex.exp_add]

variable {ε' : ℝ}

omit [NeZero n] in
lemma Passage.append (hL : Passage D F n s L a t δ ε)
    (hM : Passage D F n s M a u δ ε') (hf : Regular D.ν F) (hm : ∀ a, Measurable (D.p a)) :
    Passage D F n s (L++M) a (t+u) δ (ε+ε') := by
  refine ⟨⟨by rw [duration_append,hL.span,hM.span],?_,?_⟩,?_⟩
  · exact fun i hi => (List.mem_append.mp hi).elim (hL.width i) (hM.width i)
  · exact fun i hi => (List.mem_append.mp hi).elim (hL.speed i) (hM.speed i)
  rw [signal_append,displacement_mul]
  exact hL.close.multiply hM.close (signal_measurable hf.measurable _ _) (signal_unit hf.unit _ _)
    (by unfold displacement phase; fun_prop) (fun _ => Complex.norm_exp_I_mul_ofReal _)

omit [NeZero n] in
theorem Passage.steps (A : ℕ → List (Fin m)) {k r : ℕ}
    (hA : ∀ i < k, Passage D F n s (A i) a t δ ε)
    (hf : Regular D.ν F) (hm : ∀ a, Measurable (D.p a)) (hr : r ≤ k) :
    Passage D F n s (RankOne.steps A r) a (r*t) δ (r*ε) := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,RankOne.steps]
    have he : signal F s [] = displacement D a 0 := by
      funext y
      simp [signal,displacement,phase]
    refine ⟨⟨by simp [duration],by simp,by simp⟩,?_⟩
    simp only [he]
    exact ⟨by simp,by simp⟩
  | succ r ih =>
    have hu := (hA r hr).append (ih (by omega)) hf hm
    rw [RankOne.steps,Nat.cast_succ,add_mul,one_mul,add_mul,one_mul,add_comm _ t,add_comm _ ε]
    exact hu

lemma split_steps {X : List RowLabel} {k : ℕ}
    (h : L.map s = (List.replicate k X).flatten) :
    ∃ A : ℕ → List (Fin m), L = steps A k ∧ ∀ i < k, (A i).map s = X := by
  induction k generalizing L with
  | zero =>
    have hl : L = [] := by simpa using h
    exact ⟨fun _ => [],hl,fun _ h => False.elim (by omega)⟩
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons] at h
    obtain ⟨Y,Z,hL,hY,hZ⟩ := List.map_eq_append_iff.mp h
    obtain ⟨A,rfl,hA⟩ := ih hZ
    let B (i : ℕ) := if i=k then Y else A i
    have he : steps B k = steps A k := by
      suffices ∀ j ≤ k, steps B j = steps A j from this k le_rfl
      intro j hj
      induction j with
      | zero => rfl
      | succ j h =>
        rw [steps,steps,h (by omega)]
        simp [B,show j ≠ k by omega]
    refine ⟨B,?_,fun i hi => ?_⟩
    · rw [steps,he,hL]
      simp [B]
    by_cases hh : i=k
    · simpa [B,hh] using hY
    simpa [B,hh] using hA i (by omega)

omit [NeZero n] in
theorem Travels.perturb {X : List RowLabel} (ht : Travels D F n a t δ X)
    (hf : Regular D.ν F) (hw : ∀ i, (s i).r ≤ 1) (hm : L.map s = X)
    (hd : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), Passage D F n (shifted s e) L a t δ (δ+δ) := by
  have he : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ i, |(shifted s e i).v-(s i).v| ≤ δ := by
    refine eventually_all.mpr fun i => ?_
    have hu := (moved_tendsto (fun j => (s j).v) i).sub_const (s i).v
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (hu.abs.eventually (gt_mem_nhds (show |(s i).v - (s i).v| < δ by simpa)))] with e hh
    exact hh.le
  have hv i (hi : i ∈ L) := ht.fixed (s i) (hm ▸ List.mem_map_of_mem (f:=s) hi)
  filter_upwards [he,hf.shift s L hw hd] with e hh hc
  refine ⟨⟨?_,fun i hi => (hv i hi).2,fun i hi => ?_⟩,hc.trans ?_⟩
  · simpa [← hm,duration,shifted,Function.comp_def] using ht.length
  · simpa only [(hv i hi).1] using hh i
  have hsig : signal F s L = signal F id X := by
    funext y
    simp [← hm,signal,Function.comp_def]
  rw [hsig]
  exact ⟨ht.finite,ht.bound⟩

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
