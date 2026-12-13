import Gacs.Statements

/-!
# Constructing a probabilistic cellular automaton on the line

A site at each time receives a fresh random table. There is one entry per possible input
triple, with the prescribed output distribution for that triple. The history consults just
one entry. Independence of a new row from the rows already used gives the finite-window
transition law and the conditional bound on simultaneous errors.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section

namespace Gacs.PCA

variable {S : Type*}

abbrev Table (S : Type*) := (S × S × S) → S
abbrev Draw (S : Type*) := (ℤ → S) × (ℤ → Table S)

/-- Only the first component at time zero and the second components at later times are used. -/
def run (e : ℕ → Draw S) : History ℤ S
  | 0 => (e 0).1
  | t+1 => fun x => (e (t+1)).2 x (run e t (x-1), run e t x, run e t (x+1))

theorem run_congr {t : ℕ} {e e' : ℕ → Draw S} (h : ∀ u ≤ t, e u = e' u) :
    run e t = run e' t := by
  induction t with
  | zero => rw [run, run, h 0 le_rfl]
  | succ t ih =>
    rw [run, run, h _ le_rfl, ih (fun u hu => h u (Nat.le_succ_of_le hu))]

variable [MeasurableSpace S] (P : TransitionMatrix S) (ν : Measure (ℤ → S))

def entry (q : S × S × S) := (P q.1 q.2.1 q.2.2).toMeasure

instance entry_prob (q : S × S × S) : IsProbabilityMeasure (entry P q) := by
  unfold entry
  infer_instance

def tableLaw : Measure (Table S) := Measure.infinitePi (entry P)

instance table_prob : IsProbabilityMeasure (tableLaw P) := by
  unfold tableLaw
  infer_instance

def rowLaw : Measure (ℤ → Table S) := Measure.infinitePi (fun _ : ℤ => tableLaw P)

instance row_prob : IsProbabilityMeasure (rowLaw P) := by
  unfold rowLaw
  infer_instance

def drawLaw : Measure (Draw S) := ν.prod (rowLaw P)

def seeds : Measure (ℕ → Draw S) := Measure.infinitePi (fun _ : ℕ => drawLaw P ν)

def law : Measure (History ℤ S) := (seeds P ν).map run

variable [IsProbabilityMeasure ν]

instance draw_prob : IsProbabilityMeasure (drawLaw P ν) := by
  unfold drawLaw
  infer_instance

instance seeds_prob : IsProbabilityMeasure (seeds P ν) := by
  unfold seeds
  infer_instance

theorem seeds_map (t : ℕ) :
    (seeds P ν).map (fun e => e t) = drawLaw P ν :=
  Measure.infinitePi_map_eval _ _

/-- The tables at time `t+1` are independent of all draws through `t`. -/
theorem fresh (t : ℕ) :
    IndepFun (fun e : ℕ → Draw S => fun i : ↥(Finset.range (t+1)) => e i.val)
      (fun e => (e (t+1)).2) (seeds P ν) := by
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ => drawLaw P ν)
    (X := fun _ : ℕ => (id : Draw S → Draw S)) (fun _ => measurable_id)
  have hd : Disjoint (Finset.range (t+1)) {t+1} := by simp
  have hf := hi.indepFun_finset _ _ hd (fun i => measurable_pi_apply i)
  let j : ↥({t+1} : Finset ℕ) := ⟨t+1, by simp⟩
  exact hf.comp measurable_id (measurable_snd.comp (measurable_pi_apply j))

variable [MeasurableSingletonClass S] [Fintype S]

theorem measurable_run : Measurable (run (S := S)) := by
  classical
  apply Measurable.of_eval
  intro t
  induction t with
  | zero => exact measurable_fst.comp (measurable_pi_apply 0)
  | succ t ih =>
    apply Measurable.of_eval
    intro x
    have hm (y : ℤ) : Measurable (fun e : ℕ → Draw S => run e t y) :=
      (measurable_pi_apply y).comp ih
    have ht : Measurable (fun e : ℕ → Draw S => (e (t+1)).2 x) :=
      (measurable_pi_apply x).comp (measurable_snd.comp (measurable_pi_apply _))
    exact (measurable_of_countable (fun p : Table S × (S × S × S) => p.1 p.2)).comp
      (ht.prodMk ((hm (x-1)).prodMk ((hm x).prodMk (hm (x+1)))))

instance law_prob : IsProbabilityMeasure (law P ν) :=
  (Measure.isProbabilityMeasure_map_iff measurable_run.aemeasurable).mpr (seeds_prob P ν)

theorem initial : (law P ν).map (fun η => η 0) = ν := by
  unfold law
  rw [Measure.map_map (measurable_pi_apply _) measurable_run]
  change (seeds P ν).map (Prod.fst ∘ fun e : ℕ → Draw S => e 0) = ν
  rw [← Measure.map_map measurable_fst (measurable_pi_apply _), seeds_map]
  exact Measure.fst_prod

theorem starts (ξ : ℤ → S) : ∀ᵐ η ∂law P (Measure.dirac ξ), η 0 = ξ := by
  have h : ∀ᵐ x ∂(law P (Measure.dirac ξ)).map (fun η => η 0), x = ξ := by
    rw [initial]
    exact (ae_dirac_iff (measurableSet_singleton ξ)).mpr rfl
  exact (ae_map_iff (measurable_pi_apply 0).aemeasurable (measurableSet_singleton ξ)).mp h

/-- Any event of the history through time `t` pulls back to an event of the first
`t+1` draws. -/
theorem pullback {t : ℕ} {H : Set (History ℤ S)} (hH : MeasurableSet[past (t+1)] H) :
    ∃ D : Set (↥(Finset.range (t+1)) → Draw S), MeasurableSet D ∧
      run ⁻¹' H = (fun e : ℕ → Draw S => fun i : ↥(Finset.range (t+1)) => e i.val) ⁻¹' D := by
  let pad : (↥(Finset.range (t+1)) → Draw S) → ℕ → Draw S := fun e i =>
    e ⟨min i t, Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))⟩
  have hm : Measurable pad := Measurable.of_eval fun _ => measurable_pi_apply _
  obtain ⟨hmeas, hdep⟩ := MeasurableSet.of_past hH
  refine ⟨(run ∘ pad) ⁻¹' H, (measurable_run.comp hm) hmeas, ?_⟩
  ext e
  let e' := pad (fun i => e i.val)
  have hc (u : ℕ) (hu : u < t+1) : run e u = run e' u := by
    apply run_congr
    intro i hi
    simp [e', pad, min_eq_left (show i ≤ t by omega)]
  exact ⟨hdep _ _ hc, hdep _ _ (fun u hu => (hc u hu).symm)⟩


/-- A finite collection of output tests at one time, conditional on any past event on
which the input triples are known. -/
theorem transition {t : ℕ} {H : Set (History ℤ S)} (hH : MeasurableSet[past (t+1)] H)
    (I : Finset ℤ) (s : ℤ → S)
    (hfix : ∀ η ∈ H, ∀ x ∈ I, η t (x-1) = s (x-1) ∧ η t x = s x ∧ η t (x+1) = s (x+1))
    (B : ℤ → Set S) (hB : ∀ x ∈ I, MeasurableSet (B x)) :
    law P ν ({η | ∀ x ∈ I, η (t+1) x ∈ B x} ∩ H) =
      law P ν H * ∏ x ∈ I, (P (s (x-1)) (s x) (s (x+1))).toMeasure (B x) := by
  let q := fun x => (s (x-1), s x, s (x+1))
  let U (x : ℤ) : Set (Table S) := (fun r => r (q x)) ⁻¹' B x
  have hU (x : ℤ) (hx : x ∈ I) : MeasurableSet (U x) :=
    measurable_pi_apply (q x) (hB x hx)
  let Q := (I : Set ℤ).pi U
  have hQ : MeasurableSet Q := MeasurableSet.pi I.countable_toSet hU
  let row := fun e : ℕ → Draw S => (e (t+1)).2
  have hr : Measurable row := measurable_snd.comp (measurable_pi_apply _)
  have hrow : (seeds P ν).map row = rowLaw P := by
    change (seeds P ν).map (Prod.snd ∘ fun e : ℕ → Draw S => e (t+1)) = _
    rw [← Measure.map_map measurable_snd (measurable_pi_apply _), seeds_map]
    exact Measure.snd_prod
  have hprod : seeds P ν (row ⁻¹' Q) =
      ∏ x ∈ I, (P (s (x-1)) (s x) (s (x+1))).toMeasure (B x) := by
    rw [← Measure.map_apply hr hQ, hrow]
    unfold rowLaw Q
    rw [Measure.infinitePi_pi _ hU]
    apply Finset.prod_congr rfl
    intro x hx
    unfold U tableLaw
    rw [← Measure.map_apply (measurable_pi_apply _) (hB x hx), Measure.infinitePi_map_eval]
    rfl
  let O : Set (History ℤ S) := {η | ∀ x ∈ I, η (t+1) x ∈ B x}
  have ho : MeasurableSet O := by
    simp only [O, Set.ofPred_forall]
    exact I.measurableSet_biInter fun x hx => measurable_coord _ x (hB x hx)
  have heq : run ⁻¹' (O ∩ H) = run ⁻¹' H ∩ row ⁻¹' Q := by
    ext e
    change ((∀ x ∈ I, run e (t+1) x ∈ B x) ∧ run e ∈ H) ↔
      run e ∈ H ∧ ∀ x ∈ I, (e (t+1)).2 x (q x) ∈ B x
    rw [and_comm]
    apply and_congr_right
    intro he
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    obtain ⟨hl, hc, hd⟩ := hfix _ he x hx
    simp only [run, hl, hc, hd, q]
  obtain ⟨D, hD, hd⟩ := pullback hH
  have hm := (MeasurableSet.of_past hH).1
  unfold law
  rw [Measure.map_apply measurable_run (ho.inter hm), Measure.map_apply measurable_run hm,
    heq, hd, ← hprod]
  exact (fresh P ν t).measure_inter_preimage_eq_mul _ _ hD hQ

omit [Fintype S] in
theorem past_window {t : ℕ} {H : Set (History ℤ S)} (h : MeasurableSet[past (t+1)] H)
    (x₀ : ℤ) (n : ℕ) (s : ℤ → S) :
    MeasurableSet[past (t+1)] (H ∩ cyl t (window x₀ n) s) := by
  apply h.inter
  apply measurableSet_past_of_dependsBefore (measurableSet_cyl _ _ _)
  intro η η' he hη x hx
  rw [← he t (by omega)]
  exact hη _ hx

omit [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S] in
theorem fixed_inputs {t : ℕ} {x₀ : ℤ} {n : ℕ} {s : ℤ → S}
    {η : History ℤ S} (h : η ∈ cyl t (window x₀ n) s)
    {x : ℤ} (hl : x₀ < x) (hr : x ≤ x₀ + n) :
    η t (x-1) = s (x-1) ∧ η t x = s x ∧ η t (x+1) = s (x+1) := by
  exact ⟨h _ (Finset.mem_Icc.mpr (by omega)), h _ (Finset.mem_Icc.mpr (by omega)),
    h _ (Finset.mem_Icc.mpr (by omega))⟩

/-- The law exists from every initial probability measure on configurations. -/
theorem trajectory : IsPCATrajectory P (law P ν) := by
  intro t x₀ n o s H hH
  have he := transition P ν (past_window hH x₀ n s)
    (Finset.Icc (x₀+1) (x₀+n)) s (by
      intro η hη x hx
      obtain ⟨hl, hr⟩ := Finset.mem_Icc.mp hx
      exact fixed_inputs hη.2 (by omega) hr) (fun x => {o x})
    (fun _ _ => measurableSet_singleton _)
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at he
  exact he

/-- If each row of the transition matrix gives probability at least `1-ε` to the
prescribed symbol, the trajectory obeys the v1 conditional bound. -/
theorem perturbation {f : Rule S} {ε : ℝ≥0∞}
    (herr : ∀ a b c, 1 - P a b c (f a b c) ≤ ε) :
    GacsPerturbationV1 f ε (law P ν) := by
  intro t x₀ n I hI s H hH
  let B (x : ℤ) := ({f (s (x-1)) (s x) (s (x+1))} : Set S)ᶜ
  have he := transition P ν (past_window hH x₀ n s) I s
    (fun _ hη x hx => fixed_inputs hη.2 (hI x hx).1 (hI x hx).2.le)
    B (fun _ _ => (measurableSet_singleton _).compl)
  have hid : faultyAt f t I ∩ (H ∩ cyl t (window x₀ n) s) =
      {η : History ℤ S | ∀ x ∈ I, η (t+1) x ∈ B x} ∩ (H ∩ cyl t (window x₀ n) s) := by
    ext η
    simp only [Set.mem_inter_iff, faultyAt, Set.mem_ofPred_eq]
    apply and_congr_left
    intro hη
    refine forall_congr' fun x => forall_congr' fun hx => ?_
    obtain ⟨hl, hc, hr⟩ := fixed_inputs hη.2 (hI x hx).1 (hI x hx).2.le
    rw [mem_violSet, Rule.step, hl, hc, hr]
    rfl
  rw [hid, he, mul_comm]
  apply mul_le_mul_left
  rw [← Finset.prod_const]
  apply Finset.prod_le_prod
  intro x _
  unfold B
  rw [prob_compl_eq_one_sub (measurableSet_singleton _),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact herr _ _ _

end Gacs.PCA
