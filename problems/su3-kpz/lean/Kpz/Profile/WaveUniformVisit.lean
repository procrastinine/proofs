import Kpz.Profile.WaveUniformCellGap

/-!
# Reaching a prescribed set of labels

We fix one input ordering of all labels. For any list without
repetitions there is a measure-preserving path ending in that
list, read as a suffix. A vertex can therefore be evaluated on
a single probability space for all the lists at once.
-/

noncomputable section

open Matrix Real MeasureTheory Kpz.Profile.Scatter
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

open Square.Rotation Groups

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : Ω → ι → Line n} {U V : Ω → RotationGroup n}
  {L : List ι} {i : ι} {R : ℝ} {s : ι → RowLabel}

def allLabels (ι : Type) [Fintype ι] : List ι := (Finset.univ : Finset ι).toList

lemma allLabels_separated (hi : Function.Injective fun i => (s i).v) :
    Separated s (allLabels ι) :=
  (Finset.nodup_toList _).imp (fun h₁ h₂ => h₁ (hi h₂))

lemma suffix_order (hd : L.Nodup) : ∃ A, (allLabels ι).Perm (A++L) := by
  classical
  let A := (allLabels ι).filter fun i => i ∉ L
  have ht : (allLabels ι).Nodup := Finset.nodup_toList _
  have hA : (A++L).Nodup := List.nodup_append.mpr
    ⟨ht.filter _,hd,fun i h j hj e => by
      have h₁ : i ∉ L := by simpa [A,allLabels] using h
      exact h₁ (e.symm ▸ hj)⟩
  exact ⟨A,(List.perm_ext_iff_of_nodup ht hA).mpr fun i => by
    by_cases h : i ∈ L <;> simp [A,allLabels,h]⟩

structure Visit (n : ℕ) [NeZero n] (s : ι → RowLabel) (L : List ι) where
  before : List ι
  change : (ι → Line n) → ι → Line n
  order : Reorders s (allLabels ι) (before++L) change
  uniform : MeasurePreserving change (ArrayLaw n ι) (ArrayLaw n ι)

namespace Visit

theorem exists_path (n : ℕ) [NeZero n] (hi : Function.Injective fun i => (s i).v)
    (hd : L.Nodup) : Nonempty (Visit n s L) := by
  classical
  obtain ⟨A,ha⟩ := suffix_order hd
  have hν : Invariant (fun _ : ι => lineLaw n) := fun _ => orbitLaw_invariant _
  obtain ⟨T,hT,_,ht,_⟩ := permute_exists _ hν ha (allLabels_separated hi)
  exact ⟨⟨A,T,hT,ht⟩⟩

def path (n : ℕ) [NeZero n] (hi : Function.Injective fun i => (s i).v)
    (hd : L.Nodup) := Classical.choice (exists_path n hi hd)

lemma draw (T : Visit n s L) (h : Draw μ p U V) : Draw μ (T.change ∘ p) U V :=
  (T.uniform.prod (MeasurePreserving.id _)).comp h

lemma product_start {A B : List ι} (T : Visit n s (A++B)) (a : ι → Line n) (z : ℂ) :
    product s (allLabels ι) a z = product s ((T.before++A)++B) (T.change a) z := by
  rw [List.append_assoc,T.order.factors]

lemma product_cross {B M : List ι} (T : Visit n s ((L++M)++B)) (D : Rectangle n s L M)
    (hd : ((L++M)++B).Nodup) (a : ι → Line n) (z : ℂ) :
    product s (allLabels ι) a z =
      product s ((T.before++M)++(L++B)) (D.map (T.change a)) z := by
  have hq : (T.before++((L++M)++B)).Nodup :=
    T.order.perm.nodup (Finset.nodup_toList _)
  let b := T.change a
  have ha : ∀ i ∈ T.before, D.map b i = b i := fun i hi => D.order.fixed b i
    (fun hj => (List.nodup_append.mp hq).2.2 i hi i (List.mem_append_left _ hj) rfl)
  have hb : ∀ i ∈ B, D.map b i = b i := fun i hi => D.order.fixed b i
    (fun hj => (List.nodup_append.mp hd).2.2 i hj i hi rfl)
  rw [List.append_assoc,← List.append_assoc M L B,← T.order.factors a z,
    product_append s T.before _,product_append s (L++M) B,
    product_append s T.before _,product_append s (M++L) B,
    D.order.factors,product_congr _ ha,product_congr _ hb]

end Visit

variable (hs : ∀ i, Small R (s i)) (hi : Function.Injective fun i => (s i).v)
  (w : ℂ) (j : Fin n)

open scoped _root_.Classical in
def vertex (L : List ι) (q : Trial n ι) :=
  if hd : L.Nodup then logCut hs w j L ((Visit.path n hi hd).change q.1,q.2) else 0

lemma vertex_read {A B : List ι} (hr : 0 < R) (hw : ‖w‖ ≤ 1) (hd : B.Nodup)
    (q : Trial n ι) (a : ι → Line n)
    (he : ∀ z, product s (allLabels ι) q.1 z = product s (A++B) a z) :
    vertex hs hi w j B q = logCut hs w j B (a,q.2) := by
  let T := Visit.path n hi hd
  have hv := rail_suffix hs ((allLabels_separated hi).perm T.order.perm) (List.Perm.refl B)
    (fun z => (T.order.factors q.1 z).trans (he z)) hr w hw
  rw [vertex,dite_eq_left hd]
  change logCut hs w j B (T.change q.1,q.2) = _
  simp only [logCut,hv]

lemma vertex_perm {M : List ι} (hr : 0 < R) (hw : ‖w‖ ≤ 1) (hd : L.Nodup)
    (hp : L.Perm M) (q : Trial n ι) :
    vertex hs hi w j L q = vertex hs hi w j M q := by
  rw [vertex,vertex,dite_eq_left hd,dite_eq_left (hp.nodup hd)]
  exact logCut_vertex hs w j (allLabels_separated hi) (Visit.path n hi hd).order
    (Visit.path n hi (hp.nodup hd)).order hp hr hw q

lemma vertex_across {B M : List ι} (hr : 0 < R) (hw : ‖w‖ ≤ 1)
    (D : Rectangle n s L M) (hd : ((L++M)++B).Nodup)
    (T : Visit n s ((L++M)++B)) (q : Trial n ι) :
    vertex hs hi w j (L++B) q - vertex hs hi w j (M++B) q =
      edgeGap hs w j D B (T.change q.1,q.2) := by
  have hm : (M++B).Nodup := by rw [List.append_assoc] at hd; exact hd.of_append_right
  have hl : (L++B).Nodup := by
    have h₁ := (List.Perm.append_right B (List.perm_append_comm (l₁:=L) (l₂:=M))).nodup hd
    rw [List.append_assoc] at h₁
    exact h₁.of_append_right
  have hq z : product s (allLabels ι) q.1 z = product s ((T.before++L)++(M++B)) (T.change q.1) z := by
    rw [List.append_assoc,← List.append_assoc L M B,T.order.factors]
  rw [vertex_read hs hi w j hr hw hl q _ (T.product_cross D hd q.1),
      vertex_read hs hi w j hr hw hm q _ hq]
  rfl

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
