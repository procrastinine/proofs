import Kpz.Headline.TraceMixed
import Kpz.Headline.TraceVersion

/-!
# Inserting a fixed list in a marked product

To test the spatial component it suffices to compare a marked product
to an ordinary, fixed positive list. Both become a single rectangular
test after reversing the signs on the fixed list.
-/

noncomputable section

open Real Matrix Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate NNReal ProbabilityTheory

namespace Kpz.Headline.Static

open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock Kpz.Profile.UniformColour.Certificate.Clock.Data
open Kpz.Profile.Gauge Kpz.LaxFamily Angular.RankOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
  [Nonempty X] {D : Cut Ω} {d : ℕ} [NeZero d] [NeZero (d-1)]
  {Q q : Matrix (Fin d) (Fin d) ℂ}
  {F : Ω → Fin (d-1) → ℝ × ℝ → ℂ} {u : SignedLaw X}
  {A P T : Ω → ℝ} {κ : Kernel ℝ Y} [IsMarkovKernel κ]
  {n : ℕ} {S : Setting n d} {hS : IsDefiningSU S}
  {J : JointRows hS q Q κ}

namespace Anchor

variable {m k : ℕ}

lemma disjoint (i : Fin m) (j : Fin k) : Fin.castAdd k i ≠ Fin.natAdd m j := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv
  omega

def first (k : ℕ) (L : List (Fin m)) := L.map (Fin.castAdd k)

def last (M : List (Fin m)) (W : List (Fin k)) :=
  first k M ++ W.map (Fin.natAdd m)

lemma distinct {L M : List (Fin m)} {W : List (Fin k)} (h : (L++M).Nodup)
    (hw : W.Nodup) : (first k L ++ last M W).Nodup := by
  unfold last first
  rw [←List.append_assoc,←List.map_append]
  refine List.nodup_append.mpr ⟨h.map (Fin.castAdd_injective _ _),
    hw.map (Fin.natAdd_injective _ _),?_⟩
  intro i hi j hj
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
  exact disjoint a b

lemma joined {r : Fin m → RowLabel} {s : Fin k → RowLabel}
    (hr : Function.Injective fun i => (r i).v)
    (hs : Function.Injective fun j => (s j).v)
    (hx : ∀ i j, (r i).v ≠ (s j).v) :
    Function.Injective fun i => (Fin.append r s i).v := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · simp only [Fin.append_left]
    exact fun h => congrArg _ (hr h)
  · simp only [Fin.append_left,Fin.append_right]
    exact fun h => (hx _ _ h).elim
  · simp only [Fin.append_left,Fin.append_right]
    exact fun h => (hx _ _ h.symm).elim
  · simp only [Fin.append_right]
    exact fun h => congrArg _ (hs h)

lemma widths {r : Fin m → RowLabel} {s : Fin k → RowLabel}
    (hr : ∀ i, (r i).r ≤ 1) (hs : ∀ j, (s j).r ≤ 1) :
    ∀ i, (Fin.append r s i).r ≤ 1 := by
  intro i
  induction i using Fin.addCases <;> simp [hr,hs]

omit [MeasurableSpace Ω] [NeZero d] [NeZero (d-1)] in
lemma side_first (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ)
    (a : Fin m → Fin (d-1)) (b : Fin k → Fin (d-1))
    (r : Fin m → RowLabel) (s : Fin k → RowLabel) (L : List (Fin m)) (y : Ω) :
    side F (Fin.append a b) (Fin.append r s) (first k L) y = side F a r L y := by
  simp [side,first,List.map_map,Function.comp_def]

omit [MeasurableSpace Ω] [NeZero d] [NeZero (d-1)] in
lemma side_last (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ)
    (a : Fin m → Fin (d-1)) (b : Fin k → Fin (d-1))
    (r : Fin m → RowLabel) (s : Fin k → RowLabel) (M : List (Fin m)) (W : List (Fin k)) (y : Ω) :
    side F (Fin.append a b) (Fin.append r s) (last M W) y =
      side F a r M y * side F b s W y := by
  simp [side,first,last,List.map_map,Function.comp_def]

def word (B : Board d) (F : Ω → Fin (d-1) → ℝ × ℝ → ℂ) :=
  signal (fun y => F y 0) B.s B.L

omit [NeZero d] [NeZero (d-1)] in
lemma product (h : Measurement u F A P T) (s : Sample X) (y : Ω) :
    sampleProduct (h.G y) s =
      side F (sampleMarks h.index s) (sampleMarks u.l s) (positiveList u.B u.P s) y *
      conj (side F (sampleMarks h.index s) (sampleMarks u.l s) (negativeList u.B u.P s) y) := by
  let w (i : Fin s.1) := F y (h.index (s.2 i.val))
    ((u.l (s.2 i.val)).r,(u.l (s.2 i.val)).v)
  let L := positiveList u.B u.P s
  let M := negativeList u.B u.P s
  obtain ⟨hl,hm,_⟩ := List.nodup_append.mp (signedLists_nodup u.B u.P s)
  have hs (W : List (Fin s.1)) (hw : W.Nodup) :
      side F (sampleMarks h.index s) (sampleMarks u.l s) W y =
      ∏ i : Fin s.1, if i ∈ W then w i else 1 := by
    rw [← Finset.prod_filter]
    have hv : Finset.univ.filter (fun i => i ∈ W) = W.toFinset := by ext; simp
    rw [hv,List.prod_toFinset _ hw]
    rfl
  rw [sampleProduct,←Fin.prod_univ_eq_prod_range,hs L hl,hs M hm,map_prod,
    ←Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hb : s.2 i.val ∈ u.B
  · by_cases hp : s.2 i.val ∈ u.P
    · simp [L,M,w,hb,hp,mem_positiveList,mem_negativeList,h.forward _ hb hp y]
    · simp [L,M,w,hb,hp,mem_positiveList,mem_negativeList,h.backward _ hb hp y]
  simp [L,M,hb,mem_positiveList,mem_negativeList,h.skipped _ hb y]

omit [NeZero (d-1)] in
lemma detour {a b c : ℂ} (hb : ‖b‖ = 1) :
    ‖a - b*c‖ = ‖a*conj b-c‖ := by
  have he : b*conj b = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hb]; norm_num
  rw [←mul_one ‖a-b*c‖,←show ‖conj b‖ = 1 by rw [Complex.norm_conj,hb],←norm_mul,
    sub_mul,mul_comm b c,mul_assoc,he,mul_one]

lemma distance_word (h : Measurement u F A P T) (hu : ∀ y i z, ‖F y i z‖ = 1)
    (s : Sample X) (B : Board d) (y : Ω) :
    distance F (Fin.append (sampleMarks h.index s) (fun _ : Fin B.count => 0))
      (Fin.append (sampleMarks u.l s) B.s)
      (first B.count (positiveList u.B u.P s)) (last (negativeList u.B u.P s) B.L) y =
      ‖sampleProduct (h.G y) s-word B F y‖^2 := by
  have hn := distinct (signedLists_nodup u.B u.P s) (List.nodup_append.mp B.rect.distinct).1
  rw [distance_side hu _ _ hn,side_first,side_last,detour (side_unit hu _ _ _ _),product h]
  rfl

end Anchor

end Kpz.Headline.Static
