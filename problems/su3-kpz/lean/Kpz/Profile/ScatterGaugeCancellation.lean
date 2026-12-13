import Kpz.Profile.ScatterGaugeConservation
import Kpz.Profile.ScatterClassical

/-!
# Cancellation of common factors in two observations

Suppose two orders of a word are coupled by refactorization. To
compare charges to the right of two cuts, first put the common labels
at the right in both lists. Their contributions then agree pointwise.
The remaining mean square difference is precisely the two-list cost.
-/
noncomputable section
set_option linter.unusedSectionVars false
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace Kpz.Profile.Gauge
open Scatter

variable {d ι : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] {a : ι → RowLabel}
  {L M A B X Y S Z : List ι} {q : Matrix d d ℂ}
  {ν : ι → Measure (Plane d)} [∀ i, IsProbabilityMeasure (ν i)]
  {T V : (ι → Plane d) → ι → Plane d}

lemma normalize_cut (hν : Invariant ν) (hs : Separated a (A ++ L))
    (hA : A.Perm B) (hL : L.Perm M) (ht : trace q = 0) :
    ∃ T : (ι → Plane d) → ι → Plane d,
      Reorders a (A ++ L) (B ++ M) T ∧
      MeasurePreserving T (Measure.pi ν) (Measure.pi ν) ∧
      ∀ p, charge a q M (T p) = charge a q L p := by
  obtain ⟨F,hF,_,hf,_⟩ := permute_exists ν hν hA (List.pairwise_append.mp hs).1
  obtain ⟨G,hG,_,hg,_⟩ := permute_exists ν hν hL hs.drop_prefix
  have hp := with_suffix hF hs
  exact ⟨G ∘ F,(hG.prefix B (hs.perm hp.perm)).comp hp,hg.comp hf,fun p =>
    (conserve_charge hG ht (F p)).trans (charge_congr (suffix_fixed hF hs p))⟩

structure Common (A L B M X Y S Z : List ι) : Prop where
  first_left : A.Perm (Z ++ X)
  first_right : L.Perm (Y ++ S)
  last_left : B.Perm (Z ++ Y)
  last_right : M.Perm (X ++ S)

lemma Common.separated (h : Common A L B M X Y S Z) (hs : Separated a (A ++ L)) :
    Separated a ((X ++ Y) ++ S) := by
  have e := hs.perm (h.first_left.append h.first_right)
  rw [List.append_assoc,← List.append_assoc X] at e
  exact e.drop_prefix

theorem common_cancel (hν : Invariant ν) (h : Common A L B M X Y S Z)
    (hs : Separated a (A ++ L)) (ht : trace q = 0)
    (hT : Reorders a (A ++ L) (B ++ M) T) (hV : Reorders a (X ++ Y) (Y ++ X) V) :
    ∃ F : (ι → Plane d) → ι → Plane d,
      MeasurePreserving F (Measure.pi ν) (Measure.pi ν) ∧
      ∀ p, charge a q M (T p) - charge a q L p =
        charge a q X (V (F p)) - charge a q Y (F p) := by
  obtain ⟨F,hF,hf,ef⟩ := normalize_cut hν hs h.first_left h.first_right ht
  obtain ⟨G,hG,_,eg⟩ := normalize_cut hν (hs.perm hT.perm) h.last_left h.last_right ht
  have hw := h.separated hs
  have hv := with_suffix hV hw
  have hn : Separated a (Z ++ ((X ++ Y) ++ S)) := by
    simpa only [List.append_assoc] using hs.perm hF.perm
  have hr : Reorders a ((Z ++ X) ++ (Y ++ S)) ((Z ++ Y) ++ (X ++ S)) V := by
    simpa only [List.append_assoc] using hv.prefix Z hn
  have he := (hG.comp hT).unique hs (hr.comp hF)
  refine ⟨F,hf,fun p => ?_⟩
  have hp : G (T p) = V (F p) := congrFun he p
  rw [← eg (T p),← ef p,hp,charge_append,charge_append,
    charge_congr (a := a) (q := q) (suffix_fixed hV hw (F p)),add_sub_add_right_eq_sub]

lemma continuous_charge (a : ι → RowLabel) (q : Matrix d d ℂ) (L : List ι) :
    Continuous (charge a q L) := by
  induction L with
  | nil => exact continuous_const
  | cons i L ih =>
    change Continuous (fun p => (a i).r * (trace (q * (p i).val)).re + charge a q L p)
    exact (continuous_const.mul (Complex.continuous_re.comp
      (continuous_const.matrix_mul (continuous_apply i).subtype_val).matrix_trace)).add ih

theorem common_cost (hν : Invariant ν) (h : Common A L B M X Y S Z)
    (hs : Separated a (A ++ L)) (ht : trace q = 0)
    (hT : Reorders a (A ++ L) (B ++ M) T) (hV : Reorders a (X ++ Y) (Y ++ X) V) :
    classicalCost ν a q M L T = classicalCost ν a q X Y V := by
  have hv := (List.pairwise_append.mp (h.separated hs)).1
  obtain ⟨W,hW,hc,_⟩ := permute_exists ν hν hV.perm hv
  rw [← hV.unique hv hW] at hc
  obtain ⟨F,hF,he⟩ := common_cancel hν h hs ht hT hV
  have hi := (((continuous_charge a q X).comp hc).sub (continuous_charge a q Y)).pow 2
  have him := integral_map (μ := Measure.pi ν) hF.measurable.aemeasurable
    hi.aestronglyMeasurable
  rw [hF.map_eq] at him
  unfold classicalCost
  simp_rw [he]
  exact congrArg (fun t : ℝ => t/2) him.symm

theorem common_planeCost {e : ℕ} [NeZero e] {q : Matrix (Fin e) (Fin e) ℂ}
    {T : (ι → Plane (Fin e)) → ι → Plane (Fin e)} (b : ι → ℕ)
    (h : Common A L B M X Y S Z) (hs : Separated a (A ++ L)) (ht : trace q = 0)
    (hT : Reorders a (A ++ L) (B ++ M) T) :
    classicalCost (planeLaws e b) a q M L T = planeCost b q X Y a := by
  have hxy : Separated a (X ++ Y) := (List.pairwise_append.mp (h.separated hs)).1
  rw [planeCost_eq _ _ _ _ hxy]
  exact common_cost (planeLaws_invariant _ _) h hs ht hT (orderPlanes_spec _ _ _ hxy)

end Kpz.Profile.Gauge
