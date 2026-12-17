import Kpz.YangianRange.OrderedBilinear
import Kpz.YangianRange.Projected

/-!
# Separate conservation on two sides of a gap

If an invariant observable has no component occupying both sides
of a cut then it commutes with the spin on each side separately.
The mixed double commutator vanishes, and total spin conservation
turns this into a vanishing square of one Hermitian derivation.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block

variable {N d m n L r o : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}

variable {Z : Obs d L} {i j : Fin L}

omit [NeZero d] in
lemma ends_mixed (hne : i ≠ j) (he : endsPart i j Z = 0) (A B : One d) :
    adM (loc i A) (adM (loc j B) Z) = 0 := by
  have hz : (siteMU j).ptr (occupied i Z) = occupied i Z := by
    rw [endsPart_apply,occupied_apply j,sub_eq_zero] at he
    exact he.symm
  have hj : (siteMU j).Comm (occupied i Z) := hz ▸ (siteMU j).comm_ptr (occupied i Z)
  have hi := (siteMU i).comm_ptr Z
  have hh : adM (loc i A) (adM (loc j B) ((siteMU i).ptr Z)) = 0 := by
    rw [ad_comm (comm_loc_iff _ (comm_loc_of_ne hne A) B),
      ad_eq_zero (comm_loc_iff _ hi A).symm,map_zero]
  have hc := congrArg (adM (loc i A)) (ad_eq_zero (comm_loc_iff _ hj B).symm)
  rw [occupied_apply,map_sub,map_sub,hh,sub_zero,map_zero] at hc
  exact hc

omit [NeZero d] in
lemma herm_double {A : Obs d L} (ha : Aᴴ = A) (hh : adM A (adM A Z) = 0) :
    adM A Z = 0 := by
  apply eq_zero_of_re_ntr_conjTranspose_mul_self
  rw [show (adM A Z)ᴴ = -adM A Zᴴ by
      rw [ad_apply,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,ha,ad_apply,neg_sub],
    Matrix.neg_mul,← zero_sub,ntr_sub,ntr_zero,ntr_ad,hh,Matrix.mul_zero,ntr_zero,
    neg_zero,sub_zero,Complex.zero_re]

omit [NeZero d] in
lemma sum_ad_left (S : Finset (Fin L)) (A : Fin L → Obs d L) (Z : Obs d L) :
    adM (∑ i ∈ S, A i) Z = ∑ i ∈ S, adM (A i) Z := by
  rw [ad_skew,map_sum,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => (ad_skew _ _).symm

omit [NeZero d] in
theorem separate_spin (hs : SpinInvariant V Z) (S : Finset (Fin L))
    (he : ∀ i ∈ S, ∀ j ∉ S, endsPart i j Z = 0) {A : One d} (ha : A ∈ lieImage V) :
    adM Z (∑ i ∈ S, loc i A) = 0 := by
  have h (a : Fin N) : adM Z (∑ i ∈ S, loc i (V.T a)) = 0 := by
    let f (i : Fin L) := loc i (V.T a)
    have hc : adM (∑ i ∈ S, f i) (adM (∑ j ∈ Sᶜ, f j) Z) = 0 := by
      rw [sum_ad_left S]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [sum_ad_left,map_sum]
      exact Finset.sum_eq_zero fun j hj => ends_mixed
        (by rintro rfl; exact (mem_compl.mp hj) hi) (he i hi j (mem_compl.mp hj)) _ _
    have hz := ad_eq_zero (hs a).eq
    rw [sumSpin,← sum_add_sum_compl S,map_add,ad_skew Z,ad_skew Z,
      ← neg_add,neg_eq_zero] at hz
    have he' : adM (∑ j ∈ Sᶜ, f j) Z = -adM (∑ i ∈ S, f i) Z :=
      eq_neg_iff_add_eq_zero.mpr ((add_comm _ _).trans hz)
    rw [he',map_neg,neg_eq_zero] at hc
    rw [ad_skew,herm_double _ hc,neg_zero]
    simp only [f,conjTranspose_sum,conjTranspose_loc,V.herm]
  obtain ⟨v,rfl⟩ := ha
  simp only [Rep.lc_apply,loc_sum,loc_smul]
  rw [Finset.sum_comm,map_sum]
  exact Finset.sum_eq_zero fun a _ => by rw [← Finset.smul_sum,map_smul,h,smul_zero]


omit [NeZero d] in
lemma probe_pair (i : Fin L) (P A B : One d) :
    adM (loc i P) (pairSum d L A B) =
      adM (loc i P) (loc i A) * (∑ y ∈ Ioi i, loc y B) +
      (∑ x ∈ Iio i, loc x A) * adM (loc i P) (loc i B) := by
  classical
  have he (j : Fin L) (X : One d) : adM (loc i P) (loc j X) =
      if i = j then loc i (adM P X) else 0 := by
    split
    · subst j; rw [ad_apply,ad_apply,loc_sub,loc_mul_loc,loc_mul_loc]
    exact ad_eq_zero (comm_loc_iff _ (comm_loc_of_ne (by assumption) P) X)
  rw [pairSum_apply,map_sum]
  simp only [ad_mul,map_sum,he,Finset.sum_add_distrib,Finset.sum_ite_eq,mem_Iio,
    ite_mul,Matrix.zero_mul,mul_ite,Matrix.mul_zero]
  rw [ite_eq_left (mem_univ i),← Finset.sum_filter,← Finset.mul_sum,ite_true,ite_true,
    show univ.filter (fun j => i < j) = Ioi i by ext; simp]

omit [NeZero d] in
lemma commutes_across (hs : SpinInvariant V Z) (hi : ∀ P, Commute Z (loc i P))
    (he : ∀ j k : Fin L, j ≤ i → i ≤ k → endsPart j k Z = 0)
    {A B : One d} (ha : A ∈ lieImage V) (hb : B ∈ lieImage V) (P : One d) :
    Commute (adM Z (pairSum d L A B)) (loc i P) := by
  have hl : adM Z (∑ j ∈ Iio i, loc j A) = 0 :=
    separate_spin hs _ (fun j hj k hk => he j k (mem_Iio.mp hj).le
      (le_of_not_gt fun h => hk (mem_Iio.mpr h))) ha
  have hr : adM Z (∑ k ∈ Ioi i, loc k B) = 0 := by
    refine separate_spin hs _ (fun k hk j hj => ?_) hb
    rw [endsPart_swap (show k ≠ j by rintro rfl; exact hj hk)]
    exact he j k (le_of_not_gt fun h => hj (mem_Ioi.mpr h)) (mem_Ioi.mp hk).le
  have hx (Q : One d) : adM Z (adM (loc i P) (loc i Q)) = 0 := by
    rw [ad_comm (hi P).eq,ad_eq_zero (hi Q).eq,map_zero]
  apply Commute.symm
  rw [commute_iff_eq,← sub_eq_zero,← ad_apply,ad_comm (hi P).symm.eq,probe_pair,map_add,
    ad_mul,ad_mul,hl,hr,hx,hx]
  simp

omit [NeZero d] in
lemma ordered_across (hs : SpinInvariant V Z) (hi : ∀ P, Commute Z (loc i P))
    (he : ∀ j k : Fin L, j ≤ i → i ≤ k → endsPart j k Z = 0)
    {A : One d} (ha : A ∈ lieImage V) (P : One d) :
    Commute (adM Z (ordered V A L)) (loc i P) := by
  rw [ordered_pairSum,map_smul,map_sum]
  exact (Commute.sum_left _ _ _ fun a _ =>
    commutes_across hs hi he (lieImage_ad (spin_mem V a) ha) (spin_mem V a) P).smul_left _

end Kpz.Yangian.Range
