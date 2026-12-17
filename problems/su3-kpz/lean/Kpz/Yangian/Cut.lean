import Kpz.Yangian.OpenChain

/-!
# Which ordered pairs cross a cut?

The commutator of a partial spin with the ordered charge keeps only pairs
on opposite sides of the cut. Summing over Lie directions then produces
the adjoint Casimir times the scalar product of the two partial spins.
This operator identity relates the current overlap to susceptibility.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax

namespace Kpz.Yangian

variable {d n N : ℕ} {G : LieAlg N} (V : Rep G (Fin d))

/-- Spin strictly to the left of site `k`. -/
def left (k : Fin n) (q : One d) := ∑ x ∈ Iio k, loc x q

/-- Spin from site `k` to the right boundary, including site `k`. -/
def right (k : Fin n) (q : One d) := ∑ x ∈ Ici k, loc x q

/-- The split Casimir embedded at two specified sites. -/
def sites (x y : Fin n) := ∑ a, loc x (V.T a) * loc y (V.T a)

lemma ad_loc (x : Fin n) (p q : One d) : adM (loc x p) (loc x q) = loc x (adM p q) := by
  rw [ad_apply, ad_apply, loc_mul_loc, loc_mul_loc, loc_sub]

lemma ad_left_loc (k x : Fin n) (p q : One d) :
    adM (left k p) (loc x q) = if x < k then loc x (adM p q) else 0 := by
  have hs : ∀ i, loc i p * loc x q - loc x q * loc i p =
      if i = x then loc x (adM p q) else 0 := by
    intro i
    split_ifs with hi
    · subst i
      exact ad_loc x p q
    · exact sub_eq_zero.mpr (loc_comm hi _ _)
  simp only [left, ad_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, hs,
    sum_ite_eq', mem_Iio]

lemma ad_simul_loc (x y : Fin n) (hxy : x ≠ y) (p q : One d) :
    adM (loc x p + loc y p) (loc x q) = loc x (adM p q) := by
  rw [← ad_loc, ad_apply, ad_apply, add_mul, mul_add, loc_comm hxy.symm]
  abel

lemma sites_comm_T {x y : Fin n} (hxy : x ≠ y) (a : Fin N) :
    (loc x (V.T a) + loc y (V.T a)) * sites V x y =
      sites V x y * (loc x (V.T a) + loc y (V.T a)) := by
  have hr : ∀ q : One d, adM (loc x (V.T a) + loc y (V.T a)) (loc y q) =
      loc y (adM (V.T a) q) := by
    intro q
    rw [add_comm]
    exact ad_simul_loc y x hxy.symm _ _
  rw [← sub_eq_zero, ← ad_apply, sites]
  simp only [map_sum, ad_mul, ad_simul_loc x y hxy, hr]
  simp only [ad_apply, V.comm, loc_smul, loc_sum, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, smul_sum, smul_smul, Finset.sum_add_distrib]
  exact antisymm_contraction (G := G) a (fun b c => loc x (V.T b) * loc y (V.T c))

lemma sites_comm_act {x y : Fin n} (hxy : x ≠ y) (v : Fin N → ℝ) :
    (loc x (V.act v) + loc y (V.act v)) * sites V x y =
      sites V x y * (loc x (V.act v) + loc y (V.act v)) := by
  unfold Rep.act
  rw [loc_sum, loc_sum, ← Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by
    rw [loc_smul, loc_smul, ← smul_add, smul_mul_assoc, mul_smul_comm, sites_comm_T V hxy]

lemma sites_ad {x y : Fin n} (hxy : x ≠ y) (q : One d) :
    adM (sites V x y) (loc x q) =
      ∑ a, loc x (adM (V.T a) q) * loc y (V.T a) := by
  rw [ad_apply, sites, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← ad_loc, ad_apply, sub_mul, mul_assoc, loc_comm hxy.symm, ← mul_assoc, ← mul_assoc]

/-- Equivalently, the charge is a sum of commutators with the pair couplings. -/
theorem ordered_eq_sites (q : One d) (n : ℕ) :
    ordered V q n = -Complex.I • ∑ y : Fin n, ∑ x ∈ Iio y, adM (sites V x y) (loc x q) := by
  unfold ordered
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x hx => (sites_ad V (ne_of_lt (mem_Iio.mp hx)) q).symm

lemma left_comm_sites {x y k : Fin n} (hxy : x < y) (hyk : y < k) (v : Fin N → ℝ) :
    left k (V.act v) * sites V x y = sites V x y * left k (V.act v) := by
  rw [← sub_eq_zero, ← ad_apply]
  have he : adM (left k (V.act v)) (sites V x y) =
      adM (loc x (V.act v) + loc y (V.act v)) (sites V x y) := by
    simp only [sites, map_sum, ad_mul, ad_left_loc, ite_eq_left hyk,
      ite_eq_left (hxy.trans hyk), ad_simul_loc x y hxy.ne]
    rw [add_comm (loc x (V.act v))]
    simp only [ad_simul_loc y x hxy.ne']
  rw [he]
  exact ad_eq_zero (sites_comm_act V hxy.ne v)

/-- A pair has a nonzero contribution only when it straddles the cut. -/
theorem cut_pair {x y : Fin n} (hxy : x < y) (k : Fin n) (v : Fin N → ℝ) :
    adM (left k (V.act v)) (adM (sites V x y) (loc x (V.act v))) =
      if x < k ∧ k ≤ y then
        ∑ a, loc x (adM (V.act v) (adM (V.T a) (V.act v))) * loc y (V.T a)
      else 0 := by
  by_cases hy : y < k
  · rw [ite_eq_right (by omega), ad_comm (left_comm_sites V hxy hy v),
      ad_left_loc, ite_eq_left (hxy.trans hy), ad_apply (V.act v), sub_self, loc_zero, map_zero]
  rw [sites_ad V hxy.ne]
  by_cases hx : x < k
  · simp only [map_sum, ad_mul, ad_left_loc, ite_eq_left hx, ite_eq_right hy,
      mul_zero, add_zero, ite_eq_left (And.intro hx (le_of_not_gt hy))]
  simp only [map_sum, ad_mul, ad_left_loc, ite_eq_right hx, ite_eq_right hy, zero_mul,
    mul_zero, add_zero, sum_const_zero, ite_eq_right (not_and_of_not_left _ hx)]

theorem cut_expand (k : Fin n) (v : Fin N → ℝ) :
    Complex.I • (left k (V.act v) * ordered V (V.act v) n -
      ordered V (V.act v) n * left k (V.act v)) =
      ∑ a, left k (adM (V.act v) (adM (V.T a) (V.act v))) * right k (V.T a) := by
  rw [← ad_apply, ordered_eq_sites, map_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg,
    one_smul, map_sum]
  let F (x y : Fin n) (a : Fin N) :=
    loc x (adM (V.act v) (adM (V.T a) (V.act v))) * loc y (V.T a)
  have hstep : ∀ y : Fin n, adM (left k (V.act v))
      (∑ x ∈ Iio y, adM (sites V x y) (loc x (V.act v))) =
      if k ≤ y then ∑ x ∈ Iio k, ∑ a, F x y a else 0 := by
    intro y
    rw [map_sum, Finset.sum_congr rfl (fun x hx => cut_pair V (mem_Iio.mp hx) k v)]
    by_cases hy : k ≤ y
    · rw [ite_eq_left hy]
      have hf : (Iio y).filter (fun x => x < k ∧ k ≤ y) = Iio k := by
        ext i
        simp only [mem_filter, mem_Iio]
        omega
      rw [← Finset.sum_filter, hf]
    · simp [hy]
  simp_rw [hstep]
  have hh : univ.filter (fun y => k ≤ y) = Ici k := by ext; simp
  rw [← Finset.sum_filter, hh]
  simp only [left, right, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun a y => ∑ x ∈ Iio k, F x y a)]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact Finset.sum_comm

/-- Summing the crossing pairs over spin directions contracts their
structure constants to the adjoint Casimir. -/
theorem cut_contraction (k : Fin n) :
    (∑ b, Complex.I • (left k (V.T b) * ordered V (V.T b) n -
        ordered V (V.T b) n * left k (V.T b))) =
      -(G.Cadj : ℂ) • ∑ a, left k (V.T a) * right k (V.T a) := by
  have step (b : Fin N) := cut_expand V k (Pi.single b 1)
  simp only [V.act_single] at step
  simp_rw [step]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, ← smul_mul_assoc]
  congr 1
  have hcas : (∑ b, adM (V.T b) (adM (V.T a) (V.T b))) = -(G.Cadj : ℂ) • V.T a := by
    have hs : ∀ b, adM (V.T a) (V.T b) = -adM (V.T b) (V.T a) :=
      fun b => by rw [ad_apply, ad_apply, neg_sub]
    simp_rw [hs, map_neg]
    rw [Finset.sum_neg_distrib, neg_smul, ← V.cas_T]
    rfl
  unfold left
  rw [Finset.sum_comm, Finset.smul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← loc_sum, hcas, loc_smul]

end Kpz.Yangian
