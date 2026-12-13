module

public import Mbl.Jacobi.ProjectionDecay
public import Mbl.Jacobi.PoleProducts

/-!
# Prior decay for exterior responses

Every term in the response at i,j contains a resolvent entry crossing
all bonds between the two sites when they are in the same exterior
interval. Spectral projection decay supplies the required product of
hoppings, and the remaining factors are estimated by partial fractions.
-/

@[expose] public section
noncomputable section

namespace Mbl.Jacobi.Modes

variable {n : ℕ} {A : Chain n} {d : Fin n → ℝ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (S : Modes A) (P : Poles S.e d R) {M L H D : ℝ} {x y i j : ℕ}

local notation "ι" => algebraMap ℝ R

/-- A bound on a projection whose endpoints enclose an interval. -/
def projectionCost (n : ℕ) (M L : ℝ) := L * cost M ^ n * M ^ n

private lemma encloses (hM : Bounded A M) (hL : 0 ≤ L) (h : ∀ a, 1 ≤ L * |S.separation a|)
    (hij : i ≤ j) (hxy : x ≤ y) (hn : j ≤ n) (hy : y ≤ n)
    (he : j ≤ x ∨ y ≤ i) {v w : ℕ} (hv : v = x ∨ v = y) (hw : w = x ∨ w = y) :
    (∀ a, |S.projection i v a| ≤ projectionCost n M L * |A.segment i j|) ∨
    (∀ a, |S.projection j w a| ≤ projectionCost n M L * |A.segment i j|) := by
  have hc := zero_le_one.trans (one_le_cost hM.one)
  rcases he with he | he
  · left
    intro a
    have hjv : j ≤ v := by omega
    refine (S.projection_segment hM hL a (h a) i v).trans ?_
    rw [A.segment_split hij hjv, abs_mul, projectionCost, mul_assoc (L * cost M ^ n), mul_comm (M^n)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (Chain.segment_bound hM (by omega : v ≤ n) _) (abs_nonneg _))
      (by positivity)
  · right
    intro a
    have hwi : w ≤ i := by omega
    rw [show S.projection j w a = S.projection w j a from mul_comm ..]
    refine (S.projection_segment hM hL a (h a) w j).trans ?_
    rw [A.segment_split hwi hij, abs_mul, projectionCost, mul_assoc (L * cost M ^ n)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Chain.segment_bound hM (by omega : i ≤ n) _) (abs_nonneg _))
      (by positivity)

private lemma both_ends (F : R) {b C : ℝ} (hf : P.ProductBound H b F)
    {v w : ℕ} (he : (∀ a, |S.projection i v a| ≤ C) ∨ (∀ a, |S.projection j w a| ≤ C)) :
    |(S.full P).middle P.L F v w i j| ≤ (2*H*n)^2 * b * C := by
  have ha (p q : ℕ) : ∀ a, |S.projection p q a| ≤ 1 :=
    fun a => (S.projection_le p q a).trans (S.amplitude a p)
  rcases he with he | he
  · refine ((hf.mul he).mul (ha j w)).base.trans_eq ?_
    rw [Fintype.card_fin]
    ring
  · refine ((hf.mul (ha i v)).mul he).base.trans_eq ?_
    rw [Fintype.card_fin]
    ring

/-- Cost of one order in the exterior estimate. -/
def responseCost (n k : ℕ) (H D : ℝ) :=
  let F := 2 * H * n
  2 * (F ^ 2 * (F ^ k * (n * D))) +
    k * (F ^ 2 * (F ^ (k-1) * (F * (n * D))))

theorem response_decay (hM : Bounded A M) (hL : 0 ≤ L)
    (h : ∀ a, 1 ≤ L * |S.separation a|) (hg : PoleGap S.e H) (hd : ∀ a, |d a| ≤ D)
    (hij : i ≤ j) (hn : j ≤ n) (hxy : x ≤ y) (hy : y ≤ n)
    (he : j ≤ x ∨ y ≤ i) (k : ℕ) :
    |(S.full P).response P.L x y k i j| ≤
      responseCost n k H D * projectionCost n M L * |A.segment i j| := by
  let F := 2 * H * n
  let b := projectionCost n M L * |A.segment i j|
  have ha (p q : ℕ) : ∀ a, |S.projection p q a| ≤ 1 :=
    fun a => (S.projection_le p q a).trans (S.amplitude a p)
  have hbase := P.transform_bound hg hd (ha x y)
  have hlink : P.ProductBound H (F ^ k * (n * D)) ((S.full P).link x y k) := by
    simpa only [Fintype.card_fin, mul_one, Green.link, full, F] using hbase.pow (ha x x) k
  have hfac : P.ProductBound H (F ^ (k-1) * (F * (n * D))) ((S.full P).factor x y (k-1)) := by
    simpa only [Fintype.card_fin, mul_one, Green.factor, full, F, sq] using
      (hbase.mul (ha x y)).pow (ha x x) (k-1)
  have hmid (v w : ℕ) (hv : v = x ∨ v = y) (hw : w = x ∨ w = y) :
      |(S.full P).middle P.L ((S.full P).link x y k) v w i j| ≤ F^2 * (F^k*(n*D)) * b :=
    S.both_ends P _ hlink (S.encloses hM hL h hij hxy hn hy he hv hw)
  have ht := S.both_ends P _ hfac (S.encloses hM hL h hij hxy hn hy he
    (v := x) (w := x) (Or.inl rfl) (Or.inl rfl))
  have hcor : |(S.full P).middle P.L ((S.full P).correction x y k) x x i j| ≤
      k * (F^2 * (F^(k-1) * (F * (n*D))) * b) := by
    rw [Green.middle, Green.correction, mul_assoc (ι _), mul_assoc (ι _), P.scalar,
      abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  rw [Green.response]
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add
    (hmid x y (Or.inl rfl) (Or.inr rfl)) (hmid y x (Or.inr rfl) (Or.inl rfl)))) hcor).trans_eq ?_)
  unfold responseCost b F
  ring


/-- One common cost for all orders up to q−1. -/
def exteriorCost (n q : ℕ) (M L H D : ℝ) :=
  1 + ∑ k ∈ Finset.range q, responseCost n k H D * projectionCost n M L * cost M ^ n

lemma exteriorCost_one {q : ℕ} (hm : 1 ≤ M) (hL : 0 ≤ L) (hH : 0 ≤ H) (hD : 0 ≤ D) :
    1 ≤ exteriorCost n q M L H D := by
  have hc := zero_le_one.trans (one_le_cost hm)
  have hm' := zero_le_one.trans hm
  apply le_add_of_nonneg_right
  refine Finset.sum_nonneg fun k _ => ?_
  unfold responseCost projectionCost
  dsimp
  positivity

/-- The squared response on the two exterior triangles is small.
All powers of the path weight cancel. -/
theorem exterior_bound (hM : Bounded A M) (hL : 0 ≤ L)
    (h : ∀ a, 1 ≤ L * |S.separation a|) (hg : PoleGap S.e H) (hD : 0 ≤ D) (hd : ∀ a, |d a| ≤ D)
    (hi : 1 ≤ i) (hij : i ≤ j) (hn : j ≤ n) (hxy : x ≤ y) (hy : y ≤ n)
    (he : j ≤ x ∨ y ≤ i) {k q : ℕ} (hk : k < q) {b : ℝ} (hb : 0 ≤ b)
    (ht : (S.full P).Tested P.L x y k b) :
    |(S.full P).response P.L x y k i j| ^ 2 ≤ exteriorCost n q M L H D * b := by
  have hc := zero_le_one.trans (one_le_cost hM.one)
  have hm := zero_le_one.trans hM.one
  have hH := hg.nonneg
  have hp : 0 ≤ projectionCost n M L := by unfold projectionCost; positivity
  have hr (l : ℕ) : 0 ≤ responseCost n l H D := by unfold responseCost; dsimp; positivity
  have hh : ∀ i j, 1 ≤ i → i < j → j ≤ n → j < x ∨ y < i →
      A.commutator ((S.full P).response P.L x y k) i j = 0 := by
    intro i j hi hij hn he
    exact (S.full P).comm_response P.L rfl k hi (by omega) (by omega) hn
      (by omega) (by omega) (by omega) (by omega)
  have ha := Chain.exterior hM hb ht.diag ht.edge hh hi hij hn he
  have hd' := S.response_decay P hM hL h hg hd hij hn hxy hy he k
  refine (Chain.remove_weight ha hd' (mul_nonneg (hr _) hp)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hb
  exact le_add_of_nonneg_of_le zero_le_one
    (Finset.single_le_sum (fun l _ =>
      mul_nonneg (mul_nonneg (hr l) hp) (pow_nonneg hc _)) (Finset.mem_range.mpr hk))

end Mbl.Jacobi.Modes
