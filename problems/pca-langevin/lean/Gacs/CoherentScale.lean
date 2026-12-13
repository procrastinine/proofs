import Gacs.CutScores
import Gacs.PowerThreshold

/-!
# Coherent perturbations with a power tail in the number of spins

A gate with at most `B^j` incidences is charged on a walk and in a tube
of radius `K*(B+1)^j`. A tube has volume of order length times radius
squared. The diagonal comparison lets us charge the radius on the walk
and its reciprocal in the tube. Thus any power strictly greater than
one suffices.
-/

open Real Gacs.Toom Gacs.Smooth Gacs.Hybrid.Power

noncomputable section

namespace Gacs.Hybrid.Coherent

def growth (B : ℕ) := 8 * ((B:ℝ)+1)

theorem growth_pos (B : ℕ) : 0 < growth B := by unfold growth; positivity

theorem choose_growth {p : ℝ} (hp : 1 < p) :
    ∃ B : ℕ, 16 ≤ B ∧ growth B ≤ (B:ℝ)^p := by
  obtain ⟨B, hb⟩ := exists_nat_gt (max (16:ℝ) ((16:ℝ)^((p-1)⁻¹)))
  obtain ⟨hb, h⟩ := max_lt_iff.mp hb
  have hB : 16 ≤ B := by exact_mod_cast hb.le
  refine ⟨B,hB,?_⟩
  have h₁ := Real.rpow_le_rpow (by positivity) h.le (sub_nonneg.mpr hp.le)
  rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ (by linarith : p-1 ≠ 0),
    Real.rpow_one, Real.rpow_sub (by positivity), Real.rpow_one] at h₁
  unfold growth
  linarith [(le_div_iff₀ (by positivity : 0 < (B:ℝ))).mp h₁]

/-- The top bin, of index `J`, includes every larger operation. -/
def layer (B J k : ℕ) : ℕ :=
  Nat.find (show ∃ j, k ≤ B^j ∨ J ≤ j from ⟨J,Or.inr le_rfl⟩)

theorem layer_le (B J k : ℕ) : layer B J k ≤ J := by
  exact Nat.find_min' _ (Or.inr le_rfl)

theorem layer_spec (B J k : ℕ) : k ≤ B^(layer B J k) ∨ J ≤ layer B J k :=
  Nat.find_spec (show ∃ j, k ≤ B^j ∨ J ≤ j from ⟨J,Or.inr le_rfl⟩)

theorem layer_above {B J k j : ℕ} (he : layer B J k = j+1) : B^j < k := by
  by_contra! hk
  have h : layer B J k ≤ j := Nat.find_min' _ (Or.inl hk)
  omega

theorem reach_nonempty (L : ℕ) (x : Pt) : (reach L x).Nonempty :=
  ⟨{x}, reach_mono (Nat.zero_le L) (by simp [reach])⟩

theorem pick_exists (L : ℕ) (x : Pt) {R : ℕ} (hr : 1 ≤ R) (T : Finset Pt) :
    ∃ V ∈ walkCover L R x, T ∈ reach L x → T ⊆ V := by
  by_cases ht : T ∈ reach L x
  · obtain ⟨V,hv,hs⟩ := walkCover_covers hr ht
    exact ⟨V,hv,fun _ => hs⟩
  · obtain ⟨U,hu⟩ := reach_nonempty L x
    obtain ⟨V,hv,_⟩ := walkCover_covers hr hu
    exact ⟨V,hv,fun h => (ht h).elim⟩

def pick (L : ℕ) (x : Pt) {R : ℕ} (hr : 1 ≤ R) (T : Finset Pt) :=
  (pick_exists L x hr T).choose

theorem pick_mem (L : ℕ) (x : Pt) {R : ℕ} (hr : 1 ≤ R) (T : Finset Pt) :
    pick L x hr T ∈ walkCover L R x := (pick_exists L x hr T).choose_spec.1

theorem pick_sub {L : ℕ} {x : Pt} {R : ℕ} (hr : 1 ≤ R) {T : Finset Pt}
    (ht : T ∈ reach L x) : T ⊆ pick L x hr T :=
  (pick_exists L x hr T).choose_spec.2 ht

variable {Ω : Type*} (r : RecordBound Pt Ω)

/-- The hypothesized per-update power tail and a bound on the number of
tests affected by each operation. -/
structure Tail (p ρ : ℝ) where
  size : ℕ → ℕ
  enough : ∀ (W : Finset Pt) (i : ℕ), r.degree W i ≤ size i
  bound : ∀ u : Pt, ∀ k : ℕ, 1 ≤ k →
    (∑ i ∈ r.near u with k ≤ size i, r.b i) ≤ ρ / (k:ℝ)^p

variable {r} {p ρ : ℝ}
variable {B K L J : ℕ}

def cover (h : Tail r p ρ) (hB : 2 ≤ B) (hK : 1 ≤ K)
    (hJ : L+1 ≤ B^J) (x : Pt) : Cover (Finset Pt) (Finset Pt) where
  family := reach L x
  region j := pick L x (radius_pos B hK j)
  list j := walkCover L (radius B K j) x
  mem j T _ := pick_mem L x (radius_pos B hK j) T
  t j := slope B (j+1)
  pos _ := slope_pos hB _
  anti := antitone_nat_of_succ_le fun n => slope_decreasing hB (n+1)
  cap j := ((B^j:ℕ):ℝ)
  level o := layer B J (h.size o)
  count o T := (r.degree T o:ℝ)
  size o V := (r.degree V o:ℝ)
  fits o T ht := by
    refine ⟨by exact_mod_cast r.degree_mono (pick_sub (radius_pos B hK _) ht) o,
      Nat.cast_le.mpr ?_⟩
    rcases layer_spec B J (h.size o) with h'|h'
    · exact (h.enough T o).trans h'
    · exact (Finset.card_filter_le _ _).trans ((card_le_of_mem_reach ht).trans
        (hJ.trans (Nat.pow_le_pow_right (by omega) h')))
  nonneg _ _ _ := Nat.cast_nonneg _

def group (h : Tail r p ρ) (B J j : ℕ) :=
  r.gates.filter fun o => layer B J (h.size o) = j

theorem near_sum (h : Tail r p ρ) (hB : 2 ≤ B) (hb : growth B ≤ (B:ℝ)^p)
    (hp : 1 < p) (hρ : 0 ≤ ρ) (J j : ℕ) (a : Pt) :
    ∑ o ∈ group h B J j with o ∈ r.near a, r.b o ≤ ρ*growth B / growth B ^ j := by
  have hg := growth_pos B
  let k := cap B j + 1
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => r.nonneg i)).trans
    ((h.bound a k (Nat.succ_pos _)).trans ?_)
  · intro o ho
    obtain ⟨ho,ha⟩ := Finset.mem_filter.mp ho
    have he := (Finset.mem_filter.mp ho).2
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    cases j with
    | zero =>
      have h' : 0 < r.degree {a} o := r.degree_pos.mpr ⟨a, by simp, ha⟩
      exact h'.trans_le (h.enough _ _)
    | succ j => exact layer_above he
  · rw [div_le_div_iff₀ (by unfold k; positivity) (by positivity), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hρ
    cases j with
    | zero =>
      simp only [k, cap, zero_add, Nat.cast_one, Real.one_rpow, mul_one, pow_zero]
      unfold growth; linarith [Nat.cast_nonneg (α := ℝ) B]
    | succ j =>
      rw [pow_succ']
      apply mul_le_mul_of_nonneg_left _ hg.le
      refine (pow_le_pow_left₀ hg.le hb j).trans ?_
      rw [← Real.rpow_mul_natCast (by positivity), mul_comm p,
        Real.rpow_natCast_mul (by positivity)]
      exact Real.rpow_le_rpow (by positivity)
        (by unfold k cap; push_cast; linarith) (by linarith)

theorem volume (h : Tail r p ρ) (hB : 2 ≤ B) (hb : growth B ≤ (B:ℝ)^p)
    (hp : 1 < p) (hρ : 0 ≤ ρ) (J j : ℕ) (V : Finset Pt) :
    ∑ o ∈ group h B J j, (r.degree V o:ℝ) * r.b o ≤ V.card * (ρ*growth B / growth B ^ j) := by
  rw [charge_test r]
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul V
    (fun a => ∑ o ∈ group h B J j with o ∈ r.near a, r.b o)
    _ (fun a _ => near_sum h hB hb hp hρ J j a)

end Gacs.Hybrid.Coherent
