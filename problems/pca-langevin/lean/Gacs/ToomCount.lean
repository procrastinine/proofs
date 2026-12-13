import Gacs.ToomDomination
import Gacs.Statements

/-!
# Counting explanations by their rooted trees

An explanation web with `l` edges can be encoded by a plane rooted tree
with `l` edges and one of at most thirteen directions for each edge.
The parent step on a return traversal is determined. Counting just
these data gives the quadratic error remainder in `toom_nec_quadratic`.
It also suffices for the numerical series in `ToomNECProductBounded`.
-/

open MeasureTheory
open scoped ENNReal

namespace Gacs
namespace Toom

/-- The first branch from `p` leads to a tree at `q`, with the remaining
branches again at `p`. Multiple occurrences of a vertex are allowed. -/
inductive Rooted : Pt → ℕ → Set Pt → Prop
  | leaf (p : Pt) : Rooted p 0 {p}
  | join {p q : Pt} {l m : ℕ} {S T : Set Pt} :
      q ∈ nbrs p → Rooted q l S → Rooted p m T → Rooted p (l + m + 1) (S ∪ T)

theorem Rooted.graft {p q : Pt} {l m : ℕ} {S T : Set Pt}
    (h : Rooted p l S) (hq : q ∈ S) (g : Rooted q m T) :
    Rooted p (l + m) (S ∪ T) := by
  induction h with
  | leaf p =>
    have he : q = p := hq
    subst q
    have hp : p ∈ T := by
      induction g with
      | leaf => exact rfl
      | join _ _ _ _ ih => exact Or.inr (ih rfl)
    rw [Nat.zero_add, Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hp)]
    exact g
  | @join p r i j A B hr ha hb ia ib =>
    rw [show i + j + 1 + m = i + m + j + 1 by omega]
    rcases hq with hq | hq
    · rw [Set.union_right_comm]
      exact .join hr (ia hq) hb
    · rw [Set.union_assoc, show i + m + j + 1 = i + (j + m) + 1 by omega]
      exact .join hr ha (ib hq)

theorem Web.rooted {S : Set Pt} {l : ℕ} (h : Web S l) :
    ∀ p ∈ S, Rooted p l S := by
  induction h with
  | single p =>
    intro q hq
    have he : q = p := hq
    subst q
    exact .leaf p
  | @edge p q hq hp =>
    intro r hr
    rcases hr with rfl | hr
    · have h := Rooted.join hq (.leaf q) (.leaf r)
      rw [Set.union_comm] at h
      simpa only [Set.singleton_union] using h
    · have he : r = q := hr
      subst r
      simpa only [Set.singleton_union] using Rooted.join hp (.leaf p) (.leaf q)
  | @union S T l m z _ _ hz hz' ih ig =>
    intro p hp
    rcases hp with hp | hp
    · exact (ih p hp).graft hz (ig z hz')
    · rw [Nat.add_comm, Set.union_comm]
      exact (ig p hp).graft hz' (ih z hz)

theorem Rooted.pad {S : Set Pt} {p : Pt} {l m : ℕ}
    (h : Rooted p l S) (hl : l ≤ m) (hp : p ∈ S) : Rooted p m S := by
  induction m, hl using Nat.le_induction with
  | base => exact h
  | succ i _ ih =>
    have hu := Rooted.join (self_mem_nbrs p) (.leaf p) ih
    rwa [Nat.zero_add, Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hp)] at hu

open BinaryTree

/-- The possible vertex sets of one tree shape rooted at `p`. -/
def routes : BinaryTree Unit → Pt → Finset (Finset Pt)
  | nil, p => {{p}}
  | node _ a b, p => (nbrs p).biUnion fun q =>
      (routes a q ×ˢ routes b p).image fun z => z.1 ∪ z.2

theorem Rooted.route {S : Set Pt} {p : Pt} {l : ℕ} (h : Rooted p l S) :
    ∃ a ∈ treesOfNumNodesEq l, ∃ T ∈ routes a p, (T : Set Pt) = S := by
  induction h with
  | leaf p => exact ⟨nil, by simp, {p}, by simp [routes], by simp⟩
  | @join p q l m S T hq _ _ ih ig =>
    obtain ⟨a, ha, A, hA, rfl⟩ := ih
    obtain ⟨b, hb, B, hB, rfl⟩ := ig
    refine ⟨node () a b, ?_, A ∪ B, ?_, by simp⟩
    · rw [mem_treesOfNumNodesEq, numNodes, mem_treesOfNumNodesEq.mp ha,
        mem_treesOfNumNodesEq.mp hb]
    · simp only [routes, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨q, hq, (A, B), Finset.mem_product.mpr ⟨hA, hB⟩, rfl⟩

theorem card_routes (a : BinaryTree Unit) (p : Pt) :
    (routes a p).card ≤ 13 ^ a.numNodes := by
  induction a generalizing p with
  | nil => simp [routes]
  | node _ a b ia ib =>
    rw [routes, numNodes]
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _q ∈ nbrs p, 13 ^ a.numNodes * 13 ^ b.numNodes := by
        apply Finset.sum_le_sum
        intro q _
        apply Finset.card_image_le.trans
        rw [Finset.card_product]
        exact Nat.mul_le_mul (ia q) (ib p)
      _ ≤ 13 ^ (a.numNodes + b.numNodes + 1) := by
        rw [Finset.sum_const, smul_eq_mul, pow_succ, pow_add, Nat.mul_comm _ 13]
        exact Nat.mul_le_mul_right _ (card_nbrs_le p)

theorem card_of_route (a : BinaryTree Unit) (p : Pt) {T : Finset Pt}
    (h : T ∈ routes a p) : T.card ≤ a.numNodes + 1 := by
  induction a generalizing p T with
  | nil =>
    have he : T = {p} := by simpa [routes] using h
    simp [he]
  | node _ a b ia ib =>
    simp only [routes, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product] at h
    obtain ⟨q, _, ⟨A, B⟩, ⟨hA, hB⟩, rfl⟩ := h
    apply (Finset.card_union_le A B).trans
    rw [numNodes]
    have ha : A.card ≤ a.numNodes + 1 := ia q hA
    have hb : B.card ≤ b.numNodes + 1 := ib p hB
    omega

/-- Candidate sets of marks, indexed by the number of marks other than the first. -/
def treeCand (n : ℕ) (p : Pt) : Finset (Finset Pt) :=
  (treesOfNumNodesEq (4*n)).biUnion fun a =>
    (routes a p).biUnion fun T => T.powersetCard (n+1)

theorem treeCand_zero (p : Pt) : treeCand 0 p = {{p}} := by
  simp [treeCand, routes, Finset.powersetCard_one]

theorem treeCand_card {n : ℕ} {p : Pt} {F : Finset Pt} (h : F ∈ treeCand n p) :
    F.card = n + 1 := by
  simp only [treeCand, Finset.mem_biUnion, Finset.mem_powersetCard] at h
  obtain ⟨_, _, _, _, _, h⟩ := h
  exact h


theorem card_treeCand_le (n : ℕ) (p : Pt) :
    (treeCand n p).card ≤ 2 * (104 ^ 4) ^ n := by
  unfold treeCand
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _a ∈ treesOfNumNodesEq (4*n), 13 ^ (4*n) * 2 ^ (4*n+1) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have he := mem_treesOfNumNodesEq.mp ha
      apply Finset.card_biUnion_le.trans
      calc
        _ ≤ ∑ _T ∈ routes a p, 2 ^ (4*n + 1) := by
          refine Finset.sum_le_sum fun T hT => ?_
          rw [Finset.card_powersetCard]
          apply (Nat.choose_le_two_pow _ _).trans
          rw [← he]
          exact Nat.pow_le_pow_right (by decide) (card_of_route _ _ hT)
        _ ≤ _ := by
          rw [Finset.sum_const, smul_eq_mul, ← he]
          exact Nat.mul_le_mul_right _ (card_routes a p)
    _ ≤ 4 ^ (4*n) * (13 ^ (4*n) * 2 ^ (4*n+1)) := by
      rw [Finset.sum_const, smul_eq_mul, treesOfNumNodesEq_card_eq_catalan,
        catalan_eq_centralBinom_div]
      exact Nat.mul_le_mul_right _ ((Nat.div_le_self _ _).trans
        (Nat.centralBinom_le_four_pow _))
    _ = _ := by
      rw [← pow_mul, show (104 : ℕ) = 4 * 13 * 2 by decide, mul_pow, mul_pow, pow_succ]
      ring

/-- The same connected system gives a rooted candidate and a short walk. -/
theorem Web.treeCand_mem {S : Set Pt} {l f : ℕ} {r : Pt} {F : Finset Pt} (h : Web S l)
    (hf : l ≤ 4*f) (hr : r ∈ S) (hFS : ∀ x ∈ F, x ∈ S) (hcard : F.card = f+1) :
    F ∈ treeCand f r := by
  have ht : Rooted r (4*f) S := (h.rooted _ hr).pad hf hr
  obtain ⟨a, ha, T, hT, rfl⟩ := ht.route
  simp only [treeCand, Finset.mem_biUnion, Finset.mem_powersetCard]
  exact ⟨a, ha, T, hT, fun x hx => hFS x hx, hcard⟩

theorem exists_treeCand {W N : Set Pt} {E : Fin 3 → Pt → Pt}
    (hE : Excuse W N E) {r : Pt} (hr : r ∈ W) :
    ∃ n, ∃ F ∈ treeCand n r, ∀ p ∈ F, p ∈ N := by
  obtain ⟨F, f, R, S, hF, hcard, hineq, hweb, hvS, hFS⟩ :=
    expl_of_cluster hE r.1 (fun _ => r) hr rfl (fun _ => clu_refl _)
  have h0 : ∑ j : Fin 3, L j r = 0 := sum_L r
  rw [h0] at hineq
  exact ⟨f, F, hweb.treeCand_mem (by omega) (hvS 0) hFS hcard, fun p hp => (hF p hp).1⟩

/-- Read the deterministic explanation on the maximal error process. -/
theorem tree_explanation {Θ : Set Pt} {ζ : History (ℤ × ℤ) Bool}
    (h0 : ∀ i, ζ 0 i = true)
    (hstep : ∀ t i, (t, i) ∉ Θ → necStep (ζ t) i = true → ζ (t + 1) i = true)
    {t : ℕ} {i : ℤ × ℤ} (h : ζ (t + 1) i = false) :
    ∃ n, ∃ F ∈ treeCand n (t, i), ∀ p ∈ F, p ∈ Θ := by
  have hl := lowHistory_le_of_good necStep_monotone h0 hstep (t + 1) i
  rw [h] at hl
  have hw : (t, i) ∈ wrong (lowHistory necStep Θ) :=
    le_antisymm hl (Bool.false_le _)
  obtain ⟨n, F, hf, hn⟩ :=
    exists_treeCand (nec_excuse (lowHistory_zero necStep Θ)) hw
  exact ⟨n, F, hf, fun p hp => violSet_lowHistory_subset necStep Θ (hn p hp)⟩

end Toom

open Toom

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The contribution with two or more marks is quadratic. -/
theorem toom_nec_quadratic (P : Measure Ω) (Θ : Ω → Set Pt)
    (ζ : Ω → History (ℤ × ℤ) Bool)
    {ε : ℝ≥0∞} (hε : 104 ^ 4 * ε ≤ 2⁻¹)
    (hPB : ∀ A : Finset Pt, P {ω | ∀ p ∈ A, p ∈ Θ ω} ≤ ε ^ A.card)
    (h0 : ∀ᵐ ω ∂P, ∀ i, ζ ω 0 i = true)
    (hstep : ∀ᵐ ω ∂P, ∀ t i, (t, i) ∉ Θ ω →
      necStep (ζ ω t) i = true → ζ ω (t + 1) i = true)
    (t : ℕ) (i : ℤ × ℤ) :
    P {ω | ζ ω t i = false} ≤ ε * (1 + 4 * 104 ^ 4 * ε) := by
  cases t with
  | zero =>
    have h : P {ω | ζ ω 0 i = false} ≤ P ∅ := by
      apply measure_mono_ae
      filter_upwards [h0] with ω hω
      intro he
      exact absurd (hω i) (by simp [show ζ ω 0 i = false from he])
    simpa using h.trans (show P ∅ ≤ ε * (1 + 4 * 104 ^ 4 * ε) by simp)
  | succ t =>
    let V := fun F : Finset Pt => {ω | ∀ p ∈ F, p ∈ Θ ω}
    let U := fun n : ℕ => ⋃ F ∈ treeCand (n+1) (t, i), V F
    let a : ℝ≥0∞ := 104 ^ 4 * ε
    have ha : a ≤ 2⁻¹ := hε
    have hu : ∀ n : ℕ, P (U n) ≤ (2 * ε * a) * a ^ n := by
      intro n
      calc P (U n)
        _ ≤ ∑ F ∈ treeCand (n+1) (t, i), P (V F) := measure_biUnion_finset_le _ _
        _ ≤ ∑ _F ∈ treeCand (n+1) (t, i), ε ^ (n+1+1) := by
          refine Finset.sum_le_sum fun F hF => ?_
          rw [← treeCand_card hF]
          exact hPB F
        _ = (treeCand (n+1) (t,i)).card * ε ^ (n+1+1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (104 ^ 4) ^ (n+1) * ε ^ (n+1+1) := by
          gcongr
          exact_mod_cast card_treeCand_le (n+1) (t, i)
        _ = _ := by
          unfold a
          rw [mul_pow, pow_succ ε (n+1), pow_succ ε n, pow_succ (104 ^ 4 : ℝ≥0∞) n]
          ring
    have hsub : P {ω | ζ ω (t + 1) i = false} ≤ P (V {(t,i)} ∪ ⋃ n, U n) := by
      apply measure_mono_ae
      filter_upwards [h0, hstep] with ω hω hs
      intro hf
      obtain ⟨n, F, hF, hv⟩ := tree_explanation hω hs hf
      cases n with
      | zero =>
        rw [treeCand_zero, Finset.mem_singleton] at hF
        exact Or.inl (hF ▸ hv)
      | succ n => exact Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨F, hF, hv⟩⟩)
    have hsingle : P (V {(t,i)}) ≤ ε := by
      simpa only [Finset.card_singleton, pow_one, V] using hPB {(t,i)}
    have hg : (1 - a)⁻¹ ≤ (2 : ℝ≥0∞) := by
      have h : (2 : ℝ≥0∞)⁻¹ ≤ 1 - a := by
        apply ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top (by simp) ha)
        exact (add_le_add_left ha _).trans_eq ENNReal.inv_two_add_inv_two
      simpa using ENNReal.inv_le_inv.mpr h
    apply hsub.trans
    apply (measure_union_le _ _).trans
    calc
      _ ≤ ε + ∑' n : ℕ, (2 * ε * a) * a ^ n :=
        add_le_add hsingle ((measure_iUnion_le U).trans (tsum_le_tsum hu))
      _ = ε + 2 * ε * a * (1-a)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ ≤ ε + 2 * ε * a * 2 := by gcongr
      _ = _ := by unfold a; ring


theorem toom_nec_quadratic_explicit (μ : Measure (History (ℤ × ℤ) Bool))
    (h0 : ∀ᵐ η ∂μ, η 0 = fun _ => true) {ε : ℝ} (_hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / (2 * 104 ^ 4))
    (hPB : ProductBounded (fun _ => necStep) (ENNReal.ofReal ε) μ)
    (t : ℕ) (i : ℤ × ℤ) :
    μ {η | η t i = false} ≤ ENNReal.ofReal ε * (1 + 4 * 104 ^ 4 * ENNReal.ofReal ε) := by
  have h : (104 : ℝ≥0∞) ^ 4 * ENNReal.ofReal ε ≤ 2⁻¹ := by
    have hr : (104 : ℝ) ^ 4 * ε ≤ 2⁻¹ := by linarith
    have hl := ENNReal.ofReal_le_ofReal hr
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_pow (by norm_num)] at hl
    simp only [ENNReal.ofReal_ofNat] at hl
    exact hl
  refine toom_nec_quadratic μ (violSet necStep) id h hPB ?_ ?_ t i
  · filter_upwards [h0] with η hη
    exact fun x => congrFun hη x
  · filter_upwards with η
    intro u x hx he
    exact (not_ne_iff.mp hx).trans he

theorem toom_quadratic_remainder {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 3 ^ 21) :
    4 * 104 ^ 4 * ENNReal.ofReal ε ≤
      3 ^ 7 * ENNReal.ofReal (ε ^ ((1 : ℝ) / 3)) := by
  have hroot : 3 ^ 14 * ε ≤ ε ^ ((1 : ℝ) / 3) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (n := 3) (by decide)).mp
    rw [← Real.rpow_mul_natCast hε0]
    norm_num
    have he : 3 ^ 42 * ε ^ 2 ≤ 1 := by
      have h1 : 3 ^ 21 * ε ≤ 1 := by linarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, ← pow_mul, one_pow] at h2
      exact h2
    calc
      _ = (3 ^ 42 * ε ^ 2) * ε := by ring
      _ ≤ ε := mul_le_of_le_one_left hε0 he
  have hr : 4 * 104 ^ 4 * ε ≤ 3 ^ 7 * ε ^ ((1 : ℝ) / 3) := by linarith
  have hs := ENNReal.ofReal_le_ofReal hr
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (p := (4 : ℝ)) (by norm_num),
      ENNReal.ofReal_mul (p := (3 : ℝ)^7) (by norm_num),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by norm_num)] at hs
  simp only [ENNReal.ofReal_ofNat] at hs
  exact hs

/-- The numerical series of `Gacs.Statements`, by comparison with the
linear and quadratic parts of the rooted-tree count. -/
theorem toom_nec_series : ToomNECProductBounded := by
  intro ε hε hsmall μ _ h0 hPB t i
  apply (toom_nec_quadratic_explicit μ h0 hε (by linarith) hPB t i).trans
  refine mul_le_mul_right (add_le_add le_rfl ?_) _
  let f := fun n : ℕ => (n : ℝ≥0∞) * 3 ^ (7 * n) * ENNReal.ofReal (ε ^ ((n : ℝ) / 3))
  calc
    _ ≤ 3 ^ 7 * ENNReal.ofReal (ε ^ ((1 : ℝ) / 3)) :=
        toom_quadratic_remainder hε hsmall.le
    _ = f 1 := by simp [f]
    _ ≤ ∑' n, f n := le_tsum f _

end Gacs
