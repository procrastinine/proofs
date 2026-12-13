module

public import Mbl.Heisenberg.Rotation.Charts
public import Mbl.Heisenberg.Rotation.Lists
public import Mbl.Intervals.LocalProbability

/-!
# The local field tests

Failure is a small-product event. A successful singleton excludes
zero gaps, so we can use ordinary logarithms when estimating the
norms of the rotations. The joint estimate for the lists need only
hold on the event of prior success.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Finset Mbl.Intervals Mbl.Probability.Front MeasureTheory Real

variable {b : Grid} {d : Data b} {F : Corrections b} {I : Span}
  {W T K Q : ℝ} {D : Set Sample} {q l : ℕ} {ω : Sample}

def loss (d : Data b) (F : Corrections b) (ω : Sample) (g : Key b) :=
  -log (min 1 |g.value d F ω|)

lemma loss_nonneg (d : Data b) (F : Corrections b) (ω : Sample) (g : Key b) :
    0 ≤ loss d F ω g :=
  neg_nonneg.mpr (log_nonpos (le_min zero_le_one (abs_nonneg _)) (min_le_left _ _))

lemma inverse_le_loss (g : Key b) {ω : Sample} :
    |(g.value d F ω)⁻¹| ≤ exp (loss d F ω g) := by
  by_cases h : g.value d F ω = 0
  · rw [h,inv_zero,abs_zero]
    exact (exp_pos _).le
  rw [abs_inv,loss,exp_neg,exp_log (lt_min zero_lt_one (abs_pos.mpr h))]
  simpa only [one_div] using one_div_le_one_div_of_le (lt_min zero_lt_one (abs_pos.mpr h))
    (min_le_right _ _)

/-- Threshold per unit coding length. -/
def tariff (q : ℕ) (K : ℝ) := 2 * ((q:ℝ)+25)^2 * (221*K)

lemma tariff_nonneg (q : ℕ) (hK : 0 ≤ K) : 0 ≤ tariff q K := by unfold tariff; positivity

private lemma overhead_bound (hK : 1 ≤ K) : Lists.overhead 1 (212*K) ≤ 220*K := by
  have hs : exp (-(1/2)) ≤ 2/3 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [Real.add_one_le_exp (1/2)]
  have hp : 0 < 1-exp (-(1/2)) := by linarith
  have hh : (1-exp (-(1/2)))⁻¹ ≤ 3 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith
  unfold Lists.overhead
  linarith [log_le_sub_one_of_pos (inv_pos.mpr hp)]

private def params (hB : (1:ℝ) ≤ b.B) (hT : (b.B:ℝ) ≤ T) (hK : T ≤ K)
    (hq : 3 ≤ q) : Lists.Parameters where
  T := T
  B := b.B
  β := 1
  L := 212*K
  U := 220*K
  d := q
  q := q
  C := 2*((q:ℝ)+25)^2
  cells := hB
  strong := hT
  exponent := zero_lt_one
  row := by linarith
  target := by linarith
  cost := overhead_bound (hB.trans (hT.trans hK))
  codes := Nat.cast_nonneg _
  scale := by exact_mod_cast (show 1 ≤ q by omega)
  lengths := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
  rows := by nlinarith [Nat.cast_nonneg (α := ℝ) q]

namespace Family

variable (A : Family b q)

def test (d : Data b) (F : Corrections b) (q : ℕ) (K : ℝ) (l : ℕ) (u : List (Key b)) :
    Lists.Test Sample where
  count := u.length
  denominator i := (u.get i).value d F
  threshold := tariff q K * l

/-- Union over all positive coding lengths, including lists of length one. -/
def failure (d : Data b) (F : Corrections b) (K : ℝ) (I : Span) : Set Sample :=
  ⋃ l : ℕ, ⋃ u ∈ A.lists I (l+1),
    {ω | Lists.excess (fun i => (u.get i).value d F ω) (tariff q K * (l+1:ℕ))}

variable {A}

lemma pass (hp : ω ∉ A.failure d F K I) (hl : 1 ≤ l)
    {u : List (Key b)} (hu : u ∈ A.lists I l) :
    exp (-(tariff q K * l)) ≤ ∏ i, min 1 |(u.get i).value d F ω| := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  exact not_lt.mp fun hn => hp (Set.mem_iUnion.mpr ⟨m,Set.mem_iUnion₂.mpr ⟨u,hu,hn⟩⟩)

lemma nonzero {g : Key b} (hg : g.Valid) (hp : ω ∉ A.failure d F K g.span) :
    g.value d F ω ≠ 0 := by
  have hh := pass hp hg.interval.len_pos (A.singleton hg)
  intro he
  have hz : (∏ i, min 1 |([g].get i).value d F ω|) = 0 :=
    prod_eq_zero (mem_univ (⟨0,by simp⟩ : Fin [g].length)) (by simp [he])
  rw [hz] at hh
  exact (exp_pos _).not_ge hh

lemma loss_sum (hp : ω ∉ A.failure d F K I) (hl : 1 ≤ l)
    {u : List (Key b)} (hu : u ∈ A.lists I l) :
    (u.map (loss d F ω)).sum ≤ tariff q K * l := by
  have hh := pass hp hl hu
  have hn := (exp_pos _).trans_le hh
  have ht := Real.log_le_log (exp_pos _) hh
  rw [log_exp,log_prod (prod_ne_zero_iff.mp hn.ne')] at ht
  have he : u.map (loss d F ω) = List.ofFn (fun i => loss d F ω (u.get i)) := by
    change _ = List.ofFn (loss d F ω ∘ u.get)
    rw [← List.map_ofFn,List.ofFn_get]
  rw [he,List.sum_ofFn]
  simp only [loss,sum_neg_distrib]
  linarith

lemma loss_single (hK : 0 ≤ K) {g : Key b} (hg : g.Valid)
    (hp : ω ∉ A.failure d F K g.span) :
    loss d F ω g ≤ ((3+4*R) * tariff q K) * g.r := by
  have hh : loss d F ω g ≤ tariff q K * g.span.len := by
    simpa using loss_sum hp hg.interval.len_pos (A.singleton hg)
  have hw : (g.span.len:ℝ) ≤ (3+4*R)*g.r := by
    have h := hg.positive
    have h' := hg.width
    norm_num [R] at h' ⊢
    exact_mod_cast (show g.span.len ≤ 83*g.r by omega)
  exact hh.trans ((mul_le_mul_of_nonneg_left hw (tariff_nonneg q hK)).trans_eq (by ring))

lemma failure_measurable (hd : Prepared d W T K Q) (hf : F.Local) (hq : 3 ≤ q) (hI : I.Valid b) :
    MeasurableSet[localSpace field (I.sites b)] (A.failure d F K I) := by
  refine MeasurableSet.iUnion fun l => Finset.measurableSet_biUnion _ fun u hu => ?_
  obtain ⟨_,_,_,hv,hw⟩ := A.lists_valid hq hI (Nat.succ_pos _) hu
  apply measurableSet_lt _ measurable_const
  refine Finset.measurable_prod _ fun i _ => Measurable.min measurable_const ?_
  have h := List.get_mem u i
  exact continuous_abs.measurable.comp (((hv _ h).value_local hd hf).mono
    (localSpace_mono ((hw _ h).sites_subset b)) le_rfl)

theorem failure_probability (hd : Prepared d W T K Q) (hf : F.Local) (hq : 3 ≤ q)
    (hI : I.Valid b) (hT : (b.B:ℝ) ≤ T) (hK : T ≤ K)
    (hD : Prior d F K I D) {S : Set ℤ} (hS : ↑(I.sites b) ⊆ S) :
    LocalUpper field disorder S (D ∩ A.failure d F K I)
      (exp (-24*T-8*(b.B:ℝ)*I.len)) := by
  classical
  have hB : (1:ℝ) ≤ b.B := by exact_mod_cast b.Bpos
  let P := params hB hT hK hq
  let tests (n : ℕ) := (A.lists I (n+1)).image (test d F q K (n+1))
  refine Lists.Enumeration.localprob
    (p := P) (W := I.len) ⟨D,tests,?_,?_,?_,?_⟩
  · intro ω hω
    obtain ⟨n,hu⟩ := Set.mem_iUnion.mp hω.2
    obtain ⟨u,hm,hf⟩ := Set.mem_iUnion₂.mp hu
    exact Set.mem_iUnion.mpr ⟨n,Set.mem_iUnion₂.mpr ⟨_,mem_image_of_mem _ hm,hω.1,hf⟩⟩
  · intro n
    refine (Nat.cast_le.mpr card_image_le).trans ?_
    simpa only [P,params,Nat.cast_add,Nat.cast_one,Nat.cast_succ] using A.lists_count hq hI (Nat.succ_pos n)
  · intro n t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨hw,hn,_⟩ := A.lists_valid hq hI (Nat.succ_pos _) hu
    refine Lists.Test.pruned _ (Nat.succ_pos _) ?_ ?_ ?_
    · change (I.len:ℝ) ≤ (q:ℝ)*((n+1:ℕ):ℝ)
      exact_mod_cast hw
    · change (u.length:ℝ) ≤ (q:ℝ)*((n+1:ℕ):ℝ)
      exact_mod_cast hn
    · change 2*((q:ℝ)+25)^2*(b.B+220*K)*((n+1:ℕ):ℝ) ≤ tariff q K * (n+1:ℕ)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith : (b.B:ℝ)+220*K ≤ 221*K) (by positivity))
        (by positivity)
  · intro n t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    obtain ⟨_,_,ho,hv,hw⟩ := A.lists_valid hq hI (Nat.succ_pos _) hu
    exact hD.joint hd hf (hB.trans (hT.trans hK)) (hT.trans hK) hS hv hw ho

end Family

end Mbl.Heisenberg.Rotation
