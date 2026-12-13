import Gacs.RelativeEntropy

/-!
# Extremal expectations under fault budgets

Each test has a nonnegative payoff and an upper bound on its expectation.
One test measures mass. All informative tests vanish at one common ideal
outcome. This last requirement lets a subprobability law be completed after
weighting with tests from other systems.
-/

open Finset
noncomputable section
namespace Gacs.Fault

variable {X A I Ω : Type*}

structure Tests (X A : Type*) where
  pay : A → X → ℝ
  bound : A → ℝ
  nn : ∀ a x, 0 ≤ pay a x
  bn : ∀ a, 0 ≤ bound a
  unit : A
  pay_unit : ∀ x, pay unit x = 1
  bound_unit : bound unit = 1
  ideal : X
  silent : ∀ a, pay a ideal = 0 ∨ ((∀ x, pay a x = 1) ∧ bound a = 1)

/-- All simultaneous violations of finite sets of labels. The labels can
include both a site and a time, and `X` can be the space of whole histories. -/
def faults (bad : I → X → Prop) (rate : I → ℝ) (hr : ∀ i, 0 ≤ rate i)
    (z : X) (hz : ∀ i, ¬bad i z) : Tests X (Finset I) := by
  classical
  exact {
    pay := fun s x => if ∀ i ∈ s, bad i x then 1 else 0
    bound := fun s => ∏ i ∈ s, rate i
    nn := by intros; split <;> norm_num
    bn := fun _ => prod_nonneg fun i _ => hr i
    unit := ∅
    pay_unit := by simp
    bound_unit := prod_empty
    ideal := z
    silent := by
      intro s
      rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
      · right; simp
      · left; exact ite_eq_right fun h => hz i (h i hi) }

def avg [Fintype X] (p f : X → ℝ) : ℝ := ∑ x, p x * f x

namespace Tests
variable [Fintype X] (C : Tests X A)

structure Admissible (p : X → ℝ) : Prop where
  nn : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1
  bounds : ∀ a, avg p (C.pay a) ≤ C.bound a

theorem exists_admissible : ∃ p, C.Admissible p := by
  classical
  refine ⟨fun x => if x = C.ideal then 1 else 0, fun x => ?_, by simp, fun a => ?_⟩
  · split <;> norm_num
  · simp only [avg,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    rcases C.silent a with h | ⟨h,h'⟩
    · rw [h]; exact C.bn a
    · rw [h,h']

theorem compact : IsCompact {p | C.Admissible p} := by
  have he : {p | C.Admissible p} = Set.Icc (0 : X → ℝ) 1 ∩
      ({p | ∑ x, p x = 1} ∩ ⋂ a, {p | avg p (C.pay a) ≤ C.bound a}) := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, Set.mem_iInter]
    constructor
    · intro h
      refine ⟨⟨h.nn, fun x => ?_⟩, h.total, h.bounds⟩
      change p x ≤ 1
      exact (single_le_sum (f := p) (fun y _ => h.nn y) (mem_univ x)).trans_eq h.total
    · exact fun ⟨⟨h,_⟩,he,hb⟩ => ⟨h,he,hb⟩
  rw [he]
  refine isCompact_Icc.inter_right (IsClosed.inter (isClosed_eq ?_ continuous_const)
    (isClosed_iInter fun a => isClosed_le ?_ continuous_const))
  · fun_prop
  · unfold avg; fun_prop

theorem maximizer (f : X → ℝ) :
    ∃ p, C.Admissible p ∧ ∀ q, C.Admissible q → avg q f ≤ avg p f := by
  obtain ⟨p,hp,hm⟩ := C.compact.exists_isMaxOn C.exists_admissible
    (f := fun p => avg p f) (by unfold avg; fun_prop)
  exact ⟨p,hp,fun _ h => hm h⟩

def opt (f : X → ℝ) := (C.maximizer f).choose

def value (f : X → ℝ) := avg (C.opt f) f

theorem opt_admissible (f : X → ℝ) : C.Admissible (C.opt f) := (C.maximizer f).choose_spec.1

variable {C}

theorem Admissible.le {p : X → ℝ} (hp : C.Admissible p) (f : X → ℝ) :
    avg p f ≤ C.value f := (C.maximizer f).choose_spec.2 _ hp

theorem value_nonneg (C : Tests X A) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ C.value f :=
  sum_nonneg fun x _ => mul_nonneg ((C.opt_admissible f).nn x) (hf x)

/-- Allow a total mass bounded by `b`. Missing mass is added at the
ideal outcome. This works even when some simultaneous tests cost zero. -/
theorem weighted {p : X → ℝ} {b : ℝ} (hp : ∀ x, 0 ≤ p x)
    (hc : ∀ a, avg p (C.pay a) ≤ b * C.bound a) {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    avg p f ≤ b * C.value f := by
  classical
  have hm := hc C.unit
  simp only [avg, C.pay_unit, C.bound_unit, mul_one] at hm
  have hb := (sum_nonneg (s := univ) (fun x _ => hp x)).trans hm
  rcases hb.eq_or_lt with e | hb
  · subst b
    have hz := (sum_eq_zero_iff_of_nonneg (fun x _ => hp x)).mp
      (le_antisymm hm (sum_nonneg fun x _ => hp x))
    simp [avg,fun x => hz x (mem_univ x)]
  let d := b - ∑ x, p x
  have hd : 0 ≤ d := sub_nonneg.mpr hm
  let q := fun x => (p x + if x = C.ideal then d else 0)/b
  have he (g : X → ℝ) : avg q g = (avg p g + d*g C.ideal)/b := by
    simp only [q, avg, div_mul_eq_mul_div, ← sum_div, add_mul, ite_mul,
      sum_add_distrib, zero_mul, sum_ite_eq',mem_univ, ite_true]
  have hq : C.Admissible q := by
    refine ⟨fun x => div_nonneg (add_nonneg (hp x) ?_) hb.le, ?_, fun a => ?_⟩
    · split <;> first | exact hd | exact le_rfl
    · simp [q, ← sum_div, sum_add_distrib,d,hb.ne']
    · rw [he, div_le_iff₀ hb, mul_comm (C.bound a)]
      rcases C.silent a with hz | ⟨h,h'⟩
      · rw [hz, mul_zero, add_zero]; exact hc a
      · simp [avg,h,h',d]
  have hh := hq.le f
  rw [he, div_le_iff₀ hb, mul_comm (C.value f)] at hh
  exact (le_add_of_nonneg_right (mul_nonneg hd (hf _))).trans hh

theorem weighted_map [Fintype Ω] {p : Ω → ℝ} {x : Ω → X} {b : ℝ} (hp : ∀ w, 0 ≤ p w)
    (hc : ∀ a, avg p (C.pay a ∘ x) ≤ b * C.bound a) {f : X → ℝ} (hf : ∀ y, 0 ≤ f y) :
    avg p (f ∘ x) ≤ b * C.value f := by
  classical
  have hm (g : X → ℝ) : avg p (g ∘ x) = avg (Erasure.push x p) g := by
    unfold avg
    rw [← sum_fiberwise univ x]
    apply sum_congr rfl
    intro y _
    rw [Erasure.push, sum_mul]
    apply sum_congr rfl
    intro w hw
    rw [Function.comp_apply, (mem_filter.mp hw).2]
  rw [hm]
  refine weighted (p := Erasure.push x p) (fun _ => sum_nonneg fun w _ => hp w) (fun a => ?_) hf
  rw [← hm]
  exact hc a

end Tests
end Gacs.Fault
