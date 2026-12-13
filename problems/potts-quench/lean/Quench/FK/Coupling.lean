module

public import Quench.FK.Order
public import Quench.Response.Entropy
public import Mathlib.Data.Fintype.Powerset

/-!
# Ordered sampling of the finite random-cluster law

The comparison of single-edge probabilities gives a coupling of complete
configurations. We use it also for exterior marginals and induced
partitions.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench

open Preparation

namespace Preparation.Law

variable {I J : Type*} [Fintype I] [Fintype J]

def point (i : I) : Law I where
  weight j := if i = j then 1 else 0
  nonneg _ := by split <;> simp
  total := by simp

theorem mean_point (i : I) (f : I → ℝ) : mean (point i) f = f i := by
  simp [point, mean, ite_mul]

def push (μ : Law I) (p : I → J) : Law J where
  weight j := ∑ i with p i = j, μ.weight i
  nonneg _ := sum_nonneg fun i _ => μ.nonneg i
  total := (sum_fiberwise _ _ _).trans μ.total

theorem mean_push (μ : Law I) (p : I → J) (f : J → ℝ) :
    mean (push μ p) f = mean μ (fun i => f (p i)) := by
  unfold mean
  rw [← sum_fiberwise _ p (fun i => μ.weight i * f (p i))]
  refine sum_congr rfl fun j _ => ?_
  simp only [push, sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

def splitAt (μ ν ξ : Law I) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Law I where
  weight i := (1 - b) * μ.weight i + (b - a) * ν.weight i + a * ξ.weight i
  nonneg i := add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hb) (μ.nonneg i))
    (mul_nonneg (sub_nonneg.mpr hab) (ν.nonneg i))) (mul_nonneg ha (ξ.nonneg i))
  total := by
    simp only [sum_add_distrib, ← mul_sum, μ.total, ν.total, ξ.total]
    ring

theorem mean_splitAt (μ ν ξ : Law I) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (f : I → ℝ) :
    mean (splitAt μ ν ξ ha hab hb) f =
      (1 - b) * mean μ f + (b - a) * mean ν f + a * mean ξ f := by
  simp only [mean, splitAt, add_mul, mul_assoc, sum_add_distrib, mul_sum]

theorem mean_sub (μ : Law I) (f g : I → ℝ) :
    mean μ (fun i => f i - g i) = mean μ f - mean μ g := by
  simp only [mean, mul_sub, sum_sub_distrib]

end Preparation.Law

namespace FK

variable {V E : Type*}

/-- A pair in increasing order, used for both configurations and partitions. -/
abbrev Change (I : Type*) [Preorder I] := {p : I × I // p.1 ≤ p.2}

namespace Model

variable (P : Model V E) (r : Setoid V) (T : Finset E)

def law : Law T.powerset where
  weight ω := P.weight r ω / P.Z r T
  nonneg ω := div_nonneg (P.weight_nonneg r ω) (P.Z_pos r T).le
  total := by
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← Finset.sum_subtype T.powerset (p := fun ω => ω ∈ T.powerset)
      (fun _ => Iff.rfl) (P.weight r), ← P.Z_sum]
    exact mul_inv_cancel₀ (P.Z_pos r T).ne'

theorem mean_law (f : Finset E → ℝ) :
    Preparation.mean (P.law r T) (fun ω => f ω) = P.mean r T f := by
  simp only [law, Preparation.mean, mean, div_eq_mul_inv, total, sum_mul]
  rw [Finset.sum_subtype T.powerset (p := fun ω => ω ∈ T.powerset)
    (fun _ => Iff.rfl) (fun ω => P.weight r ω * f ω * (P.Z r T)⁻¹)]
  exact sum_congr rfl fun ω _ => mul_right_comm _ _ _

variable [Fintype E]


/-- The second law can also be multiplied by an increasing density. The
normalization is kept in the identity to allow a density which vanishes
on some branches. -/
structure Coupled (Q : Model V E) (s : Setoid V) (u : Finset E → ℝ) where
  joint : Law (Change (Finset E))
  lower : ∀ f : Finset E → ℝ, Preparation.mean joint (fun p => f p.1.1) = P.mean r T f
  tilted : ∀ g : Finset E → ℝ, Q.mean s T u * Preparation.mean joint (fun p => g p.1.2) =
    Q.mean s T (fun ω => u ω * g ω)

variable {P r} {Q : Model V E} {s : Setoid V}

private theorem balance {a b x y m : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hm : m = (1 - b) * x + b * y) :
    ∃ c : ℝ, a ≤ c ∧ c ≤ 1 ∧ m * (1 - c) = (1 - b) * x ∧ m * c = b * y := by
  have hx' := mul_nonneg (sub_nonneg.mpr hb) hx
  have hy' := mul_nonneg (ha.trans hab) (hx.trans hxy)
  rcases (show 0 ≤ m from (add_nonneg hx' hy').trans hm.ge).eq_or_lt with hz|hp
  · refine ⟨a, le_rfl, hab.trans hb, ?_, ?_⟩ <;> rw [← hz, zero_mul] <;> linarith
  · have hk : m ≤ y := by linarith [mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hb)]
    refine ⟨b * y / m, (le_div_iff₀ hp).mpr
      (mul_le_mul hab hk hp.le (ha.trans hab)), (div_le_one hp).mpr (by linarith), ?_,
      mul_div_cancel₀ _ hp.ne'⟩
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hp.ne']
    linarith

theorem Increase.tilt_coupling [Finite V] (h : Increase P Q) (hr : r ≤ s)
    {u : Finset E → ℝ} (hn : ∀ ω, 0 ≤ u ω) (hu : Monotone u) :
    Nonempty (P.Coupled r T Q s u) := by
  induction T using Finset.induction_on generalizing r s u with
  | empty =>
    let z : Change (Finset E) := ⟨(∅, ∅), le_rfl⟩
    exact ⟨⟨Law.point z, fun f => by rw [Law.mean_point, mean_empty],
      fun g => by rw [Law.mean_point, mean_empty, mean_empty]⟩⟩
  | @insert e T he ih =>
    have hle : s ≤ s ⊔ wire (Q.ends e) := le_sup_left
    have hss : r ⊔ wire (P.ends e) ≤ s ⊔ wire (Q.ends e) := by
      rw [h.ends]
      exact sup_le_sup_right hr _
    have hn' (ω : Finset E) := hn (insert e ω)
    have hu' : Monotone (fun ω => u (insert e ω)) :=
      fun _ _ hω => hu (insert_subset_insert e hω)
    obtain ⟨A⟩ := ih hr hn hu
    obtain ⟨B⟩ := ih (hr.trans hle) hn' hu'
    obtain ⟨C⟩ := ih hss hn' hu'
    let up : Change (Finset E) → Change (Finset E) :=
      fun x => ⟨(x.1.1, insert e x.1.2), x.2.trans (subset_insert e x.1.2)⟩
    let both : Change (Finset E) → Change (Finset E) :=
      fun x => ⟨(insert e x.1.1, insert e x.1.2), insert_subset_insert e x.2⟩
    have hc : Q.mean s T u ≤ Q.mean (s ⊔ wire (Q.ends e)) T (fun ω => u (insert e ω)) :=
      Q.same.comparison T hle (fun _ ξ hω => hu (hω.trans (subset_insert e ξ)))
    obtain ⟨c,hc₁,hc₂,h₀,h₁⟩ := balance (P.chance_mem r T e).1 (h.marginal T hr e)
      (Q.chance_mem s T e).2.le (Q.mean_nonneg s T fun ω _ => hn ω) hc (Q.mean_insert s T e he u)
    refine ⟨⟨Law.splitAt A.joint (B.joint.push up) (C.joint.push both)
      (P.chance_mem r T e).1 hc₁ hc₂, ?_, ?_⟩⟩
    · intro f
      rw [Law.mean_splitAt, Law.mean_push, Law.mean_push, mean_insert _ _ _ _ he]
      dsimp only [up, both]
      rw [A.lower, B.lower, C.lower (fun x => f (insert e x))]
      ring
    · intro g
      rw [Law.mean_splitAt, Law.mean_push, Law.mean_push,
        mean_insert _ _ _ _ he (fun ω => u ω * g ω)]
      dsimp only [up, both]
      have hlow := A.tilted g
      have hmid := B.tilted (fun x => g (insert e x))
      have hhigh := C.tilted (fun x => g (insert e x))
      have hdiff := mul_eq_mul_left_iff.mp (hmid.trans hhigh.symm)
      rcases hdiff with heq|hz
      · rw [heq, add_assoc, ← add_mul, sub_add_cancel]
        rw [mul_add, ← mul_assoc, h₀, ← mul_assoc (Q.mean s (insert e T) u) c, h₁,
          mul_assoc, hlow, mul_assoc, hhigh]
      · have hm : Q.mean s T u = 0 := le_antisymm (hc.trans hz.le)
          (Q.mean_nonneg s T fun ω _ => hn ω)
        rw [mean_insert Q s T e he u, hm, hz]
        rw [hm, zero_mul] at hlow
        rw [hz, zero_mul] at hhigh
        rw [← hlow, ← hhigh]
        ring

theorem Increase.coupling [Finite V] (h : Increase P Q) (hr : r ≤ s) :
    Nonempty (P.Coupled r T Q s (fun _ => 1)) :=
  h.tilt_coupling T hr (fun _ => zero_le_one) (fun _ _ _ => le_rfl)

theorem Coupled.upper {T : Finset E} (A : P.Coupled r T Q s (fun _ => 1))
    (g : Finset E → ℝ) : Preparation.mean A.joint (fun p => g p.1.2) = Q.mean s T g := by
  simpa only [mean_const, one_mul] using A.tilted g

end Model
end FK

end Quench
