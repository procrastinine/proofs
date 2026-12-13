module

public import Quench.FK.Coupling
public import Quench.FK.Restriction
public import Quench.Response.Boundary

/-!
# Changing a boundary and retaining identical exterior records

There are two representations on a cut. A monotone coupling has total
mass one. For the other representation, first change the wire at fixed
exterior edges, then change the edge law while keeping the upper wire.
Every unchanged exterior record occurs with its full lower probability,
and the cost of the whole representation is at most two.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Preparation
variable {V W E F I : Type*}

/-- Finite enumeration of all possible identifications on a finite cut. -/
scoped instance [Finite V] : Fintype (Setoid V) :=
  let _ := Fintype.ofFinite V
  Fintype.ofInjective (fun s : Setoid V => ⇑s) (fun _ _ h => Setoid.eq_iff_rel_eq.mpr h)

def diff [Preorder I] (f : I → ℝ) (p : Change I) := f p.1.2 - f p.1.1

theorem diff_nonneg [Preorder I] {f : I → ℝ} (h : Monotone f) (p : Change I) : 0 ≤ diff f p :=
  sub_nonneg.mpr (h p.2)

namespace Model

variable {P Q : Model V E} {r s : Setoid V} {T : Finset E}
  [Preorder I] [Fintype I]

/-- Projection to two possibly different functions of the disclosed
edges, such as the induced partitions under two boundary conditions. -/
structure Disclosure (P Q : Model V E) (r s : Setoid V) (T : Finset E)
    (π τ : Finset E → I) (hle : ∀ ω, π ω ≤ τ ω) where
  ordered : Law (Change I)
  same : Law (Change I)
  extra : Law (Change I)
  cost_one : ∀ f : I → ℝ, Preparation.mean ordered (diff f) =
    Q.mean s T (fun ω => f (τ ω)) - P.mean r T (fun ω => f (π ω))
  fixed : ∀ g : Change I → ℝ, Preparation.mean same g =
    P.mean r T (fun ω => g ⟨(π ω, τ ω), hle ω⟩)
  cost_two : ∀ f : I → ℝ, Preparation.mean same (diff f) +
    Preparation.mean extra (diff f) = Preparation.mean ordered (diff f)

theorem Increase.disclosure [Fintype E] [Finite V] (h : Increase P Q) (hr : r ≤ s) (T : Finset E)
    (π τ : Finset E → I) (hle : ∀ ω, π ω ≤ τ ω) (ht : Monotone τ) :
    Nonempty (Disclosure P Q r s T π τ hle) := by
  obtain ⟨A⟩ := h.coupling T hr
  let h₁ : Change (Finset E) → Change I :=
    fun x => ⟨(π x.1.1, τ x.1.2), (hle _).trans (ht x.2)⟩
  let h₂ : Change (Finset E) → Change I :=
    fun x => ⟨(π x.1.1, τ x.1.1), hle _⟩
  let h₃ : Change (Finset E) → Change I :=
    fun x => ⟨(τ x.1.1, τ x.1.2), ht x.2⟩
  refine ⟨⟨A.joint.push h₁, A.joint.push h₂, A.joint.push h₃, ?_, ?_, ?_⟩⟩
  · intro f
    rw [Law.mean_push]
    dsimp only [diff, h₁]
    rw [Law.mean_sub, A.upper (fun ω => f (τ ω)), A.lower (fun ω => f (π ω))]
  · intro g
    rw [Law.mean_push]
    exact A.lower (fun ω => g ⟨(π ω, τ ω), hle ω⟩)
  · intro f
    rw [Law.mean_push, Law.mean_push, Law.mean_push]
    dsimp only [diff, h₁, h₂, h₃]
    rw [Law.mean_sub, Law.mean_sub, Law.mean_sub]
    ring

namespace Disclosure

variable {π τ : Finset E → I} {hle : ∀ ω, π ω ≤ τ ω}
  (D : Disclosure P Q r s T π τ hle)

include D

/-- Keeping successful lower-law records can only reduce the answer on
an increasing test. There is no cost proportional to the number of queries. -/
theorem retain {f : I → ℝ} (hf : Monotone f)
    {g : Finset E → ℝ} (hg : ∀ ω ⊆ T, g ω ≤ f (τ ω) - f (π ω)) :
    P.mean r T g ≤ Q.mean s T (fun ω => f (τ ω)) - P.mean r T (fun ω => f (π ω)) := by
  rw [← D.cost_one, ← D.cost_two, D.fixed]
  exact (P.mean_mono r T hg).trans (le_add_of_nonneg_right
    (sum_nonneg fun p _ => mul_nonneg (D.extra.nonneg p) (diff_nonneg hf p)))

def row (p : Change I) : ℝ := D.same.weight p + D.extra.weight p

theorem row_nonneg (p : Change I) : 0 ≤ D.row p :=
  add_nonneg (D.same.nonneg p) (D.extra.nonneg p)

theorem mass : ∑ p, D.row p = 2 := by
  rw [show D.row = (fun p => D.same.weight p + D.extra.weight p) from rfl,
    sum_add_distrib, D.same.total, D.extra.total]
  norm_num

theorem push (f : I → ℝ) : Boundary.eval D.row (diff f) =
    Q.mean s T (fun ω => f (τ ω)) - P.mean r T (fun ω => f (π ω)) := by
  rw [← D.cost_one, ← D.cost_two]
  simp only [Boundary.eval, row, add_mul, sum_add_distrib, Preparation.mean]

theorem dominate {ν : Change I → ℝ}
    (h : ∀ p, ν p ≤ P.mean r T (fun ω => if (⟨(π ω, τ ω), hle ω⟩ : Change I) = p
      then 1 else 0)) (p : Change I) : ν p ≤ D.row p := by
  have he := D.fixed (fun z => if z = p then 1 else 0)
  simp [Preparation.mean, mul_ite] at he
  exact (h p).trans (he.ge.trans (le_add_of_nonneg_right (D.extra.nonneg p)))

end Disclosure

variable [Finite V] [Fintype E] [DecidableEq E]

theorem records [Finite W] (P : Model V E) (hr : r ≤ s) (T B : Finset E) (v : W → V) :
    Nonempty (Disclosure P P r s T (fun x => (P.record r B x).comap v)
      (fun x => (P.record s B x).comap v)
      (fun _ => Setoid.comap_monotone v (P.record_order hr B le_rfl))) :=
  P.same.disclosure hr T _ _ _ (fun _ _ h => Setoid.comap_monotone v (P.record_order le_rfl B h))

theorem Chart.difference [Finite W] {U : Model W F} {v : W → V} {e : F ↪ E}
    {A : Finset F} (h : Chart P U v e A) (hr : r ≤ s)
    {B : Finset E} (hd : Disjoint (A.map e) B) :
    ∃ μ : Law (Change (Setoid W)), ∀ a : W × W,
      P.prob s (A.map e ∪ B) (Prod.map v v a) - P.prob r (A.map e ∪ B) (Prod.map v v a) =
        Preparation.mean μ (diff (fun z => U.prob z A a)) := by
  obtain ⟨D⟩ := P.records hr (A.map e ∪ B) B v
  refine ⟨D.ordered, fun a => ?_⟩
  rw [h.prob_cut s hd, h.prob_cut r hd, D.cost_one]

end Model

end Quench.FK
