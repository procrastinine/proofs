import Gacs.AllRegions

/-!
# How a local measurement exposes input erasures

If every effect contains a fixed multiple of a fresh distribution
times the identity, take that part out of the measurement. The
remaining effects give another measurable row. Its outcome, followed
by independent replacements and any stochastic kernel, has the original
output law. The finite-region inequality therefore concerns an actual
measurement, including on states with correlations between sites.
-/

noncomputable section
open Finset
namespace Gacs.Erasure.Probe

variable {V : Type*} [CStarAlgebra V] [PartialOrder V] [StarOrderedRing V]
    {I A J H : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype J] [DecidableEq J] {r : ℝ} {u : I → A → ℝ} {M : I → A → V}

/-- Outcomes can have an arbitrary fresh distribution at each cell. -/
structure Margin (M : I → A → V) (u : I → A → ℝ) (r : ℝ) : Prop where
  rate : 0 ≤ r
  small : r < 1
  fresh : Stochastic u
  total : ∀ i, ∑ j, M i j = 1
  lower : ∀ i j, (r * u i j) • (1 : V) ≤ M i j

def effect (M : I → A → V) (u : I → A → ℝ) (r : ℝ) (i : I) (j : A) :=
  (1-r)⁻¹ • (M i j - (r * u i j) • (1 : V))

def noise (u : I → A → ℝ) (r : ℝ) (y : I → A) (i : I) (j : A) :=
  (if y i = j then 1-r else 0) + r * u i j

/-- A state evaluated on products of local observables. -/
structure State (I V : Type*) [CStarAlgebra V] [PartialOrder V] where
  eval : MultilinearMap (RingHom.id ℝ) (fun _ : I => V) ℝ
  positive : ∀ x, (∀ i, 0 ≤ x i) → 0 ≤ eval x
  unit : eval (fun _ => 1) = 1

def law (ρ : H → State I V) (N : I → A → V) (h : H) (x : I → A) :=
  (ρ h).eval (fun i => N i (x i))

namespace Margin
variable (m : Margin M u r)
include m

omit [Fintype I] [DecidableEq I] [DecidableEq A] in
theorem positive (i : I) (j : A) : 0 ≤ effect M u r i j :=
  smul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr m.small.le)) (sub_nonneg.mpr (m.lower i j))

omit [Fintype I] [DecidableEq I] [DecidableEq A] [StarOrderedRing V] in
theorem total_effect (i : I) : ∑ j, effect M u r i j = 1 := by
  have h := sub_ne_zero.mpr m.small.ne'
  rw [show (∑ j, effect M u r i j) = (1-r)⁻¹ • ∑ j,
      (M i j - (r*u i j) • (1 : V)) by rw [smul_sum]; rfl]
  rw [sum_sub_distrib,m.total,← sum_smul,← mul_sum,m.fresh.total,mul_one,
    show (1:V) - r • (1:V) = (1-r) • (1:V) by rw [sub_smul,one_smul],inv_smul_smul₀ h]

omit [Fintype I] [DecidableEq I] [StarOrderedRing V] in
theorem reconstruct (i : I) (j : A) :
    (∑ b : A, ((if b = j then 1-r else 0) + r * u i j) • effect M u r i b) = M i j := by
  simp only [add_smul,sum_add_distrib,ite_smul,zero_smul,sum_ite_eq',mem_univ,ite_true,
    ← smul_sum,m.total_effect]
  rw [effect,smul_inv_smul₀ (sub_ne_zero.mpr m.small.ne'),sub_add_cancel]

omit [Fintype I] [DecidableEq I] [StarOrderedRing V] in
theorem local_noise :
    Incidence.Local (fun _ : Unit => Equiv.refl I) (noise u r) u r := by
  refine ⟨?_,m.fresh,?_,?_⟩
  · intro y
    constructor
    · intro i j
      exact add_nonneg (by split; exact sub_nonneg.mpr m.small.le; exact le_rfl)
        (mul_nonneg m.rate (m.fresh.nonneg i j))
    · intro i
      simp [noise,sum_add_distrib,← mul_sum,m.fresh.total]
  · intro x y i h
    have he : x i = y i := h ()
    funext j
    simp only [noise,he]
  · intro x i j
    simp only [Incidence.silent,Fintype.card_unit,pow_one,sub_sub_cancel,noise]
    exact le_add_of_nonneg_left (by split; exact sub_nonneg.mpr m.small.le; exact le_rfl)

omit [DecidableEq A] in
theorem stochastic (ρ : H → State I V) : Stochastic (law ρ (effect M u r)) := by
  constructor
  · exact fun h y => (ρ h).positive _ fun i => m.positive i (y i)
  · intro h
    unfold law
    rw [← (ρ h).eval.map_sum (effect M u r)]
    simp_rw [m.total_effect]
    exact (ρ h).unit

omit [StarOrderedRing V] in
/-- Multilinearity also covers non-product states. -/
theorem read (ρ : H → State I V) :
    law ρ M = after (law ρ (effect M u r)) (Incidence.parallel (noise u r)) := by
  funext h z
  let g := fun (i : I) (b : A) =>
    ((if b = z i then 1-r else 0) + r * u i (z i)) • effect M u r i b
  have hg (i : I) : ∑ b, g i b = M i (z i) := m.reconstruct i _
  unfold law after mix
  simp_rw [← hg]
  rw [(ρ h).eval.map_sum g]
  refine sum_congr rfl fun y _ => ?_
  have hs := (ρ h).eval.map_smul_univ (fun i => noise u r y i (z i))
    (fun i => effect M u r i (y i))
  simp only [RingHom.id_apply,smul_eq_mul] at hs
  exact hs.trans (mul_comm _ _)

theorem all_regions {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (ρ : ℕ → (J → Bool) → State I V)
    (K : ℕ → (I → A) → (I → A) → ℝ) (hK : ∀ t, Stochastic (K t))
    (step : ∀ t, law (ρ (t+1)) (effect M u r) = after (law (ρ t) M) (K t))
    (z : A) (T k : ℕ) (gap : ℝ)
    (sizes : Finset I → Prop) [DecidablePred sizes] (letters : Finset I → ℕ)
    (hk : ∀ B, sizes B → B.card ≤ k)
    (readable : ∀ t < T, ∀ B, sizes B →
      Incidence.Decodes (law (ρ t) (effect M u r)) z B (letters B) a) :
    ((range T).filter (fun t => ∃ B, sizes B ∧
      Incidence.cost (law (ρ t) (effect M u r)) z B ≤
        (letters B : ℝ)*Bits.rate a - gap)).card * (r^k * gap) ≤
      (Fintype.card J : ℝ)*Real.log 2 := by
  have he t := (step t).trans (congrArg (fun p => after p (K t)) (m.read (ρ t)))
  have h := Incidence.all_regions m.rate m.small ha ha'
    (fun _ _ => Equiv.refl I) (fun _ => noise u r) (fun _ => u) (fun _ => m.local_noise)
    K hK (fun t => law (ρ t) (effect M u r)) (fun t => m.stochastic (ρ t))
    he z T k gap sizes letters hk readable
  simpa only [Fintype.card_unit,pow_one] using h

end Margin
end Gacs.Erasure.Probe
