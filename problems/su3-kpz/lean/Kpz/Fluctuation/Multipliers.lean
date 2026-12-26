import Kpz.Fluctuation.Sampling
import Kpz.Profile.WaveFlatStrip

/-!
# Multipliers on the spectral space of charge

A multiplier may depend on the system size. We ask that its action
take every strongly converging sequence in the charge space to one
with the same convergence property. This requirement is stable under
sums, products and uniform approximation.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open MeasureTheory ProbabilityTheory Kpz.Transport Kpz.Fibre Kpz.Profile.Cut
open scoped ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}
  {q Q : Mat (Fin d)} {D : ChargeSpectrum Q κ} {f g : ℕ → ℝ × Ω → ℂ}
  {X Y Z : ℕ → Hs d}

def Inside (D : ChargeSpectrum Q κ) (X : ℕ → Hs d) := ∀ N, X N ∈ D.space

def Multiplies (D : ChargeSpectrum Q κ) (f : ℕ → ℝ × Ω → ℂ) (X Y : ℕ → Hs d) :=
  ∀ N, ∀ᵐ p ∂brillouin ⊗ₘ κ, D.coefficient (Y N) p = f N p * D.coefficient (X N) p

def Preserves (D : ChargeSpectrum Q κ) (f : ℕ → ℝ × Ω → ℂ) : Prop :=
  ∀ X, Inside D X → Strong X → ∃ Y, Inside D Y ∧ Strong Y ∧ Multiplies D f X Y

lemma coefficient_norm {x : Hs d} (hx : x ∈ D.space) : ‖D.coefficient x‖ = ‖x‖ := by
  rw [D.coefficient_of_mem hx,D.transform.norm_map]
  rfl

lemma Multiplies.const (D : ChargeSpectrum Q κ) (X : ℕ → Hs d) (c : ℂ) :
    Multiplies D (fun _ _ => c) X (fun N => c • X N) := by
  intro N
  rw [map_smul]
  exact Lp.coeFn_smul _ _

lemma Multiplies.add (hy : Multiplies D f X Y) (hz : Multiplies D g X Z) :
    Multiplies D (fun N p => f N p + g N p) X (fun N => Y N + Z N) := by
  intro N
  rw [map_add]
  filter_upwards [hy N,hz N,Lp.coeFn_add (D.coefficient (Y N)) (D.coefficient (Z N))]
    with p h₁ h₂ hp
  rw [hp,Pi.add_apply,h₁,h₂,add_mul]

lemma Multiplies.mul (hy : Multiplies D f Y Z) (hx : Multiplies D g X Y) :
    Multiplies D (fun N p => f N p * g N p) X Z := by
  intro N
  filter_upwards [hx N,hy N] with p h₁ h₂
  rw [h₂,h₁,mul_assoc]

namespace Preserves

lemma one (D : ChargeSpectrum Q κ) : Preserves D (fun _ _ => 1) := by
  exact fun X hx hX => ⟨X,hx,hX,fun _ => .of_forall fun _ => (one_mul _).symm⟩

lemma const (D : ChargeSpectrum Q κ) (c : ℂ) : Preserves D (fun _ _ => c) := by
  intro X hx hX
  exact ⟨_,fun N => D.space.smul_mem c (hx N),hX.smul c,Multiplies.const D X c⟩

lemma add (hf : Preserves D f) (hg : Preserves D g) :
    Preserves D (fun N p => f N p + g N p) := by
  intro X hx hX
  obtain ⟨A,ha,hA,he⟩ := hf X hx hX
  obtain ⟨B,hb,hB,hh⟩ := hg X hx hX
  exact ⟨_,fun N => D.space.add_mem (ha N) (hb N),hA.add hB,Multiplies.add he hh⟩

lemma mul (hf : Preserves D f) (hg : Preserves D g) :
    Preserves D (fun N p => f N p * g N p) := by
  intro X hx hX
  obtain ⟨A,ha,hA,he⟩ := hg X hx hX
  obtain ⟨B,hb,hB,hh⟩ := hf A ha hA
  exact ⟨B,hb,hB,Multiplies.mul hh he⟩

lemma pow (hf : Preserves D f) (k : ℕ) : Preserves D (fun N p => f N p ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact one D
  | succ k h => simp only [pow_succ]; exact h.mul hf

lemma sum {ι : Type*} (s : Finset ι) {F : ι → ℕ → ℝ × Ω → ℂ}
    (hf : ∀ i ∈ s, Preserves D (F i)) :
    Preserves D (fun N p => ∑ i ∈ s, F i N p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const D 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

lemma congr (hf : Preserves D f) (he : ∀ N p, f N p = g N p) : Preserves D g :=
  (funext fun N => funext (he N) : f = g) ▸ hf

end Preserves

lemma multiplier_distance (hy : Inside D Y) (hz : Inside D Z)
    (hf : Multiplies D f X Y) (hg : Multiplies D g X Z)
    {δ : ℝ} (N : ℕ) (hδ : ∀ p, ‖f N p - g N p‖ ≤ δ) :
    ‖Y N-Z N‖ ≤ δ * ‖D.coefficient (X N)‖ := by
  rw [← coefficient_norm (D.space.sub_mem (hy N) (hz N)),map_sub]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hf N,hg N,Lp.coeFn_sub (D.coefficient (Y N)) (D.coefficient (Z N))]
    with p h₁ h₂ hp
  rw [hp,Pi.sub_apply,h₁,h₂,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (hδ _) (norm_nonneg _)

lemma multiplier_exists (hd : Function.Surjective D.transform)
    (hm : ∀ N, Measurable (f N)) {C : ℝ} (hb : ∀ N p, ‖f N p‖ ≤ C) (X : ℕ → Hs d) :
    ∃ Y, Inside D Y ∧ Multiplies D f X Y := by
  let V := fun N => D.coefficient (X N)
  let W := fun N p => f N p * V N p
  have hw (N) : MemLp (W N) 2 (brillouin ⊗ₘ κ) := by
    refine ((Lp.memLp (V N)).norm.const_smul C).mono'
      ((hm N).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) (.of_forall fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb N p) (norm_nonneg _)
  refine ⟨fun N => D.inverse hd ((hw N).toLp _),fun N =>
    ChargeSpectrum.inverse_mem hd _,fun N => ?_⟩
  rw [ChargeSpectrum.coefficient_inverse]
  exact (hw N).coeFn_toLp

end Kpz.Fluctuation
