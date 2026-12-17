import Kpz.YangianCorrected.VariableSeries
import Kpz.YangianCorrected.DoubletBounds

/-!
# A uniform coefficient bound for independent complex perturbations

The level-one generator depends affinely on local correction parameters.
The first coefficient only sees the difference of the two coproducts,
which cancels this affine part. This saves one power of the radius.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalVertex Kpz.ThermalState
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.Yangian.Corrected
namespace Fundamental
open Axis
attribute [local instance 100] LieRing.ofAssociativeRing
variable {α : Type} [Fintype α] [DecidableEq α]
variable {ι : Type}

def linearAction (i k : Fin 2) : Triple (Mat α) →ₗ[ℂ] PairM α (Fin 2) where
  toFun D := coefficientAction (lift D) i k
  map_add' X Y := by
    simp only [coefficientAction,lift,Pi.add_apply,scalar_add,map_add,smul_add]
  map_smul' c X := by
    simp only [coefficientAction,lift,Pi.smul_apply,← embed_def,map_smul]
    exact smul_comm ..

theorem action_pencil (q j : Triple (Mat α)) (s : Finset ι)
    (W : ι → Triple (Mat α)) (c : ι → ℂ) (i k : Fin 2) :
    let D := -(j + ∑ a ∈ s, c a • W a)
    let L := ∑ a ∈ s, c a • linearAction i k (W a)
    coefficientAction (minus q D) i k = coefficientAction (minus q (-j)) i k - L ∧
    coefficientAction (plus q D) i k = coefficientAction (plus q (-j)) i k - L := by
  have ht : ∑ a ∈ s, c a • linearAction i k (W a) =
      coefficientAction (lift (∑ a ∈ s, c a • W a)) i k := by
    change _ = linearAction i k (∑ a ∈ s, c a • W a)
    rw [map_sum]
    simp only [map_smul]
  rw [ht]
  simp only [coefficientAction,minus,plus,Pi.add_apply,Pi.sub_apply,lift,Pi.neg_apply,
    ← embed_def,map_add,map_sub,map_neg,smul_sub,smul_add,smul_neg]
  constructor <;> abel

variable (q j : Triple (Mat α)) (s : Finset ι) (W : ι → Triple (Mat α))

def actionCost (i k : Fin 2) :=
  ‖coefficientAction (minus q (-j)) i k‖ + ‖coefficientAction (plus q (-j)) i k‖ +
    2 * ∑ a ∈ s, ‖linearAction i k (W a)‖

def scaleCost := ∑ i, ∑ k, actionCost q j s W i k

theorem scaleCost_le (i k : Fin 2) : actionCost q j s W i k ≤ scaleCost q j s W := by
  have hh (i k) : 0 ≤ actionCost q j s W i k := by unfold actionCost; positivity
  exact (single_le_sum (fun a _ => hh i a) (mem_univ k)).trans
    (single_le_sum (fun a _ => sum_nonneg fun b _ => hh a b) (mem_univ i))

theorem action_estimate (c : ι → ℂ) {R : ℝ} (hR : 1 ≤ R)
    (hc : ∀ a ∈ s, ‖c a‖ ≤ R) (i k : Fin 2) :
    let D := -(j + ∑ a ∈ s, c a • W a)
    ‖coefficientAction (minus q D) i k - coefficientAction (plus q D) i k‖ ≤ scaleCost q j s W ∧
    ‖coefficientAction (minus q D) i k‖ + ‖coefficientAction (plus q D) i k‖ ≤
      scaleCost q j s W * R := by
  let L := ∑ a ∈ s, c a • linearAction i k (W a)
  let S := ∑ a ∈ s, ‖linearAction i k (W a)‖
  let A := coefficientAction (minus q (-j)) i k
  let B := coefficientAction (plus q (-j)) i k
  have hs : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
  have hl : ‖L‖ ≤ S*R := by
    unfold S
    rw [sum_mul]
    refine (norm_sum_le ..).trans (sum_le_sum fun a ha => ?_)
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (hc _ ha) (norm_nonneg _)
  have hr : (‖A‖ + ‖B‖) ≤ (‖A‖ + ‖B‖)*R :=
    le_mul_of_one_le_right (by positivity) hR
  have ha : ‖A‖ + ‖B‖ + 2 * S ≤ scaleCost q j s W := scaleCost_le q j s W i k
  obtain ⟨h₁,h₂⟩ := action_pencil q j s W c i k
  dsimp only
  rw [h₁,h₂,sub_sub_sub_cancel_right]
  constructor
  · exact (norm_sub_le A B).trans ((le_add_of_nonneg_right (by positivity)).trans ha)
  · refine (add_le_add (norm_sub_le A L) (norm_sub_le B L)).trans ?_
    nlinarith only [hl,hr,mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ R)]

end Fundamental
namespace Chain
variable {ι A : Type} [Ring A] [Algebra ℂ A] (C : Chain ι A)
    {m k n : ℕ} {s t : Finset ι} {c : ι → ℂ}

theorem passage_cut [DecidableEq ι] (hm : m ≤ k) (hn : k ≤ n)
    (hs : C.Inside m k s) (ht : C.Inside k n t)
    (hx : Fundamental.Solution (total C.site m n) (C.parameter m n (s ∪ t) c)
      (C.passage m n (s ∪ t) c))
    (hl : Fundamental.Solution (total C.site m k) (C.parameter m k s c) (C.passage m k s c))
    (hr : Fundamental.Solution (total C.site k n) (C.parameter k n t c) (C.passage k n t c)) :
    C.passage m n (s ∪ t) c =
      Fundamental.convolution (C.passage k n t c) (C.passage m k s c) :=
  Solves.cut (C:=C.vary c) hm hn hs ht hx hl hr

theorem passage_trim (m n : ℕ) (h : t ⊆ s) (hz : ∀ i ∈ s, i ∉ t → c i = 0) :
    C.passage m n s c = C.passage m n t c := by
  rw [passage,passage,parameter,parameter,sum_subset h (fun i hi hit => by
    rw [hz _ hi hit,zero_smul])]

end Chain

namespace Cartesian.Family
open Fundamental
variable {ι α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {C : Family ι (Mat α)} {m n : ℕ} {s : Finset ι}

theorem passage_bound (hc : C.Hermitian) (hmn : m ≤ n)
    (hs : ∀ i ∈ s, m ≤ C.lo i ∧ C.hi i ≤ n) (ht : ∀ c, C.test m n s c) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ c : ι → ℂ, ∀ R : ℝ, 1 ≤ R → (∀ i ∈ s, ‖c i‖ ≤ R) →
      ∀ k, ‖physical (C.encoded.passage m n s c) k‖ ≤ Doublet.majorant D R k := by
  let q := Corrected.total C.encoded.site m n
  let j := ordered C.encoded.site m n
  let K := scaleCost q j s C.encoded.term
  refine ⟨max 1 (4*K),le_max_left ..,fun c R hR hb => ?_⟩
  have hh := action_estimate q j s C.encoded.term c hR hb
  exact (passage_solution hc hmn hs ht c).bound hR (le_max_left ..) (le_max_right ..)
    (fun i k => (hh i k).1) (fun i k => (hh i k).2)

end Cartesian.Family


end Kpz.Yangian.Corrected
