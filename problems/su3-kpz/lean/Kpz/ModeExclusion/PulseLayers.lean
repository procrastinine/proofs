import Kpz.ModeExclusion.PulseTensor
import Kpz.ModeExclusion.PulsePairing

/-!
# The dyadic pairing for a stack of signed spin rows

All row indices, signs and rapidities may vary from one mark to the
next. The accompanying spin cut is the same centred vector as in the
joint spectral representation.
-/
noncomputable section

open Matrix Finset Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre
open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.LaxFamily
open scoped InnerProductSpace

namespace Kpz.ModeExclusion.Quantum

variable {n d : ℕ} [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  {T U : Hs d →L[ℂ] Hs d} {A B : Fin n → Hs d}

def Regular.onSpin (h : Regular T) (n : ℕ) :
    (Fin n → Hs d) →ₗᵢ[ℝ] (Fin n → Hs d) where
  toFun x k := T (x k)
  map_add' x y := funext fun i => T.map_add (x i) (y i)
  map_smul' c x := funext fun i => T.map_smul_of_tower c (x i)
  norm_map' x := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (h.norm_eq (x i)).trans_le (norm_le_pi_norm _ _)) ?_
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    rw [←h.norm_eq (x i)]
    exact norm_le_pi_norm (fun k => T (x k)) i

def Regular.onTrace (h : Regular T) : TraceSpace d →ₗᵢ[ℝ] TraceSpace d :=
  ⟨h.act.toLinearMap.restrictScalars ℝ,h.act.norm_map⟩

def field (k : ℕ) (c : ℂ) (x : Fin n → Hs d) := fun i => c • spread k (x i)

lemma field_add (k : ℕ) (c : ℂ) (x y : Fin n → Hs d) :
    field k c (x+y) = field k c x + field k c y := by
  funext i
  simp only [field,Pi.add_apply,spread_add,smul_add]

lemma field_equivariant (h : Regular T) (ht : ShComm T)
    (k : ℕ) (c : ℂ) (x : Fin n → Hs d) :
    h.onSpin n (field k c x) = field k c (fun i => T (x i)) := by
  funext i
  change T (c • spread k (x i)) = _
  rw [map_smul,spread_equivariant ht]
  rfl

lemma field_transport (ht : SpinRow S T A) (hu : SpinRow S U B) (hc : Commute T U)
    (k : ℕ) (c : ℂ) :
    hu.regular.onSpin n (field k c A) - field k c A =
      (1/2:ℝ) • (ht.regular.onSpin n (field k (2*c) B) - field k (2*c) B) := by
  rw [field_equivariant _ hu.shifts,field_equivariant _ ht.shifts]
  funext i
  simp only [field,Pi.sub_apply,Pi.smul_apply,←smul_sub,←spread_sub,ht.plane hu hc]
  rw [←smul_one_smul ℂ (1/2:ℝ),smul_smul,Complex.real_smul]
  push_cast
  ring_nf

lemma Regular.act_congr {V : Hs d →L[ℂ] Hs d}
    (hV : Regular V) (hT : Regular T) (hU : Regular U) (he : V = T*U) (Y : TraceSpace d) :
    hV.act Y = hT.act (hU.act Y) := by
  subst V
  exact hT.act_mul hU Y

namespace Collection

variable {X : Type} (F : Collection X S)

def assembly (ht : SpinRow S T A) (hc : ∀ z, Commute T (F.row z)) (k m L : ℕ) (r : ℝ) (Y : TraceSpace d) :
    Poisson.Pairing X (Fin n → Hs d) (TraceSpace d) where
  U l := (F.valid_word l).regular.onSpin n
  V l := (F.valid_word l).regular.onTrace
  T := ht.regular.onSpin n
  C l := field k (2*((n:ℂ)/r)) (F.spin l)
  D := field k ((n:ℂ)/r) A
  Y := Y
  pair := LinearMap.restrictScalars₁₂ ℝ ℝ (edgePair k m L)
  contraction := edgePair_norm k m L
  empty := by funext i; simp only [spin_empty,field,Pi.zero_apply,spread_zero,smul_zero]
  start := Regular.act_id Y
  add l u := by
    rw [field_equivariant _ (F.valid_word l).shifts,←field_add]
    exact congrArg (field k _) (funext (F.spin_append l u))
  step l u := by
    exact Regular.act_congr (F.valid_word (l++u)).regular (F.valid_word l).regular
      (F.valid_word u).regular (F.transform_append l u) Y
  plane l := field_transport ht (F.valid_word l) (F.commute_word hc l) _ _
  equivariant l u := (F.valid_word l).edge_equivariant k m L _ _

end Collection

end Kpz.ModeExclusion.Quantum
