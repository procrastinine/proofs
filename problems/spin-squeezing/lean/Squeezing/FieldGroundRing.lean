module

public import Squeezing.FieldGroundConditional
public import Squeezing.OneState

@[expose] public section

/-!
# A finite-range U(1) chain with order and no field squeezing

On each nearest-neighbor bond of a ring, add the positive exchange
defect and the same defect conditioned on occupation of the next site.
All coefficients are fixed. This Hamiltonian conserves Q and fails to
commute with the total X spin, while the fully aligned product is still
a ground vector. The spontaneous magnetization saturates and the best
readout cost is one at every positive field.
-/

noncomputable section
namespace Squeezing.FieldGround
open Ward GuardHilbert TowerIdentity ChainOperators Exchange Conjecture HybridQuench Filter
open scoped InnerProductSpace Topology

section General

variable {N : ℕ} {K H : Op N}

theorem aligned_add (hk : Ground K 0 (plusX N)) (hH : Ground H 0 (plusX N)) :
    Ground (K+H) 0 (plusX N) := by
  refine ⟨hk.symmetric.add hH.symmetric,hk.unit,?_,?_⟩
  · rw [add_apply,hk.eigen,hH.eigen,Complex.ofReal_zero,zero_smul,add_zero]
  · intro v
    have h₁ := hk.minimum v
    have h₂ := hH.minimum v
    rw [expval,add_apply,inner_add_right,Complex.add_re]
    unfold expval at h₁ h₂
    linarith

theorem not_commute_add (hk : Commute K (jx N)) (hn : ¬ Commute H (jx N)) :
    ¬ Commute (K+H) (jx N) := by
  intro hc
  exact hn (by simpa only [add_sub_cancel_left] using! hc.sub_left hk)

end General

namespace Ring

/-- Offsets in the cyclic site group. -/
def right {k : ℕ} (i : Fin (k+3)) : Fin (k+3) := i+⟨1,by omega⟩
def third {k : ℕ} (i : Fin (k+3)) : Fin (k+3) := i+⟨2,by omega⟩

theorem right_ne {k : ℕ} (i : Fin (k+3)) : right i ≠ i := by
  intro h
  have h' : (⟨1,by omega⟩ : Fin (k+3)) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have h'' : (1:ℕ) = 0 := congrArg Fin.val h'
  exact one_ne_zero h''

theorem third_ne_left {k : ℕ} (i : Fin (k+3)) : third i ≠ i := by
  intro h
  have h' : (⟨2,by omega⟩ : Fin (k+3)) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have h'' : (2:ℕ) = 0 := congrArg Fin.val h'
  omega

theorem third_ne_right {k : ℕ} (i : Fin (k+3)) : third i ≠ right i := by
  intro h
  have h' : (⟨2,by omega⟩ : Fin (k+3)) = ⟨1,by omega⟩ := add_left_cancel h
  have h'' : (2:ℕ) = 1 := congrArg Fin.val h'
  omega

def model (k : ℕ) : Op (k+3) :=
  exchange id right (fun _ => 1) + conditionedSum id right third (fun _ => 1)

theorem ground (k : ℕ) : Ground (model k) 0 (plusX (k+3)) :=
  aligned_add (exchange_aligned _ _ _ (fun _ => zero_le_one))
    (conditionedSum_ground _ _ _ _ (fun _ => zero_le_one))

theorem conserved (k : ℕ) : Commute (model k) (jz (k+3)) :=
  (Rotational.exchange _ _ _).z.add_left (conditionedSum_charge _ _ _ _)

theorem asymmetric (k : ℕ) : ¬ Commute (model k) (jx (k+3)) :=
  not_commute_add (Rotational.exchange _ _ _).x
    (conditionedSum_not_rotational _ _ _ _ third_ne_left third_ne_right (fun _ => zero_le_one)
      ⟨0,zero_lt_one,Ne.symm (right_ne 0)⟩)

def family : Family where
  sites k := k+3
  growing := tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono fun _ _ => by omega
  H := model
  hermitian k := (ground k).symmetric

theorem aligned : AlignedEdge family := Eventually.of_forall fun k => ⟨0,ground k⟩

/-- The order of limits in Broken gives transverse symmetry breaking
at zero temperature even in this absence of field squeezing. -/
theorem obstruction :
    chargeInvariant family ∧ (∀ k, ¬ Commute (family.H k) (jx (family.sites k))) ∧
    Broken family ∧ ¬ Selectable family :=
  ⟨conserved,asymmetric,aligned.broken,aligned.not_selectable⟩

theorem field_cost (k : ℕ) {h e : ℝ} {ψ : Space (k+3)} (hh : 0 < h)
    (gs : Ground (field (model k) (jx (k+3)) h) e ψ) (q : ℝ) :
    squeezeWitness ψ q ↔ 1 ≤ q := by
  have hx := saturated_field (ground k) gs hh
  exact ⟨saturated_floor gs.unit hx,loosen (saturated_witness (by positivity) gs.unit hx)⟩

/-- The same fixed polarized initial state is stationary in zero field.
This assertion does not impose a positive-temperature energy match. -/
theorem polarized_cost (k : ℕ) (t q : ℝ) :
    squeezeWitness (Protection.schrodinger (model k) t (plusX (k+3))) q ↔ 1 ≤ q := by
  have he := (ground k).eigen
  rw [Complex.ofReal_zero,zero_smul] at he
  rw [fixes_of_kills he]
  exact ⟨saturated_floor (plusX_norm _) (aligned_mean _),
    loosen (saturated_witness (by positivity) (plusX_norm _) (aligned_mean _))⟩

end Ring
end Squeezing.FieldGround
