import Kpz.ThermalPressure.LazyTensorSpan

/-!
# The split register estimate up to and including fusion
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open scoped InnerProductSpace

namespace HalfLine
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

variable {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d} {T : Train η R}

open Kpz.Profile Kpz.Profile.Scatter Kpz.Profile.Scatter.Gap Finset
open Kpz.Profile.Scatter.Recovery Kpz.Profile.Casimir Kpz.Profile.Cut Kpz.Rows.Gate

variable {S Z X : Tensor α d} {ρ L : ℝ}


open RectangleModule

variable {a s : ℕ}

/-- The fundamental-site split gate needs no separation from its
fusion point. The estimate holds for the full adjoint isotype. -/
theorem adjoint_gap_paired (P : RectangleModule α d a s) (ha₀ : 1 ≤ a)
    (ha : a < d) (hs : 1 ≤ s) (u t : ℝ) (ht : |t| ≤ 1) :
    AdjointGap (P.pairedAsGate ha₀ ha hs u t ht)
      (spins P.chargeTensor) (36*(halfWidth a s + |u|)) := by
  have hx := P.chargeTensor_covariant ha 0
  have hb : Brackets P.chargeTensor P.chargeTensor := by
    have hh := hx.action.left_scalar (-(chargeCenter d a s : ℂ))
    simpa only [shiftedSpin,Complex.ofReal_zero,mul_zero,neg_zero,
      zero_smul,add_zero,neg_smul,← sub_eq_add_neg] using! hh
  have he : P.shiftedSpin u = P.chargeTensor +
      ((chargeCenter d a s:ℂ)+2 * -(Complex.I * (u:ℂ))) • 1 := by
    rw [shiftedSpin,chargeTensor,add_smul,← add_assoc,sub_add_cancel]
  rw [show 36*(halfWidth a s + |u|) = 18*(2*(halfWidth a s+|u|)) by ring]
  exact adjoint_gap_tensor (P.paired_quadratic ha₀ ha hs ht u) hx.adj hb hx.zero he (by omega)

lemma pair_mem (P : RectangleModule α d a s) {q : One d} (ht : trace q = 0) :
    P.pairCharge q ∈ Submodule.span ℂ (Set.range (spins P.chargeTensor)) := by
  rw [spin_span]
  exact ⟨q,P.chargeTensor_contract ht⟩

variable {N N' : ℕ} {Y : Fin N → Matrix α α ℂ} {Z' : Fin N' → Matrix α α ℂ}

omit [NeZero d] [Nonempty α] in
lemma AdjointGap.change (h : AdjointGap R Y L)
    (he : Submodule.span ℂ (Set.range Y) = Submodule.span ℂ (Set.range Z')) :
    AdjointGap R Z' L := by
  intro F hf W hw
  apply h F _ W (by rwa [he])
  intro i X
  have hi : Y i ∈ Submodule.span ℂ (Set.range Z') := by
    rw [← he]
    exact Submodule.subset_span (Set.mem_range_self i)
  generalize Y i = M at hi ⊢
  induction hi using Submodule.span_induction with
  | mem M hm => obtain ⟨j,rfl⟩ := hm; exact hf _ _
  | zero => simp [ad_apply]
  | add U V _ _ hX hY =>
    have ha (Z : Mat α) : adM (U+V) Z = adM U Z + adM V Z := by
      rw [ad_apply,ad_apply,ad_apply,Matrix.add_mul,Matrix.mul_add]
      abel
    rw [ha,ha,map_add,hX,hY]
  | smul a Y _ hY => rw [ad_smul_left,ad_smul_left,map_smul,hY]

end HalfLine

end Kpz.ThermalPressure

