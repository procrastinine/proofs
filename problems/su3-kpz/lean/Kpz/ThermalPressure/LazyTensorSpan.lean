import Kpz.ThermalPressure.LazyProbeGap

/-!
# Testing the quadratic estimate on the entire spin span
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


/-- The transposed matrix-unit coordinates indexed by a single
finite type, as for other charge families. -/
def spins (X : Tensor α d) (i : Fin (d*d)) :=
  Gap.block X (finProdFinEquiv.symm i)

omit [NeZero d] [Nonempty α] [Fintype α] [DecidableEq α] in
@[simp] lemma spins_entry (X : Tensor α d) (i j : Fin d) :
    spins X (finProdFinEquiv (i,j)) = X i j := by
  simp only [spins,Equiv.symm_apply_apply,Gap.block]

def probeMap (X : Tensor α d) : One d →ₗ[ℂ] Mat α where
  toFun q := Scatter.contract q X
  map_add' p q := by
    simp only [Scatter.contract,Matrix.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' z q := by
    simp only [Scatter.contract,Matrix.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum,
      RingHom.id_apply]

omit [NeZero d] [Nonempty α] [Fintype α] [DecidableEq α] in
lemma probe_one (X : Tensor α d) : probeMap X 1 = trace X := by
  change Scatter.contract 1 X = _
  simp [Scatter.contract,Matrix.one_apply,ite_smul,trace]

omit [NeZero d] [Nonempty α] [Fintype α] [DecidableEq α] in
lemma probe_entry (X : Tensor α d) (i j : Fin d) :
    probeMap X (single j i 1) = X i j := by
  change Scatter.contract _ X = _
  simp [Scatter.contract,single_apply,ite_smul,ite_and]

omit [NeZero d] [Nonempty α] [Fintype α] [DecidableEq α] in
theorem spin_span (X : Tensor α d) :
    Submodule.span ℂ (Set.range (spins X)) = LinearMap.range (probeMap X) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    exact ⟨_,probe_entry X _ _⟩
  rintro _ ⟨q,rfl⟩
  change Scatter.contract q X ∈ _
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span
      (show X j i ∈ Set.range (spins X) from ⟨_,spins_entry X j i⟩))

omit [Nonempty α] [Fintype α] [DecidableEq α] in
lemma probe_exists (X : Tensor α d) (ht : trace X = 0) {Q : Mat α}
    (hQ : Q ∈ Submodule.span ℂ (Set.range (spins X))) :
    ∃ q : One d, trace q = 0 ∧ Scatter.contract q X = Q := by
  rw [spin_span X] at hQ
  obtain ⟨q,rfl⟩ := hQ
  refine ⟨q - (ntr q) • 1, ?_, ?_⟩
  · rw [trace_sub,trace_smul,trace_one,ntr,smul_eq_mul]
    have hn : (Fintype.card (Fin d):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp
    ring
  · change probeMap X _ = _
    rw [map_sub,map_smul,probe_one,ht,smul_zero,sub_zero]

theorem adjoint_gap_tensor (h : Gap.Quadratic (gateTensor R) S ρ L)
    (hs : Zᴴ = Z) (hz : Brackets Z Z) (ht : trace Z = 0) {z : ℂ}
    (he : S = Z + z • 1) (hd : 2 ≤ d) :
    AdjointGap R (spins Z) (18*L) := by
  intro F hf Q hQ
  obtain ⟨q,hq,rfl⟩ := probe_exists Z ht hQ
  have hg := on_tensor_lie F hz (W:=Z) (fun i j Y => by
    simpa only [spins_entry] using (hf (finProdFinEquiv (i,j)) Y).symm)
  have hu : trace (onTensor F Z) = 0 := by rw [on_tensor_trace,ht,map_zero]
  rw [← on_tensor_probe]
  exact tracial_probe_gap h hs hg hu he hd hq

end HalfLine

end Kpz.ThermalPressure

