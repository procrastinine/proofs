import Kpz.LaxFamily.ChargeConj
import Kpz.LaxFamily.SectorChain
import Kpz.Yangian.Local

/-!
# The spin channel of an invariant block

A physical block need not be tracial. Its mean scattering operator need
only commute with rotations. When the register has multiplicity-free
endomorphisms, the operator acts as a single scalar on all spin generators.
This separates the spin calculation from the contraction of other sectors.
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian

namespace Kpz.ThermalCurrent

variable {N : ℕ} {G : LieAlg N} {α : Type*} [Fintype α] [DecidableEq α]
    {A : Rep G α} {E F : Module.End ℂ (Matrix α α ℂ)}

/-- Equivariance of a mean scattering operator. -/
def Covariant (A : Rep G α) (E : Module.End ℂ (Matrix α α ℂ)) : Prop :=
  ∀ b, E ∘ₗ adM (A.T b) = adM (A.T b) ∘ₗ E

namespace Covariant

theorem diagonal (he : Covariant A E) (S : LaxData.Sectors A.T) (j : Fin (S.k+1)) :
    ∃ z : ℂ, ∀ X, E (S.P j X) = z • S.P j X := by
  obtain ⟨z,hz⟩ := S.scalar j E he
  refine ⟨z, fun X => ?_⟩
  rw [← S.sum_apply (E (S.P j X)), Finset.sum_eq_single j]
  · exact LinearMap.congr_fun hz X
  · intro i _ hi
    exact LinearMap.congr_fun (S.inequiv j i (Ne.symm hi) E he) X
  · simp

theorem interchange (he : Covariant A E) (hf : Covariant A F)
    (S : LaxData.Sectors A.T) (X : Matrix α α ℂ) : E (F X) = F (E X) := by
  rw [← S.sum_apply X, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨a, ha⟩ := he.diagonal S i
  obtain ⟨b, hb⟩ := hf.diagonal S i
  rw [hb, ha, map_smul, map_smul, ha, hb, smul_comm]

/-- Coefficients obtained by pairing with the spin generators. -/
def coeff (A : Rep G α) : Matrix α α ℂ →ₗ[ℂ] (Fin N → ℂ) where
  toFun X b := ntr (A.T b * X)
  map_add' X Y := by funext b; simp only [mul_add, ntr_add, Pi.add_apply]
  map_smul' z X := by funext b; simp only [RingHom.id_apply, mul_smul_comm, ntr_smul,
    Pi.smul_apply, smul_eq_mul]

theorem coeff_lc (A : Rep G α) (x : Fin N → ℂ) :
    coeff A (A.lc x) = (A.cT:ℂ) • x := by
  funext b
  exact (A.ntr_T_lc b x).trans (mul_comm _ _)

theorem coeff_ad (A : Rep G α) (θ : Fin N → ℝ) (X : Matrix α α ℂ) :
    coeff A (adM (A.act θ) X) = adH G θ *ᵥ (coeff A X) := by
  funext b
  change ntr (A.T b * adM (A.act θ) X) = ∑ e, adH G θ b e * ntr (A.T e * X)
  rw [ad_apply, Matrix.mul_sub, ntr_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ntr_mul_comm _ (A.act θ), ← Matrix.mul_assoc, ← ntr_sub, ← Matrix.sub_mul]
  unfold Rep.act
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_mul, ntr_sum]
  simp_rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, A.comm, smul_mul_assoc,
    Finset.sum_mul, smul_mul_assoc, ntr_smul, ntr_sum, ntr_smul]
  simp only [adH, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
  rw [G.f_cyc b a e]
  ring

theorem projection (A : Rep G α) : Covariant A (A.lc ∘ₗ coeff A) := by
  intro b
  refine LinearMap.ext fun X => ?_
  have h := coeff_ad A (Pi.single b 1) X
  have h' := A.comm_act_lc (Pi.single b 1) (coeff A X)
  simp only [A.act_single_smul, Complex.ofReal_one, one_smul] at h h'
  rw [LinearMap.comp_apply, LinearMap.comp_apply, h, LinearMap.comp_apply,
    LinearMap.comp_apply, ad_apply, h']

theorem act_comm (he : Covariant A E) (θ : Fin N → ℝ) (X : Matrix α α ℂ) :
    E (adM (A.act θ) X) = adM (A.act θ) (E X) := by
  have h (Y : Matrix α α ℂ) : adM (A.act θ) Y =
      ∑ b, (θ b : ℂ) • adM (A.T b) Y := by
    simp only [ad_apply, Rep.act, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
  rw [h, h, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul]
  exact congrArg _ (LinearMap.congr_fun (he b) X : E (adM (A.T b) X) = adM (A.T b) (E X))

theorem compressed (he : Covariant A E) :
    ∃ a : ℂ, ∀ x, coeff A (E (A.lc x)) = a • x := by
  let L := coeff A ∘ₗ E ∘ₗ A.lc
  let M := LinearMap.toMatrix' L
  have h (x) : M *ᵥ x = coeff A (E (A.lc x)) := LinearMap.toMatrix'_mulVec L x
  have hθ (θ) : Commute (adH G θ) M := by
    refine Matrix.ext_iff_mulVec.2 fun x => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, h, h, ← coeff_ad, ← he.act_comm,
      ad_apply, A.comm_act_lc]
  have hγ (γ) : Commute (adGrp G γ) M := by
    induction γ with
    | one => rw [map_one]; exact Commute.one_left _
    | of θ => rw [adGrp_of]; exact Kpz.Singlet.commute_expI (hθ θ) 1
    | inv_of θ ih =>
      rw [adGrp_inv]
      exact comm_conjTranspose_of_unitary (adGrp_unitary _) ih
    | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy
  obtain ⟨a,ha⟩ := adGrp_fixed (M := M) (𝔤 := G) fun γ => by
    rw [(hγ γ).eq, Matrix.mul_assoc, adGrp_unitary, Matrix.mul_one]
  exact ⟨a, fun x => by rw [← h, ha, smul_mulVec, one_mulVec]⟩

/-- In a multiplicity-free register a covariant channel acts on the whole
spin multiplet by a common scalar, even if the channel is not self-adjoint. -/
theorem spin (he : Covariant A E) (S : LaxData.Sectors A.T) (hc : A.cT ≠ 0) :
    ∃ z : ℂ, ∀ x, E (A.lc x) = z • A.lc x := by
  obtain ⟨a,ha⟩ := he.compressed
  refine ⟨a / A.cT, fun x => ?_⟩
  have h := he.interchange (projection A) S (A.lc x)
  simp only [LinearMap.comp_apply, coeff_lc, ha, map_smul] at h
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr hc)
    (by dsimp only; rw [h, smul_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc)])

theorem act (he : Covariant A E) (S : LaxData.Sectors A.T) (hc : A.cT ≠ 0) :
    ∃ z : ℂ, ∀ v, E (A.act v) = z • A.act v := by
  obtain ⟨z,hz⟩ := he.spin S hc
  exact ⟨z, fun v => by rw [A.act_eq_lc, hz]⟩

/-- Trace preservation follows from covariance and preservation of the
identity, by projection onto the trivial sector. -/
theorem trace (he : Covariant A E) (S : LaxData.Sectors A.T) (h : E 1 = 1)
    (X : Matrix α α ℂ) : ntr (E X) = ntr X := by
  have hp (Y : Matrix α α ℂ) : ∃ a : ℂ, S.P 0 Y = a • (1 : Matrix α α ℂ) := by
    have hy : S.P 0 Y ∈ LinearMap.range (S.P 0) := LinearMap.mem_range_self _ _
    rw [S.range_zero, Submodule.mem_span_singleton] at hy
    exact hy.imp fun _ ha => ha.symm
  have h₁ : S.P 0 1 = 1 := by
    have hmem : (1 : Matrix α α ℂ) ∈ LinearMap.range (S.P 0) := by
      rw [S.range_zero]; exact Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨Y,hY⟩ := hmem
    rw [← hY, S.P_idem]
  have hp' (Y : Matrix α α ℂ) : ntr (S.P 0 Y) = ntr Y := by
    have ht := S.selfadj 0 1 Y
    rw [h₁, conjTranspose_one, Matrix.one_mul, Matrix.one_mul] at ht
    unfold ntr
    rw [ht]
  obtain ⟨a,ha⟩ := hp X
  rw [← hp' (E X), ← he.interchange (S.equivariant 0) S X, ha, map_smul, h,
    ← ha, hp']

end Covariant

end Kpz.ThermalCurrent
