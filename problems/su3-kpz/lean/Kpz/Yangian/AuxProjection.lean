import Kpz.Yangian.AuxExchange
import Kpz.Yangian.LieMetric

/-!
# The auxiliary part of the three-site equation

Let the two physical rapidities vary with slopes 1 and 2, while the
auxiliary rapidity stays at zero. The physical partial trace eliminates
the varying part of the equation exactly. Its remaining constraint,
evaluated on operators supported on the auxiliary factor, asks that they
commute with the level-one action.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian.AuxiliarySpin

variable {N : ℕ} {G : LieAlg N}
  {ι κ ρ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ]

variable (T J : Fin N → Mat ι) (B : Rep G κ) (C : Rep G ρ) (v w : ℝ)

/-- Constant part of the projected intertwining equation. -/
def project : TripleM ι κ ρ →ₗ[ℂ] (Fin N → Mat ι) :=
  LinearMap.pi fun a => trRL.comp
    (LinearMap.mulRight ℂ (linear T J B C 0 v w a + turns T B C a) -
      LinearMap.mulLeft ℂ (linear T J B C 0 v w a - turns T B C a))

lemma project_apply (D : TripleM ι κ ρ) (a : Fin N) :
    project T J B C v w D a = trR (D * (linear T J B C 0 v w a + turns T B C a) -
      (linear T J B C 0 v w a - turns T B C a) * D) := rfl

theorem project_zero (D : TripleM ι κ ρ) (t : ℝ)
    (he : ∀ a, D * (linear T J B C 0 (v+t) (w+2*t) a + turns T B C a) =
      (linear T J B C 0 (v+t) (w+2*t) a - turns T B C a) * D) :
    project T J B C v w D = 0 := by
  funext a
  have h := congrArg trR (he a)
  rw [linear_shift, add_right_comm, add_sub_right_comm, mul_add, add_mul, mul_smul_comm,
    smul_mul_assoc, trR_add, trR_add, trR_smul, trR_smul, spinSlope, trR_one_kron_comm] at h
  rw [project_apply, trR_sub, Pi.zero_apply]
  exact sub_eq_zero.mpr (add_right_cancel h)

variable [Nonempty κ] [Nonempty ρ]

lemma tr_total (a : Fin N) : trR (total T B C a) = T a := by
  simp only [total, first, leg₂, leg₃, trR_add, trR_kron, ntr_kronecker, Rep.ntr_T, ntr_one,
    zero_mul, mul_zero, zero_smul, one_smul, add_zero]

lemma tr_linear (a : Fin N) : trR (linear T J B C 0 v w a) = J a := by
  simp only [linear, first, leg₂, leg₃, trR_add, trR_smul, trR_kron, ntr_kronecker,
    Rep.ntr_T, ntr_one, Complex.ofReal_zero, zero_mul, mul_zero, zero_smul, one_smul,
    smul_zero, add_zero, zero_add]

omit [Nonempty κ] [Nonempty ρ] in
lemma tr_turns (a : Fin N) : trR (turns T B C a) = 0 := by
  simp only [turns, twist, first, leg₂, leg₃, ← mul_kronecker_mul, mul_one, one_mul, trR_add,
    trR_sum, trR_smul, trR_kron, ntr_kronecker, Rep.ntr_T, zero_mul, mul_zero, zero_smul,
    smul_zero, Finset.sum_const_zero, add_zero]

lemma project_first (D : Mat ι) (a : Fin N) :
    project T J B C v w (D ⊗ₖ 1) a = adM D (J a) := by
  rw [project_apply, trR_sub, trR_kron_mul, trR_mul_kron, trR_add, trR_sub, tr_turns, tr_linear,
    add_zero, sub_zero, ad_apply]

omit [Nonempty ρ] in
/-- The slope generators separate the two physical sites. Their commutant
is supported on the auxiliary factor alone. -/
theorem supported (D : TripleM ι κ ρ) (hw : ∀ a, adM (spinSlope B C a) D = 0) :
    ∃ Z : Mat ι, D = Z ⊗ₖ 1 := by
  have h₁ (a : Fin N) : adM D ((1 : Mat ι) ⊗ₖ weighted B C 2 a) = 0 :=
    ad_eq_zero (sub_eq_zero.mp (hw a)).symm
  have h₂ := comm_squared B C 2 D h₁
  simp only [weighted, kronecker_add, kronecker_smul, map_add, map_smul] at h₁ h₂
  have hC (a : Fin N) : adM D ((1 : Mat ι) ⊗ₖ ((1 : Mat κ) ⊗ₖ C.T a)) = 0 := by
    have h := congrArg₂ (· - ·) (h₂ a) (h₁ a)
    rw [add_sub_add_left_eq_sub, ← sub_smul, sub_self] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  have hB (a : Fin N) : adM D ((1 : Mat ι) ⊗ₖ (B.T a ⊗ₖ (1 : Mat ρ))) = 0 := by
    simpa only [hC, smul_zero, add_zero] using h₁ a
  have h (i j : ι) : ∃ z : ℂ, Matrix.of (fun k l => D (i,k) (j,l)) = z • 1 := by
    apply pair_commutant B C
    · intro a
      ext k l
      have hq := hB a
      rw [ad_apply, sub_eq_zero] at hq
      have hh := congrFun (congrFun hq (i,k)) (j,l)
      rw [mul_onekron_apply, onekron_mul_apply] at hh
      simpa only [Matrix.mul_apply, of_apply] using hh
    · intro a
      ext k l
      have hq := hC a
      rw [ad_apply, sub_eq_zero] at hq
      have hh := congrFun (congrFun hq (i,k)) (j,l)
      rw [mul_onekron_apply, onekron_mul_apply] at hh
      simpa only [Matrix.mul_apply, of_apply] using hh
  choose z hz using h
  refine ⟨Matrix.of z, ?_⟩
  ext ⟨i,k⟩ ⟨j,l⟩
  exact congrFun (congrFun (hz i j) k) l

theorem separate [Nonempty ι]
    (hc : ∀ Z : Mat ι, (∀ a, Commute Z (T a)) → (∀ a, Commute Z (J a)) →
      ∃ z : ℂ, Z = z • 1) (D : TripleM ι κ ρ)
    (hp : project T J B C v w D = 0) (ht : trace D = 0)
    (hs : ∀ a, adM (total T B C a) D = 0)
    (hw : ∀ a, adM (spinSlope B C a) D = 0) : D = 0 := by
  obtain ⟨Z,rfl⟩ := supported B C D hw
  have hT (a : Fin N) : Commute Z (T a) := by
    have hq := hs a
    rw [ad_apply, sub_eq_zero] at hq
    have he := congrArg trR hq.symm
    rw [trR_kron_mul, trR_mul_kron, tr_total] at he
    exact he
  have hJ (a : Fin N) : Commute Z (J a) :=
    sub_eq_zero.mp ((project_first T J B C v w Z a).symm.trans (congrFun hp a))
  obtain ⟨z,rfl⟩ := hc Z hT hJ
  rw [smul_kronecker, one_kronecker_one, trace_smul, trace_one, smul_eq_mul] at ht
  rw [(mul_eq_zero.mp ht).resolve_right (by exact_mod_cast Fintype.card_pos.ne'), zero_smul,
    zero_kronecker]

end Kpz.Yangian.AuxiliarySpin

