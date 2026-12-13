import Kpz.Profile.WaveLocalization

/-!
# Propagation and unitarity for a gate and its inverse

At a general real rapidity the adjoint gate can differ from the original
one by more than a scalar. Fresh sites to the right then use the absorption
estimate for the inverse gate. Once both estimates hold, the tracial rows
are unitary and their fibres are unitary at every momentum.
-/
noncomputable section
open Matrix Real MeasureTheory Filter
open scoped Topology
namespace Kpz.Profile

open Kpz.Rows Kpz.Rows.Gate Kpz.Rows.Finite Kpz.CurrentBound Kpz.Lax Kpz.Setting Kpz.Fibre
variable {α : Type} [Fintype α] [DecidableEq α] {d : ℕ}
variable {G : Gate α d} {C c L : ℝ}

/-- The inverse gate on the same two spaces. -/
def inverseGate (G : Gate α d) : Gate α d where
  R := G.Rᴴ
  unit_left := by rw [conjTranspose_conjTranspose]; exact G.unit_right
  unit_right := by rw [conjTranspose_conjTranspose]; exact G.unit_left

lemma inverseGate_Rg (G : Gate α d) {r : ℕ} (j : Fin r) :
    (inverseGate G).Rg j = (G.Rg j)ᴴ := thA_conjTranspose j _

lemma inverseGate_list (G : Gate α d) (n b m : ℕ) :
    (inverseGate G).Ul (lr n b m) = (G.Pk b m (r := n))ᴴ := by
  induction m with
  | zero => simp [lr,Gate.Pk,Gate.Ul]
  | succ m ih =>
    rw [Gate.Pk,lr]
    by_cases h : b+m < n
    · rw [dite_eq_left h,dite_eq_left h,Gate.Ul_append,ih,conjTranspose_mul]
      simp [Gate.Ul,inverseGate_Rg]
    · rw [dite_eq_right h,dite_eq_right h,Matrix.one_mul,ih]

variable [Nonempty α] [NeZero d]

/-- The unused sites of the adjoint row are read in increasing order
using the inverse one-site gate. -/
private lemma adjoint_gap (ha : (inverseGate G).Absorbs C c L)
    {n r : ℕ} (hr : r ≤ n) (Y : Matrix (Cfg d n) (Cfg d n) ℂ)
    (hY : ∀ j : Fin n, r ≤ (j:ℕ) → (siteMU j).Comm Y) :
    nrmA Y ^ 2 - nrmA (G.TcA Y) ^ 2 ≤
      (C * exp (-(c * ((n-r:ℕ):ℝ) / L))) ^ 2 * nrmA Y ^ 2 := by
  let A := siteHom α (Cfg d n) Y
  let B := G.Uk r * A * (G.Uk r)ᴴ
  have hcomm : ∀ j ∈ lr n r (n-r), (SU α j).Comm B := by
    intro j hj
    have h := (lr_mem _ j hj).1
    have ht := G.comm_Uk_right r h
    exact (SU α j).comm_mul ((SU α j).comm_mul ht.1 (comm_siteHom_of (hY j h))) ht.2
  have hb := ha n (lr n r (n-r)) (lr_nodup _) B hcomm
  have hU : G.Ug = G.Pk r (n-r) (r := n) * G.Uk r := by
    rw [← G.Uk_eq_Ug, ← G.Uk_add, Nat.add_sub_cancel' hr]
  have hZ : G.Pk r (n-r) * B * (G.Pk r (n-r))ᴴ = G.Ug * A * G.Ugᴴ := by
    rw [hU,conjTranspose_mul]
    simp only [B,Matrix.mul_assoc]
  have hnorm : hn B = hn A := by
    have hu := (G.Uk_unitary (r := n) r).1
    have he : (G.Uk (r := n) r)ᴴ * (G.Uk r)ᴴᴴ = 1 := by simpa using hu
    unfold B
    rw [hn_mul_unitary_right he]
    conv_lhs => rw [← conjTranspose_conjTranspose (G.Uk (r := n) r)]
    rw [hn_mul_unitary_left he]
  rw [inverseGate_list,conjTranspose_conjTranspose,hZ,hnorm,lr_length _ (by omega)] at hb
  exact gap_le (G.hn_conj_Ug' A) hb

private lemma adjoint_local_gap (ha : (inverseGate G).Absorbs C c L)
    {a : ℤ} {r : ℕ} {X : Hs d} (hX : X ∈ HL (Iv a r)) (b : ℕ) :
    ‖X‖^2 - ‖EL (Iv a (r+b)) (G.TrowA X)‖^2 ≤
      (C*exp (-(c*b/L)))^2 * ‖X‖^2 := by
  have hm : X ∈ HL (Iv a (r+b)) := HL_mono (Iv_subset (by omega) (by omega)) hX
  have hn : ‖X‖ = nrmA (toMat a (r+b) X) := by
    rw [← norm_emb a,emb_eq_of_mem hm]
  have he := adjoint_gap ha (n := r+b) (r := r) (by omega) (toMat a (r+b) X)
    fun j hj => comm_toMat_of_mem hX (by simp only [Iv,Set.mem_ofPred_eq]; omega)
  rw [G.EL_TrowA (HL_mono (Iv_subset_Ici a (r+b)) hm), hn, norm_emb]
  rwa [show r+b-r=b by omega] at he

theorem tracial_decay_forward (ha : G.Absorbs C c L) (hC : 0 ≤ C) :
    TracialDecay G.Trow C (L/c) := by
  refine ⟨G.shComm_Trow,G.norm_Trow_le,fun _ => G.Trow_mem_H0,?_⟩
  intro r X hX _ hn b
  have h := G.localize_step ha hC (-(r:ℤ)) (2*r+1) b (toMat (-(r:ℤ)) (2*r+1) X)
  rw [emb_eq_of_mem hX] at h
  have hs : Iv (-(r:ℤ)-b) (b+(2*r+1)) ⊆ Iv (-(↑(r+b):ℤ)) (2*(r+b)+1) :=
    Iv_subset (by omega) (by omega)
  refine (norm_sub_EL_le (HL_mono hs (EL_mem _ _)) _).trans (h.trans ?_)
  rw [div_div_eq_mul_div,neg_mul,neg_div,mul_comm (b:ℝ) c]
  exact mul_le_of_le_one_right (by positivity) hn

theorem tracial_decay_adjoint (ha : (inverseGate G).Absorbs C c L)
    (hC : 0 ≤ C) : TracialDecay G.TrowA C (L/c) := by
  have hnorm : ‖G.TrowA‖ ≤ 1 := by
    rw [Gate.TrowA,LinearIsometryEquiv.norm_map]
    exact G.norm_Trow_le
  refine ⟨G.shComm_TrowA,hnorm,fun _ => G.TrowA_mem_H0,?_⟩
  intro r X hX _ hn b
  let I := Iv (-(r:ℤ)) (2*r+1+b)
  have hs : I ⊆ Iv (-(↑(r+b):ℤ)) (2*(r+b)+1) := Iv_subset (by omega) (by omega)
  apply (norm_sub_EL_le (HL_mono hs (EL_mem _ _)) _).trans
  rw [div_div_eq_mul_div,neg_mul,neg_div,mul_comm (b:ℝ) c]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hp := norm_sq_EL I (G.TrowA X)
  have hq := pow_le_pow_left₀ (norm_nonneg _) (G.norm_TrowA_apply_le X) 2
  have hg := adjoint_local_gap ha hX b
  have ht := mul_le_of_le_one_right (sq_nonneg (C*exp (-(c*b/L))))
    (pow_le_one₀ (norm_nonneg _) hn (n := 2))
  have he : ‖G.TrowA X‖^2 - ‖EL I (G.TrowA X)‖^2 = ‖G.TrowA X-EL I (G.TrowA X)‖^2 :=
    sub_eq_iff_eq_add'.mpr hp
  rw [← he]
  exact (sub_le_sub hq le_rfl).trans (hg.trans ht)

/-- Unitarity on the tracial space for gates with two-sided absorption. -/
theorem tracial_unitary (ha : G.Absorbs C c L) (ha' : (inverseGate G).Absorbs C c L)
    (hc : 0 < c) (hL : 0 < L) : G.Trow ∈ unitary (Hs d →L[ℂ] Hs d) := by
  have h₁ := norm_eq_of_local _ (G.norm_Trow_emb ha hc hL)
  have h₂ : ∀ X, ‖G.TrowA X‖ = ‖X‖ := by
    apply norm_eq_of_local
    intro a r Y
    refine le_antisymm (G.norm_TrowA_apply_le _) (norm_ge_of_gap (norm_nonneg _)
      (tendsto_gap (C := C) hc hL (‖emb a r Y‖^2)) (fun b => ?_) (norm_nonneg _))
    have hg := adjoint_local_gap ha' (emb_mem a Y) b
    have hn := pow_le_pow_left₀ (norm_nonneg _)
      (norm_EL_le (Iv a (r+b)) (G.TrowA (emb a r Y))) 2
    exact (sub_le_sub le_rfl hn).trans hg
  rw [Unitary.mem_iff,ContinuousLinearMap.star_eq_adjoint]
  refine ⟨(ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp h₁,?_⟩
  have h := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp h₂
  rwa [Gate.TrowA,ContinuousLinearMap.adjoint_adjoint] at h

theorem fibre_unitary (ha : G.Absorbs C c L) (ha' : (inverseGate G).Absorbs C c L)
    (hC : 0 < C) (hc : 0 < c) (hL : 0 < L) (k : ℝ) :
    G.Tf k ∈ unitary (Kf d →L[ℂ] Kf d) := by
  have hu := tracial_unitary ha ha' hc hL
  have h₁ := G.fibred_Trow ha hC.le hc hL k
  have h₂ := (tracial_decay_adjoint ha' hC.le).fibred hC (div_pos hL hc) k
  rw [Unitary.mem_iff,ContinuousLinearMap.star_eq_adjoint] at hu ⊢
  refine ⟨fibOp_isometry h₁ h₂ hu.1,?_⟩
  unfold Gate.Tf
  rw [← fibOp_adjoint]
  change fibOp G.Trow k * fibOp G.TrowA k = 1
  rw [← fibOp_mul h₁ h₂]
  change fibOp (G.Trow * ContinuousLinearMap.adjoint G.Trow) k = 1
  rw [hu.2,fibOp_one]

end Kpz.Profile
