import Kpz.ThermalRegister.NearSpin
import Kpz.ThermalCurrent.SparseFrame

/-!
# Comparison of infinitesimal rotations on finitely many sites

The leading term acts on every physical copy of the adjoint action
in the same way. The discrepancies come from moving its coefficients
past the rotating gate and from the local remainder.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Sparse

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {R X Y : PairM α (Fin d)} {A B : Mat α} {ε C D : ℝ}

open Turn Kpz.ThermalTransport Kpz.ThermalState
variable {n : ℕ} {E : Finset (Fin n)} {W : Fin N → Obs d n} {M : ℝ}

lemma local_coupling (V : Rep G (Fin d)) (H : Fin N → Mat α) :
    LocalForm V H 0 (Quadratic.coupling V H) := by
  simp only [LocalForm,Quadratic.coupling,auxHom_apply,siteHom_apply,← mul_kronecker_mul,
    Matrix.mul_one,Matrix.one_mul,zero_smul,add_zero]

lemma site_size (V : Rep G (Fin d)) (a : Fin N) :
    ‖V.T a‖ ≤ Turn.cost V :=
  single_le_sum (f:=fun j => ‖V.T j‖) (fun _ _ => norm_nonneg _) (mem_univ a)

variable [Nonempty α] [NeZero d]

namespace NearSpin

theorem off_bound (h : NearSpin V R ε C X) (hu : Rᴴ*R = 1) {i j : Fin n} (hi : i ≠ j) :
    ‖adM (thA j X) (thA i R)‖ ≤ ε*C*(2+Turn.cost V) := by
  obtain ⟨H,hH,he⟩ := h.approx
  let Q := Quadratic.coupling V H
  have h₁ : ‖adM (thA i R) (thA j Q)‖ ≤ ε*C*Turn.cost V := by
    refine ((local_coupling V H).linear n).off_bound (VertexOff.vertex V hi.symm R) (fun a => ?_)
    have hb := (norm_vertex i _).trans (hH a).comm
    rwa [ad_apply,map_sub,map_mul,map_mul,thA_aux] at hb
  have h₂ := ad_bound (thA i R) (thA j (X-Q))
  have hr := (norm_vertex i _).trans_eq (norm_unitary hu)
  have ht := h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left hr (by norm_num))
    ((norm_vertex j _).trans he) (norm_nonneg _) (by norm_num))
  rw [map_sub,map_sub] at ht
  rw [ad_skew,norm_neg]
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add ht h₁).trans_eq (by ring))

lemma commuted (h : Coefficient R ε C A) (hu : Rᴴ*R = 1) (b : Fin N) :
    ‖adM (Rᴴ * siteHom α _ (V.T b) * R) (auxHom α _ A)‖ ≤ 2*Turn.cost V*(ε*C) := by
  have he := ad_change hu 0 (siteHom α _ (V.T b)) (auxHom α _ A)
  rw [mul_zero,zero_mul,zero_sub,norm_neg,ad_eq_zero (aux_site_comm A (V.T b)).symm,
    sub_zero,norm_zero,zero_add,ad_skew (auxHom α _ A) R,norm_neg] at he
  exact he.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    ((norm_siteHom _ _).trans (site_size V b)) (by norm_num)) h.comm
      (norm_nonneg _) (mul_nonneg (by norm_num) (Turn.cost_nonneg V)))

omit [Nonempty α] in
lemma residual (hm : 0 ≤ M) (hx : ∀ a, ‖W a‖ ≤ M) (he : ‖X‖ ≤ ε*C)
    (hy : ‖Y‖ ≤ Turn.cost V) (E : Finset (Fin n)) :
    ‖amplify V W (adM Y X) - adM (amplify V W Y) (∑ j ∈ E, thA j X)‖ ≤
    2 * liftCost V * M * Turn.cost V * (1+(E.card:ℝ)) * (ε*C) := by
  have hl := liftCost_nonneg V
  have ht := Turn.cost_nonneg V
  have hs : ‖∑ j ∈ E, thA j X‖ ≤ (E.card:ℝ)*(ε*C) := by
    refine (norm_sum_le_of_le E (n:=fun _ => ε*C) (fun j _ =>
      (norm_vertex j X).trans he)).trans_eq ?_
    simp
  refine (norm_sub_le ..).trans ((add_le_add
    ((amplify_bound hx V _).trans (mul_le_mul_of_nonneg_left
      ((ad_bound ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left hy (by norm_num))
        he (norm_nonneg _) (by positivity))) (by positivity)))
    ((ad_bound ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      ((amplify_bound hx V Y).trans (mul_le_mul_of_nonneg_left hy (by positivity)))
      (by norm_num)) hs (norm_nonneg _) (by positivity)))).trans_eq (by ring))

theorem lift_bound (h : NearSpin V R ε C X) (hu : Rᴴ*R = 1)
    (ha : Adjoint V W) (he : ∀ a, OnSites E (W a))
    (hm : 0 ≤ M) (hx : ∀ a, ‖W a‖ ≤ M) (b : Fin N) :
    let Y := Rᴴ * siteHom α _ (V.T b) * R
    ‖amplify V W (adM Y X) - adM (amplify V W Y) (∑ j ∈ E, thA j X)‖ ≤
    2 * liftCost V * M * Turn.cost V * (1+(E.card:ℝ)) * (ε*C) * (1+Turn.cost V) := by
  let Y := Rᴴ * siteHom α _ (V.T b) * R
  obtain ⟨H,hH,hx'⟩ := h.approx
  have ht := Turn.cost_nonneg V
  have hp := h.scale
  have hc := h.nonneg
  have hy : ‖Y‖ ≤ Turn.cost V :=
    (sandwich_norm hu _).trans ((norm_siteHom _ _).trans (site_size V b))
  have h₁ := residual hm hx hx' hy E
  have h₂ := (local_coupling V H).error_bound ha he hm hx (Y:=Y)
    (by positivity : 0 ≤ 2*Turn.cost V*(ε*C)) (fun a => commuted (hH a) hu b)
  simp only [map_sub,Finset.sum_sub_distrib] at h₁
  rw [sub_sub_sub_comm] at h₁
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end NearSpin

end Kpz.ThermalCurrent.Sparse

