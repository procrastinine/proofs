import Kpz.ThermalPressure.TraceVariance

/-!
# The first derivative of a transported observable

If the first factor sends an observable into the commutant of all
remaining factors at zero, differentiating the latter produces no
contribution to the transported observable at zero.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.Operator Kronecker MatrixOrder ComplexOrder Topology
open Kpz.Yangian.Thermodynamic
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet

variable {d N k m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {site i : RowIndex k}
    {α : Type} [Fintype α] [DecidableEq α] {A : Rep G α}
    {J I L : Type} [Fintype J] [Fintype I] [Fintype L]
    {D : ℕ} {b : ℂ}


namespace Kpz.ThermalPressure

open Kpz.Yangian.BoundaryRow Kpz.Experiment
open Fin.NatCast

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  (Q : RationalSquare V) (v : Fin N → ℝ) {c : Flows}


lemma first_factor {W U R : ℝ → Mat ι} {X Y Z : Mat ι}
    (hu : Smooth U) (hr : Smooth R) (hw : Smooth W)
    (hp : ∀ t, W t = U t * R t) (hi : ∀ t, W t * (W t)ᴴ = 1)
    (hc : ∀ t, Commute Y (U t)) (h₀ : R 0 * X = Y * R 0)
    (h₁ : deriv R 0 * X - Y * deriv R 0 = R 0 * Z) :
    Ad (W 0) X = Y ∧ deriv (fun t => Ad (W t) X) 0 = Ad (W 0) Z := by
  let f := fun t => R t * X - Y * R t
  have hz : f 0 = 0 := sub_eq_zero.mpr h₀
  have he : (fun t => Ad (W t) X - Y) = fun t => U t * f t * (W t)ᴴ := by
    funext t
    unfold f Ad
    rw [Matrix.mul_sub,← Matrix.mul_assoc,← hp,← Matrix.mul_assoc _ Y,(hc t).eq.symm,
      Matrix.mul_assoc Y,← hp,Matrix.sub_mul,Matrix.mul_assoc Y,hi,Matrix.mul_one]
  have e := congrFun he 0
  simp only [hz,Matrix.mul_zero,Matrix.zero_mul] at e
  refine ⟨sub_eq_zero.mp e,?_⟩
  have sd {g : ℝ → Mat ι} (h : Smooth g) := (h.differentiable (by simp) 0).hasDerivAt
  have hf : HasDerivAt f (R 0 * Z) 0 :=
    (((sd hr).mul_const X).sub ((sd hr).const_mul Y)).congr_deriv h₁
  have hv := ((sd hu).fun_mul hf).fun_mul (sd (smooth_star hw))
  rw [hz,Matrix.mul_zero,zero_add,Matrix.mul_zero,Matrix.zero_mul,add_zero,← Matrix.mul_assoc,
    ← hp] at hv
  have hs := (sd (smooth_Ad hw (contDiff_const (c:=X)))).sub_const Y
  exact hs.unique (he.symm ▸ hv)

omit [NeZero d] in
lemma prefix_commutes (q : One d) (n : ℕ) (hm : n+1 ≤ m) (t : ℝ) :
    Commute (siteHom (Fin d) _ (loc (0:Fin m) q)) (walk Q ((0:Fin m)+1) n t) := by
  refine monodromy_commute _ fun j hj A => loc_comm ?_ q A
  obtain ⟨r,hr⟩ := mem_segment.mp hj
  intro he
  have e : (0 : Fin m) = ((r.val+1 : ℕ) : Fin m) := by
    rw [Nat.cast_add,Nat.cast_one,add_comm,← zero_add (1:Fin m)]
    exact he.trans hr.symm
  have lt : r.val+1 < m := by omega
  have ht := congrArg Fin.val e
  rw [Fin.val_zero,Fin.val_natCast,Nat.mod_eq_of_lt lt] at ht
  omega

def spinFlux (h : Two d) (q : One d) :=
  Complex.I • adM (auxHom (Fin d) (Fin d) q) h

lemma derivative_gate (q : One d) :
    deriv Q.R 0 * auxHom (Fin d) (Fin d) q -
    siteHom (Fin d) (Fin d) q * deriv Q.R 0 = swapM * spinFlux Q.h8 q := by
  have he : swapM * auxHom (Fin d) (Fin d) q = siteHom (Fin d) (Fin d) q * swapM := by
    ext ⟨a,b⟩ ⟨c,e⟩
    rw [swapM_mul_apply,mul_swapM_apply,auxHom_apply,siteHom_apply,kronecker_apply,
      kronecker_apply,mul_comm]
  rw [spinFlux,ad_apply,← Q.derivative,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    ← smul_sub,Matrix.mul_smul,
    smul_smul,Complex.I_mul_I,neg_smul,one_smul,Matrix.mul_sub,neg_sub,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,swapM_mul_swapM,Matrix.one_mul,
    ← Matrix.mul_assoc swapM,he,Matrix.mul_assoc,← Matrix.mul_assoc swapM,
    swapM_mul_swapM,Matrix.one_mul]


omit [NeZero m] in
lemma placed_flux (q : One d) (i : Fin m) :
    deriv (Q.placed i) 0 * auxHom _ (Cfg d m) q -
      siteHom (Fin d) (Cfg d m) (loc i q) * deriv (Q.placed i) 0 =
    Q.placed i 0 * thA i (spinFlux Q.h8 q) := by
  have hd := iterated_linear ((thA i).toLinearMap.restrictScalars ℝ) Q.smooth_R 1 0
  rw [iteratedDeriv_one,iteratedDeriv_one] at hd
  have he : deriv (Q.placed i) 0 = thA i (deriv Q.R 0) := hd
  have hy := congrArg (thA i) (derivative_gate Q q)
  rw [map_sub,map_mul,map_mul,map_mul,thA_aux,thA_site] at hy
  rw [he,Q.placed_zero]
  exact hy

theorem transported_flux (q : One d) (m : ℕ) [NeZero m] :
    transported Q m m q 0 = siteHom _ _ (loc (0:Fin m) q) ∧
    deriv (transported Q m m q) 0 = Ad (walk Q (0:Fin m) m 0) (thA 0 (spinFlux Q.h8 q)) := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    exact first_factor (walk_smooth Q ((0:Fin (n+1))+1) n) (Q.smooth_placed 0)
      (walk_smooth Q 0 (n+1)) (walk_first Q 0 n) (walk_unit Q 0 (n+1))
      (prefix_commutes Q q n le_rfl)
      (by rw [Q.placed_zero,exchangeAt_move]) (placed_flux Q q 0)

end Kpz.ThermalPressure
