import Kpz.ThermalCurrent.VertexTrainPhysical
import Kpz.ThermalCurrent.VertexGrade

/-!
# Uniform endpoint bounds from the auxiliary graph

Each graph edge contributes at most four divided by its coupling
gap to the rapidity derivative. Summing along a simple path controls
the two endpoints independently of the size of the auxiliary spin.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.ThermalRegister

variable {J : Type} [Fintype J] {S : PairSpectrum A V J}
    {root : J} {z : ℝ → J → ℂ} [Nonempty α] [NeZero d]
    {η : Bond d} {H : Two d} {τ : ℝ} {y : Fin N → ℝ}

namespace TraceTrain

theorem tangent (u : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (phase x) ((-Complex.I * x) / ((u:ℂ) - Complex.I/2*x)^2) u := by
  have h : HasDerivAt (fun v : ℝ => (v:ℂ)) 1 u := by
    simpa using (hasDerivAt_id u).ofReal_comp
  apply ((h.add_const (Complex.I/2*x)).div (h.sub_const (Complex.I/2*x))
    (phase_denom hx u)).congr_deriv
  ring

theorem tangent_norm (u : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ‖deriv (phase x) u‖ = |x| / (u^2 + x^2/4) := by
  rw [(tangent u hx).deriv,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,norm_pow,Complex.sq_norm,Complex.normSq_apply]
  congr 1
  simp
  ring

theorem tangent_le (u : ℝ) {x : ℝ} (hx : x ≠ 0) :
    ‖deriv (phase x) u‖ ≤ 4 / |x| := by
  rw [tangent_norm u hx,div_le_div_iff₀ (by positivity) (abs_pos.mpr hx),
    ← sq,sq_abs]
  nlinarith [sq_nonneg u]

private theorem norm_phase {c : ℂ} (hc : star c * c = 1) : ‖c‖ = 1 := by
  have h := congrArg norm hc
  rw [norm_mul,norm_star,norm_one] at h
  nlinarith [norm_nonneg c]

omit [NeZero d] in
theorem edge (h : S.Labels root z) (u : ℝ) {j k : J} (e : S.graph.Adj j k) :
    ‖deriv (fun v => z v j) u‖ ≤ ‖deriv (fun v => z v k) u‖ + 4 / |S.x j - S.x k| := by
  have hx := sub_ne_zero.mpr (h.gaps e)
  have hd := (((phase_rational hx).differentiable u).hasDerivAt.fun_mul
    (h.differentiable k u).hasDerivAt).deriv
  rw [show (fun v => z v j) = (fun v => phase (S.x j - S.x k) v * z v k)
    from funext (h.step e),hd]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_phase (h.unit u k),norm_phase (phase_unit hx u),
    one_mul,mul_one,add_comm]
  exact add_le_add le_rfl (tangent_le u hx)

omit [Fintype J] in
private theorem walk_bound {G : SimpleGraph J} (f : J → ℝ) (M : ℝ)
    (he : ∀ ⦃j k⦄, G.Adj j k → f j ≤ f k + M) {j k : J} (p : G.Walk j k) :
    f j ≤ f k + p.length * M := by
  induction p with
  | nil => simp
  | cons e p ih =>
    rw [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [he e]

variable {σ : ℝ} {L : ℕ}

omit [NeZero d] in
theorem derivative_le (h : S.Labels root z) (u : ℝ)
    (hs : Fintype.card J ≤ L) (hσ : 0 < σ)
    (hg : ∀ ⦃i j⦄, S.graph.Adj i j → σ/2 ≤ |S.x i - S.x j|) :
    ‖S.op (fun j => deriv (fun v => z v j) u)‖ ≤ L * (8 / σ) := by
  apply Sparse.spectral_norm S (by positivity)
  intro j
  obtain ⟨p,hp⟩ := S.preconnected.exists_isPath j root
  have hs' : p.length ≤ L := le_trans hp.length_lt_natCard.le (by
    rw [Nat.card_eq_fintype_card]; exact hs)
  have hwalk := walk_bound (fun k => ‖deriv (fun v => z v k) u‖) (8 / σ) (G:=S.graph)
    (fun i j e => (edge h u e).trans (add_le_add le_rfl
      ((div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 4) (half_pos hσ) (hg e)).trans_eq
        (by ring)))) p
  simp only [h.root_value,deriv_const',norm_zero,zero_add] at hwalk
  exact hwalk.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs') (by positivity))

end TraceTrain

variable {σ B : ℝ} {L : ℕ}

theorem spectral_train_bound_of_test (he : η.h = toCfg H)
    (hi : Invariant V H) (hy : y ≠ 0) (ht : Test V H τ (V.act y))
    (h : S.Labels root z) (u : ℝ) (hs : Fintype.card J ≤ L) (hσ : 0 < σ)
    (hg : ∀ ⦃i j⦄, S.graph.Adj i j → σ/2 ≤ |S.x i - S.x j|) :
    ∃ T : Train η (spectralGate h u), T.B ≤ 4 * |τ| * L / σ := by
  obtain ⟨T,hT⟩ := spectral_train_exact he hi hy ht h u
  refine ⟨T,hT.le.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (TraceTrain.derivative_le h u hs hσ hg)
    (by positivity : 0 ≤ |τ|/2)).trans_eq (by ring)

omit [Nonempty α] [NeZero d] in
theorem Sparse.GradeClusters.edge_gap {g : J → ℕ} {R : Gate α d}
    (hc : Sparse.GradeClusters S g R σ B L)
    (hσ : 0 < σ) (hlarge : 4*B ≤ σ)
    (hg : ∀ ⦃i j⦄, S.graph.Adj i j → g i = g j + 1 ∨ g j = g i + 1)
    ⦃i j⦄ (e : S.graph.Adj i j) :
    σ/2 ≤ |S.x i - S.x j| := by
  have hh := hc.grade_gap hσ hlarge (j:=i) (k:=j) (by have := hg e; omega)
  rw [← sub_div,abs_div,abs_of_pos hσ,le_div_iff₀ hσ] at hh
  linarith

end Kpz.ThermalCurrent
