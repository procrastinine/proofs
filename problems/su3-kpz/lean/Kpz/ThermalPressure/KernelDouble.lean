import Kpz.ThermalPressure.KernelProbe

/-!
# Matrix elements of the double row on local vectors

Write a pair of local observables as finitely many gates near the cut.
Replacing the adjoint gates by inverses continues their expectation to
complex rapidities. At conjugate rapidities the same formula describes the
row of the unitary paired gate.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Carried
variable {d r n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  (η : Bond d) (β : ℝ)

/-- The two local observables with the gates near the cut, where `F` stands for
the gate and `B` for its inverse. -/
def carried (r : ℕ) (x y : Loc d) (F B : Term α d) (n : ℕ) : Joint α d (edges n+1) :=
  (run (headRun r n) F * (siteHom α _ (box η β x n))ᴴ * run (headRun r n).reverse B) *
    (run (tailRun r n).reverse B * siteHom α _ (box η β y n) * run (tailRun r n) F)

omit [Nonempty α] in
lemma turned_adjoint {ι : Type} [Fintype ι] [DecidableEq ι] (U X : Matrix ι ι ℂ) :
    (turnBy U X)ᴴ = U * Xᴴ * Uᴴ := by
  simp only [turnBy,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma probe_carried (Z : Gate α d) {x y : Loc d} (hx : Supported x r) (hy : Supported y r)
    (hn : r ≤ n) : probe η β Z x y n = carried η β r x y Z.R Z.Rᴴ n := by
  rw [probe,near_head Z (box_central η β hx n) hn,near_tail Z (box_central η β hy n) hn,
    turned_adjoint,turnBy,conjTranspose_conjTranspose,run_star,run_star]
  rfl

omit [Nonempty α] in
lemma carried_turn {L D : Matrix α α ℂ} (h : L * D = 1) (x y : Loc d) (F B : Term α d) :
    auxHom α _ L * carried η β r x y F B n * auxHom α _ D =
      carried η β r x y (auxHom α _ L * F * auxHom α _ D) (auxHom α _ L * B * auxHom α _ D) n := by
  have h' : D * L = 1 := mul_eq_one_comm.mp h
  have hf : auxHom α (Cfg d (edges n+1)) D * auxHom α _ L = 1 := by rw [← map_mul,h',map_one]
  have hm (A B : Joint α d (edges n+1)) : auxHom α _ L * (A * B) * auxHom α _ D =
      (auxHom α _ L * A * auxHom α _ D) * (auxHom α _ L * B * auxHom α _ D) := by
    calc
      _ = auxHom α _ L * A * (1 * B) * auxHom α _ D := by simp only [Matrix.mul_assoc,Matrix.one_mul]
      _ = _ := by rw [← hf]; simp only [Matrix.mul_assoc]
  unfold carried
  rw [conjTranspose_siteHom]
  simp only [hm,run_turn h' h,free_turn h]

namespace Observables
lemma carried {F B : ℂ → ℂ → Term α d} (hf : StripField F) (hb : StripField B) (x y : Loc d) :
    Observables (fun n w z => Kernel.carried η β r x y (F w z) (B w z) n) := by
  have hx : ∃ M, ∀ n, ‖(siteHom α (Cfg d (edges n+1)) (box η β x n))ᴴ‖ ≤ M := by
    obtain ⟨M,hM⟩ := box_bound η β α x
    exact ⟨M,fun n => by rw [Matrix.l2_opNorm_conjTranspose]; exact hM n⟩
  have h₁ := Observables.run (r:=r+1) hf (l:=headRun r) fun _ => headRun_length
  have h₂ := Observables.run (r:=r+1) hb (l:=fun n => (headRun r n).reverse)
    fun _ => by rw [List.length_reverse]; exact headRun_length
  have h₃ := Observables.run (r:=r+1) hb (l:=fun n => (tailRun r n).reverse)
    fun _ => by rw [List.length_reverse]; exact tailRun_length
  have h₄ := Observables.run (r:=r+1) hf (l:=tailRun r) fun _ => tailRun_length
  exact ((h₁.mul (Observables.fixed hx)).mul h₂).mul
    ((h₃.mul (Observables.fixed (box_bound η β α y))).mul h₄)

end Observables
end Carried

section
variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} {R S : SpectralRow Q} {c : Flows}

omit [NeZero m] in
lemma common_support {k : ℕ} [NeZero k] (x y : Loc k) :
    ∃ r, Supported x r ∧ Supported y r := by
  obtain ⟨r,hr⟩ := x.2
  obtain ⟨s,hs⟩ := y.2
  exact ⟨r+s,HL_mono (Iv_subset (by omega) (by push_cast; omega)) hr,
    HL_mono (Iv_subset (by omega) (by push_cast; omega)) hs⟩

/-- At real rapidities the energy at the cut is that of the unitary pair, and in the other
basis the continued expectation is a Gibbs expectation. -/
lemma Metric.raw_value {w z : ℂ} {L D : Matrix (R.Aux × S.Aux) (R.Aux × S.Aux) ℂ}
    (h : Metric R S w z L D) (hc : width c + 1 ≤ m) (n : ℕ)
    (A : Joint (R.Aux × S.Aux) (d^m) (edges n+1)) :
    raw (Q.cellEnergy hc) 1 ((pairField R S m c).energy (Q.cellEnergy hc) n w z) A =
      gibbs ((h.train hc).centre n) 1 (auxHom _ _ L * A * auxHom _ _ D) *
      raw (Q.cellEnergy hc) 1 ((pairField R S m c).energy (Q.cellEnergy hc) n w z) 1 := by
  have he : raw (Q.cellEnergy hc) 1 ((h.train hc).centre n) 1 =
      raw (Q.cellEnergy hc) 1 ((pairField R S m c).energy (Q.cellEnergy hc) n w z) 1 := by
    have ht := raw_turn (Q.cellEnergy hc) h.right h.left
      ((pairField R S m c).energy (Q.cellEnergy hc) n w z) 1
    rwa [Matrix.mul_one,(h.flat (ι:=Cfg (d^m) (edges n+1))).1,← h.centre] at ht
  rw [← raw_turn _ h.right h.left,← h.centre,raw_gibbs _ _ ((h.train hc).centre_herm n),he]

/-- At real rapidities the carried observables give the matrix element of the two rows. -/
lemma pair_carried {hc : width c + 1 ≤ m} {g : GibbsLimit (Q.cellEnergy hc) 1}
    {U W : g.form.H →L[ℂ] g.form.H} {u v : ℝ} (hu : (rowTrain R hc u).Compresses g U)
    (hw : (rowTrain S hc v).Compresses g W) {r : ℕ} {x y : Loc (d^m)}
    (hx : Supported x r) (hy : Supported y r) :
    Tendsto (fun n => gibbs ((pairTrain R S hc u v).centre n) 1
      (carried (Q.cellEnergy hc) 1 r x y ((pairField R S m c).R u v)
        ((pairField R S m c).S u v) n)) atTop
      (𝓝 ⟪g.form.embed x,W (U (g.form.embed y))⟫_ℂ) := by
  refine (probe_limit (hu.append hw) x y).congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn
  rw [probe_carried _ 1 _ hx hy hn]
  have hR : (joinGate (cellGate (rowGate R u) m) (cellGate (rowGate S v) m)).R =
      (pairField R S m c).R u v := join_gate _ _
  have hS : (joinGate (cellGate (rowGate R u) m) (cellGate (rowGate S v) m)).Rᴴ =
      (pairField R S m c).S u v := by
    have h₁ : Ring.inverse (blockGate m (R.U u)) = (cellGate (rowGate R u) m).Rᴴ :=
      unit_inverse (cellGate (rowGate R u) m).unit_left
    have h₂ : Ring.inverse (blockGate m (S.U v)) = (cellGate (rowGate S v) m).Rᴴ :=
      unit_inverse (cellGate (rowGate S v) m).unit_left
    rw [join_gate,conjTranspose_mul,gA_conjTranspose,gB_conjTranspose]
    exact (congrArg₂ (· * ·) (congrArg (gB R.Aux) h₂) (congrArg (gA S.Aux) h₁)).symm
  rw [hR] at hS ⊢
  rw [hS]
  rfl

/-- Inside the strip the carried observables give the matrix element of the unitary pair. -/
lemma Metric.inner_value {w z : ℂ} {L D : Matrix (R.Aux × S.Aux) (R.Aux × S.Aux) ℂ}
    (h : Metric R S w z L D) (hr : Reflective R) (hs : Reflective S) (hc : width c + 1 ≤ m)
    {g : GibbsLimit (Q.cellEnergy hc) 1} {P : g.form.H →L[ℂ] g.form.H}
    (hP : (h.train hc).Compresses g P) (hw : w ∈ strip) (hz : z ∈ strip) {r : ℕ}
    {x y : Loc (d^m)} (hx : Supported x r) (hy : Supported y r) :
    Tendsto (fun n => raw (Q.cellEnergy hc) 1 ((pairField R S m c).energy (Q.cellEnergy hc) n w z)
      (carried (Q.cellEnergy hc) 1 r x y ((pairField R S m c).R w z)
        ((pairField R S m c).S w z) n)) atTop
      (𝓝 (⟪g.form.embed x,P (g.form.embed y)⟫_ℂ * (ratio R hc w * ratio S hc z))) := by
  have hn := mul_ne_zero (ratio_ne R hr hc hw) (ratio_ne S hs hc hz)
  have ht := (probe_limit hP x y).mul ((pair_mass hr hs hc hw hz).mul_const
    (ratio R hc w * ratio S hc z))
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop r] with n hn'
  rw [h.raw_value hc n (carried _ 1 r x y _ _ n),carried_turn _ 1 h.left,
    probe_carried _ 1 _ hx hy hn',h.turned_gate,h.turned_star,div_mul_cancel₀ _ hn]

/-- The matrix element of two rows between local vectors, continued to complex rapidities. -/
theorem double_kernel (hr : Reflective R) (hs : Reflective S) (hc : width c + 1 ≤ m)
    (g : GibbsLimit (Q.cellEnergy hc) 1) {U W : ℝ → g.form.H →L[ℂ] g.form.H}
    (hu : ∀ u, (rowTrain R hc u).Compresses g (U u))
    (hw : ∀ v, (rowTrain S hc v).Compresses g (W v)) (x y : Loc (d^m)) :
    ∃ K : StripKernel (fun u v => ⟪g.form.embed x,W v (U u (g.form.embed y))⟫_ℂ),
      ∀ w ∈ strip, ∀ z ∈ strip, ∀ (L D : Matrix (R.Aux × S.Aux) (R.Aux × S.Aux) ℂ)
        (h : Metric R S w z L D) (P : g.form.H →L[ℂ] g.form.H), (h.train hc).Compresses g P →
        K.K w z = ⟪g.form.embed x,P (g.form.embed y)⟫_ℂ := by
  obtain ⟨r,hx,hy⟩ := common_support x y
  let η := Q.cellEnergy hc
  let F := pairField R S m c
  have hA : Observables (fun n w z => carried η 1 r x y (F.R w z) (F.S w z) n) :=
    Observables.carried η 1 F.gate F.inverse x y
  obtain ⟨K,hK⟩ := pair_kernel R S hc hr hs hA
    (f:=fun u v => ⟪g.form.embed x,W v (U u (g.form.embed y))⟫_ℂ)
    (fun u v => pair_carried (hu u) (hw v) hx hy)
  refine ⟨K,fun w hw' z hz L D h P hP => ?_⟩
  refine tendsto_nhds_unique (hK w hw' z hz) ?_
  refine ((h.inner_value hr hs hc hP hw' hz hx hy).div_const (ratio R hc w * ratio S hc z)).trans_eq ?_
  rw [mul_div_cancel_right₀ _ (mul_ne_zero (ratio_ne R hr hc hw') (ratio_ne S hs hc hz))]

end
end Kpz.ThermalPressure.Kernel
