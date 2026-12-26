import Kpz.ThermalPressure.KernelSwap

/-!
# Holomorphic overlaps of transported local vectors

This supplies the kernels of the adjoint rows. For commuting unitary rows
the overlap of two adjoint images is the overlap of the two images with the
rapidities interchanged.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalCurrent.Laurent
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Swap
variable {d : ℕ} [NeZero d] {α γ : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype γ] [DecidableEq γ] [Nonempty γ]
  {η : Bond d} {β : ℝ} {G : GibbsLimit η β} (R : Gate α d) (S : Gate γ d) {M : PairM α γ}

/-- The observable carried by the second row. -/
def rightSeen (n : ℕ) (A : Obs d (edges n+1)) : Joint (α × γ) d (edges n+1) :=
  turnBy (eA2 γ (R.Uk (n+2))) (eB2 α (turnBy (tailRow S (n+2))ᴴ (siteHom γ _ A)))

/-- The observable carried by the first row, after exchanging the registers. -/
def leftSeen (M : PairM α γ) (n : ℕ) (A : Obs d (edges n+1)) : Joint (α × γ) d (edges n+1) :=
  turnBy (auxHom (α × γ) _ Mᴴ)
    (turnBy (eB2 α (S.Uk (n+2))) (eA2 γ (turnBy (tailRow R (n+2))ᴴ (siteHom α _ A))))

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma lifted_units (k : ℕ) {n : ℕ} :
    (eA2 γ (R.Uk (r:=n) k)) * (eA2 γ (R.Uk k))ᴴ = 1 ∧
    (eA2 γ (R.Uk (r:=n) k))ᴴ * (eA2 γ (R.Uk k)) = 1 ∧
    (eB2 α (S.Uk (r:=n) k)) * (eB2 α (S.Uk k))ᴴ = 1 ∧
    (eB2 α (S.Uk (r:=n) k))ᴴ * (eB2 α (S.Uk k)) = 1 := by
  simp only [← eA2_conjTranspose,← eB2_conjTranspose,← map_mul,(R.Uk_unitary k).1,
    (R.Uk_unitary k).2,(S.Uk_unitary k).1,(S.Uk_unitary k).2,map_one,and_self]

lemma right_incoming (y : Loc d) (n : ℕ) :
    turnBy ((joinGate R S).Uk (r:=edges n+1) (n+2))ᴴ (rightSeen R S n (inBox n 0 y)) =
      eB2 α (fullSweep S y n) := by
  have h := lifted_units (n:=edges n+1) R S (n+2)
  rw [rightSeen,join_head,conjTranspose_mul,← turnBy_comp,turnBy_remove h.2.1,
    ← eB2_conjTranspose,turnBy_right]
  exact congrArg _ (physical_incoming S y n)

lemma left_incoming (h : Swaps M R.R S.R) (x : Loc d) (n : ℕ) :
    turnBy ((joinGate R S).Uk (r:=edges n+1) (n+2))ᴴ (leftSeen R S M n (inBox n 0 x)) =
      turnBy (auxHom (α × γ) _ Mᴴ) (eA2 γ (fullSweep R x n)) := by
  have hu := lifted_units (n:=edges n+1) R S (n+2)
  have he : ((joinGate R S).Uk (r:=edges n+1) (n+2))ᴴ * auxHom (α × γ) _ Mᴴ =
      auxHom (α × γ) _ Mᴴ * ((R.stack S).Uk (n+2))ᴴ := by
    rw [← conjTranspose_auxHom,← conjTranspose_mul,head_interchange h,conjTranspose_mul]
  rw [leftSeen,turnBy_comp,he,← turnBy_comp,head_stack,conjTranspose_mul,← turnBy_comp,
    turnBy_remove hu.2.2.2,← eA2_conjTranspose,turnBy_left]
  exact congrArg _ (congrArg _ (physical_incoming R x n))

omit [Nonempty α] [Nonempty γ] in
lemma right_shift (y : Loc d) (n : ℕ) : rightSeen R S n (box η β y n) =
    rightSeen R S n (inBox n 0 y) - gibbs (chainH η n) β (inBox n 0 y) • 1 := by
  have hu := lifted_units (n:=edges n+1) R S (n+2)
  have ht : (tailRow S (n+2) : Joint γ d (edges n+1))ᴴ *
      (tailRow S (n+2) : Joint γ d (edges n+1))ᴴᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact (tail_unit S _).1
  rw [rightSeen,rightSeen,site_box,turn_shift ht,map_sub,map_smul,map_one,turn_shift hu.1]
  rfl

omit [Nonempty α] [Nonempty γ] in
lemma left_shift (hm : Mᴴ * M = 1) (x : Loc d) (n : ℕ) : leftSeen R S M n (box η β x n) =
    leftSeen R S M n (inBox n 0 x) - gibbs (chainH η n) β (inBox n 0 x) • 1 := by
  have hu := lifted_units (n:=edges n+1) R S (n+2)
  have ht : (tailRow R (n+2) : Joint α d (edges n+1))ᴴ *
      (tailRow R (n+2) : Joint α d (edges n+1))ᴴᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact (tail_unit R _).1
  have hv : auxHom (α × γ) (Cfg d (edges n+1)) Mᴴ * (auxHom (α × γ) _ Mᴴ)ᴴ = 1 := by
    rw [conjTranspose_auxHom,conjTranspose_conjTranspose,← map_mul,hm,map_one]
  rw [leftSeen,leftSeen,site_box,turn_shift ht,map_sub,map_smul,map_one,turn_shift hu.2.2.1,
    turn_shift hv]
  rfl

lemma turn_norm {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {U : Matrix ι ι ℂ}
    (hu : U * Uᴴ = 1) (X : Matrix ι ι ℂ) : ‖turnBy U X‖ ≤ ‖X‖ := by
  have h₁ : ‖U‖ = 1 := norm_unitary (mul_eq_one_comm.mp hu)
  have h₂ : ‖Uᴴ‖ = 1 := by rw [Matrix.l2_opNorm_conjTranspose,h₁]
  rw [turnBy]
  refine (norm_mul_le _ _).trans ?_
  rw [h₂,mul_one]
  refine (norm_mul_le _ _).trans ?_
  rw [h₁,one_mul]

lemma left_bound (hm : Mᴴ * M = 1) (η : Bond d) (β : ℝ) (x : Loc d) :
    ∃ K, ∀ n, ‖leftSeen R S M n (box η β x n)‖ ≤ K := by
  obtain ⟨K,hK⟩ := box_bound η β α x
  refine ⟨K,fun n => ?_⟩
  have hu := lifted_units (n:=edges n+1) R S (n+2)
  have hv : auxHom (α × γ) (Cfg d (edges n+1)) Mᴴ * (auxHom (α × γ) _ Mᴴ)ᴴ = 1 := by
    rw [conjTranspose_auxHom,conjTranspose_conjTranspose,← map_mul,hm,map_one]
  have ht : (tailRow R (n+2) : Joint α d (edges n+1))ᴴ *
      (tailRow R (n+2) : Joint α d (edges n+1))ᴴᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact (tail_unit R _).1
  refine (turn_norm hv _).trans ((turn_norm hu.2.2.1 _).trans ?_)
  rw [norm_eA2_eq]
  exact (turn_norm ht _).trans (hK n)

omit [Nonempty α] in
lemma incoming_gibbs {Z : Gate α d} (T : Train η Z) (β : ℝ) (n : ℕ)
    (A : Joint α d (edges n+1)) : gibbs (T.centre n) β A =
      gibbs (T.energy false n) β (turnBy (Z.Uk (n+2))ᴴ A) := by
  have hu := Z.Uk_unitary (r:=edges n+1) (n+2)
  rw [Train.centre,turnBy_gibbs (U:=(Z.Uk (r:=edges n+1) (n+2))ᴴ)
    (by rw [conjTranspose_conjTranspose]; exact hu.2) β (T.cut _ _),T.cut_incoming]
  rfl

/-- Two local vectors carried by the two rows, at one common cut. -/
theorem swap_limit (T : Train η (joinGate R S)) (T₂ : Train η S)
    (h : Swaps M R.R S.R) (hm : Mᴴ * M = 1) (h₁ : Buffered η β R) (h₂ : Buffered η β S)
    {x y : Loc d} {X Y : G.form.H}
    (hx : Tendsto (fun k => G.form.embed (finiteSweep R x k)) atTop (𝓝 X))
    (hy : Tendsto (fun k => G.form.embed (finiteSweep S y k)) atTop (𝓝 Y)) :
    Tendsto (fun n => gibbs (T.centre n) β
      ((leftSeen R S M n (box η β x n))ᴴ * rightSeen R S n (box η β y n)))
      atTop (𝓝 ⟪X,Y⟫_ℂ) := by
  have hm' : Mᴴᴴ * Mᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hm
  have ha := swept_approximates T (left_incoming R S h x) (((h₁ x).eA γ).turn hm') hx
  have hb := swept_approximates T (right_incoming R S y) ((h₂ y).eB α) hy
  have hz : Tendsto (fun n => gibbs (T.centre n) β (rightSeen R S n (box η β y n)))
      atTop (𝓝 0) := by
    refine (swept_mean T T₂ ((h₂ y).eB α) (h₂ y)).congr fun n => ?_
    rw [right_shift,gibbs_sub,gibbs_smul,gibbs_one _ _ (T.centre_herm n),mul_one,
      incoming_gibbs T β n,right_incoming]
  obtain ⟨K,hK⟩ := left_bound (R:=R) (S:=S) hm η β x
  have hc : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun n => gibbs (T.centre n) β
      (leftSeen R S M n (box η β x n))ᴴ) := by
    refine ⟨K,?_⟩
    rw [eventually_map]
    filter_upwards with n
    refine (norm_gibbs_le _ _ _ (T.centre_herm n)).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact hK n
  have ht := (ha.pairing hb).add (isBoundedUnder_le_mul_tendsto_zero hc hz)
  rw [add_zero] at ht
  refine ht.congr fun n => ?_
  rw [right_shift,left_shift R S hm,shift_covariance (T.centre_herm n)]

omit [NeZero d] [Nonempty α] [Nonempty γ] in
lemma left_star (n : ℕ) (A : Obs d (edges n+1)) :
    (leftSeen R S M n A)ᴴ = auxHom (α × γ) _ Mᴴ *
      turnBy (eB2 α (S.Uk (n+2))) (eA2 γ (turnBy (tailRow R (n+2))ᴴ (siteHom α _ Aᴴ))) *
      auxHom (α × γ) _ M := by
  rw [leftSeen,← turnBy_star,← turnBy_star,← eA2_conjTranspose,← turnBy_star,conjTranspose_siteHom,
    turnBy,conjTranspose_auxHom,conjTranspose_conjTranspose]

end Swap

section
variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} {R S : SpectralRow Q} {c : Flows}

omit [NeZero d] [NeZero m] in
lemma real_inverse (R : SpectralRow Q) (u : ℝ) :
    Ring.inverse (blockGate m (R.U u)) = (cellGate (rowGate R u) m).Rᴴ :=
  unit_inverse (cellGate (rowGate R u) m).unit_left

/-- Overlaps of transported local vectors extend to both strips. -/
theorem swap_kernel (hr : Reflective R) (hs : Reflective S) (hc : width c + 1 ≤ m)
    (g : GibbsLimit (Q.cellEnergy hc) 1) {U W : ℝ → g.form.H →L[ℂ] g.form.H}
    {E B : ℂ → ℂ → Matrix (R.Aux × S.Aux) (R.Aux × S.Aux) ℂ}
    (he : StripField E) (hb : StripField B) (hreal : ∀ u v : ℝ, B u v = (E u v)ᴴ)
    (hunit : ∀ u v : ℝ, (E u v)ᴴ * E u v = 1)
    (hswap : ∀ u v : ℝ, Swaps (E u v) (cellGate (rowGate R u) m).R (cellGate (rowGate S v) m).R)
    (h₁ : ∀ u, Buffered (Q.cellEnergy hc) 1 (cellGate (rowGate R u) m))
    (h₂ : ∀ v, Buffered (Q.cellEnergy hc) 1 (cellGate (rowGate S v) m))
    (hu : ∀ u x, Tendsto (fun k => g.form.embed (finiteSweep (cellGate (rowGate R u) m) x k))
      atTop (𝓝 (U u (g.form.embed x))))
    (hw : ∀ v y, Tendsto (fun k => g.form.embed (finiteSweep (cellGate (rowGate S v) m) y k))
      atTop (𝓝 (W v (g.form.embed y)))) (x y : Loc (d^m)) :
    Nonempty (StripKernel (fun u v => ⟪U u (g.form.embed x),W v (g.form.embed y)⟫_ℂ)) := by
  obtain ⟨r,hx,hy⟩ := common_support x y
  let η := Q.cellEnergy hc
  let F := fun w (_ : ℂ) => gA S.Aux (blockGate m (R.U w))
  let F' := fun w (_ : ℂ) => gA S.Aux (Ring.inverse (blockGate m (R.U w)))
  let H := fun (_ : ℂ) z => gB R.Aux (blockGate m (S.U z))
  let H' := fun (_ : ℂ) z => gB R.Aux (Ring.inverse (blockGate m (S.U z)))
  have hF : StripField F := (StripField.first (analytic_strip (row_gate R m))).hom (gA S.Aux)
  have hF' : StripField F' := (StripField.first (analytic_strip (row_inverse R m))).hom (gA S.Aux)
  have hH : StripField H := (StripField.second (analytic_strip (row_gate S m))).hom (gB R.Aux)
  have hH' : StripField H' :=
    (StripField.second (analytic_strip (row_inverse S m))).hom (gB R.Aux)
  have hxb : ∃ M, ∀ n, ‖siteHom (R.Aux × S.Aux) (Cfg (d^m) (edges n+1)) (box η 1 x n)ᴴ‖ ≤ M := by
    obtain ⟨M,hM⟩ := box_bound η 1 (R.Aux × S.Aux) x
    exact ⟨M,fun n => by
      rw [← conjTranspose_siteHom,Matrix.l2_opNorm_conjTranspose]; exact hM n⟩
  have h₃ := Observables.crossed (r:=r) hH hF hH' hF' hxb
  have h₄ := Observables.crossed (r:=r) hF hH hF' hH' (box_bound η 1 (R.Aux × S.Aux) y)
  have hA := (((Observables.register hb).mul h₃).mul (Observables.register he)).mul h₄
  obtain ⟨K,_⟩ := pair_kernel R S hc hr hs hA
    (f:=fun u v => ⟪U u (g.form.embed x),W v (g.form.embed y)⟫_ℂ) (fun u v => by
      have hp := swap_limit (G:=g) (cellGate (rowGate R u) m) (cellGate (rowGate S v) m)
        (pairTrain R S hc u v) (rowTrain S hc v) (hswap u v) (hunit u v)
        (h₁ u) (h₂ v) (hu u x) (hw v y)
      refine hp.congr' ?_
      filter_upwards [eventually_ge_atTop r] with n hn
      rw [left_star,near_second _ _ (box_central η 1 hx n).adjoint hn,rightSeen,
        near_first _ _ (box_central η 1 hy n) hn,← real_inverse,← real_inverse,← hreal]
      rfl)
  exact ⟨K⟩

end
end Kpz.ThermalPressure.Kernel
