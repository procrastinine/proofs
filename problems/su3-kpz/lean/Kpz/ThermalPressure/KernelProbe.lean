import Kpz.ThermalPressure.KernelRun

/-!
# The double row at two rapidities

The matrix element of a product of two rows between local vectors is an
expectation at the cut. It is holomorphic in both rapidities. When the two
gates become unitary in another basis of the register, the value of the
continuation is a matrix element of the row of that unitary gate.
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

section Probe
variable {d : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
  {η : Bond d} {β : ℝ} {G : GibbsLimit η β}

/-- Two centred local observables, one on each side of the cut. -/
def probe (η : Bond d) (β : ℝ) (Z : Gate α d) (x y : Loc d) (n : ℕ) : Joint α d (edges n+1) :=
  (turnBy (Z.Uk (n+2)) (siteHom α _ (box η β x n)))ᴴ *
    turnBy (tailRow Z (n+2))ᴴ (siteHom α _ (box η β y n))

lemma shift_covariance {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Matrix ι ι ℂ}
    (hh : Hᴴ = H) (β : ℝ) (X Y : Matrix ι ι ℂ) (a b : ℂ) :
    gibbs H β ((X - a • 1)ᴴ * (Y - b • 1)) = covariance H X Y β +
      gibbs H β (X - a • 1)ᴴ * gibbs H β (Y - b • 1) := by
  have h₁ := gibbs_one H β hh
  simp only [covariance,connected,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    gibbs_sub,gibbs_smul,h₁]
  ring

lemma turn_shift {ι : Type} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ} (hu : U * Uᴴ = 1)
    (X : Matrix ι ι ℂ) (a : ℂ) : turnBy U (X - a • 1) = turnBy U X - a • 1 := by
  rw [turnBy,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,hu]
  rfl

omit [Nonempty α] in
lemma site_box (v : Loc d) (n : ℕ) : siteHom α _ (box η β v n) =
    siteBox α n v - gibbs (chainH η n) β (inBox n 0 v) • 1 := by
  rw [box,map_sub,map_smul,map_one]; rfl

lemma tail_mean {Z : Gate α d} (T : Train η Z) (β : ℝ) (y : Loc d) :
    Tendsto (fun n => gibbs (T.centre n) β (turnBy (tailRow Z (n+2))ᴴ (siteHom α _ (box η β y n))))
      atTop (𝓝 0) := by
  obtain ⟨r,hr⟩ := y.2
  have hb : ∀ᶠ n in atTop, ‖inBox n 0 y‖ ≤ (d:ℝ)^(2*r+1) * ‖y‖ := by
    filter_upwards [eventually_ge_atTop r] with n hn
    have h' := (show Supported y r from hr).op_norm n 0 (by omega)
    rwa [Nat.cast_zero,neg_zero] at h'
  have h := end_limit η β true (fun n => T.local_term (edges n) true)
    (fun n => fixed_central (show Supported y r from hr) n) hb
  refine h.congr fun n => ?_
  have hk : n+2 ≤ edges n+1 := by unfold edges; omega
  have hu := tail_unit (n:=edges n+1) Z (n+2)
  rw [Train.centre,turnBy_gibbs hu.1 β (T.cut _ _),T.cut_outgoing hk,turnBy_restore hu.2,
    site_box,gibbs_sub,gibbs_smul,gibbs_one _ _ ((T.local_term _ true).hermitian η),mul_one]
  rfl

theorem probe_limit {Z : Gate α d} {T : Train η Z} {U : G.form.H →L[ℂ] G.form.H}
    (h : T.Compresses G U) (x y : Loc d) :
    Tendsto (fun n => gibbs (T.centre n) β (probe η β Z x y n)) atTop
      (𝓝 ⟪G.form.embed x,U (G.form.embed y)⟫_ℂ) := by
  obtain ⟨M,hM⟩ := box_bound η β α x
  have hb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun n => gibbs (T.centre n) β
      (turnBy (Z.Uk (n+2)) (siteHom α _ (box η β x n)))ᴴ) := by
    refine ⟨M,?_⟩
    rw [eventually_map]
    filter_upwards with n
    refine (norm_gibbs_le _ _ _ (T.centre_herm n)).trans ?_
    have hu := Z.Uk_unitary (r:=edges n+1) (n+2)
    have ht : ‖turnBy (Z.Uk (n+2)) (siteHom α _ (box η β x n))‖ ≤ M := by
      rw [turnBy]
      refine (norm_mul_le _ _).trans ?_
      have h₁ : ‖(Z.Uk (r:=edges n+1) (n+2))ᴴ‖ ≤ 1 := by
        rw [Matrix.l2_opNorm_conjTranspose]
        exact (norm_unitary hu.1).le
      have h₂ : ‖Z.Uk (r:=edges n+1) (n+2) * siteHom α _ (box η β x n)‖ ≤ M := by
        refine (norm_mul_le _ _).trans ?_
        refine (mul_le_of_le_one_left (norm_nonneg _) (norm_unitary hu.1).le).trans (hM n)
      exact (mul_le_of_le_one_right (norm_nonneg _) h₁).trans h₂
    rwa [Matrix.l2_opNorm_conjTranspose]
  have ht := (h.pairing y x).add (isBoundedUnder_le_mul_tendsto_zero hb (tail_mean T β y))
  rw [add_zero] at ht
  refine ht.congr fun n => ?_
  have hu := (Z.Uk_unitary (r:=edges n+1) (n+2)).2
  have hv : (tailRow Z (n+2) : Joint α d (edges n+1))ᴴ *
      (tailRow Z (n+2) : Joint α d (edges n+1))ᴴᴴ = 1 := by
    rw [conjTranspose_conjTranspose]; exact (tail_unit Z _).1
  rw [probe,site_box,site_box,turn_shift hu,turn_shift hv,
    shift_covariance (T.centre_herm n)]
  rfl

end Probe

section Join
variable {d : ℕ} [NeZero d] {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {η : Bond d}

omit [NeZero d] in
lemma sweep_last {R : Term ι d} (h : IsUnit R) (Y : Term κ d) (n : ℕ) :
    SemiconjBy (eA2 κ (ThermalDefect.sweep R (n+1))) (eB2 ι (thA (Fin.last n) Y))
      (eA2 κ (thA (Fin.last n) R) * eB2 ι (thA (Fin.last n) Y) *
        eA2 κ (thA (Fin.last n) (Ring.inverse R))) := by
  let V := (((List.finRange n).map Fin.castSucc).reverse.map (fun i => thA i R)).prod
  have he : ThermalDefect.sweep R (n+1) = thA (Fin.last n) R * V := by
    rw [ThermalDefect.sweep,lI,List.finRange_succ_last,List.reverse_append,List.map_append,
      List.prod_append]
    simp [V]
  have hc : Commute (eA2 κ V) (eB2 ι (thA (Fin.last n) Y)) := by
    unfold V
    rw [map_list_prod]
    refine Commute.list_prod_left _ _ fun z hz => ?_
    simp only [List.mem_map,List.mem_reverse] at hz
    obtain ⟨_,⟨_,⟨a,_,rfl⟩,rfl⟩,rfl⟩ := hz
    exact comm_eA2_eB2 (Fin.castSucc_lt_last a).ne R Y
  have hr : eA2 κ (thA (Fin.last n) (Ring.inverse R)) * eA2 κ (thA (Fin.last n) R) = 1 := by
    rw [← map_mul,← map_mul,Ring.inverse_mul_cancel _ h,map_one,map_one]
  rw [SemiconjBy,he,map_mul]
  calc
    _ = eA2 κ (thA (Fin.last n) R) * (eA2 κ V * eB2 ι (thA (Fin.last n) Y)) := by
      rw [Matrix.mul_assoc]
    _ = eA2 κ (thA (Fin.last n) R) * eB2 ι (thA (Fin.last n) Y) *
        (eA2 κ (thA (Fin.last n) (Ring.inverse R)) * eA2 κ (thA (Fin.last n) R)) * eA2 κ V := by
      rw [hc.eq,hr,Matrix.mul_one,Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Two rows pass their joint input through every interval. -/
theorem through_join {R X : Term ι d} {S Y : Term κ d} (h : Through η R X) (g : Through η S Y) :
    Through η (gA κ R * gB ι S) (incoming X S Y) := by
  have hr : gA κ R * gA κ (Ring.inverse R) = 1 := by
    rw [← map_mul,Ring.mul_inverse_cancel _ h.invertible,map_one]
  have hs : gB ι S * gB ι (Ring.inverse S) = 1 := by
    rw [← map_mul,Ring.mul_inverse_cancel _ g.invertible,map_one]
  have hu : (gA κ R * gB ι S) * (gB ι (Ring.inverse S) * gA κ (Ring.inverse R)) = 1 := by
    calc
      _ = gA κ R * (gB ι S * gB ι (Ring.inverse S)) * gA κ (Ring.inverse R) := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hs,Matrix.mul_one,hr]
  have hi : IsUnit (gA κ R * gB ι S) := isUnit_iff_exists_inv.mpr ⟨_,hu⟩
  have hv : Ring.inverse (gA κ R * gB ι S) =
      gB ι (Ring.inverse S) * gA κ (Ring.inverse R) := by
    calc
      _ = Ring.inverse (gA κ R * gB ι S) * ((gA κ R * gB ι S) *
          (gB ι (Ring.inverse S) * gA κ (Ring.inverse R))) := by rw [hu,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,Ring.inverse_mul_cancel _ hi,Matrix.one_mul]
  refine ⟨hi,fun n => ?_⟩
  have h₁ := ((g.interval n).map (eB2 ι)).add_right (sweep_first g.invertible X n)
  have h₂ := ((h.interval n).map (eA2 κ)).add_right (sweep_last h.invertible (exitTerm S Y) n)
  have he : exitTerm (gA κ R * gB ι S) (incoming X S Y) =
      gA κ (exitTerm R X) + gA κ R * gB ι (exitTerm S Y) * gA κ (Ring.inverse R) := by
    rw [exitTerm,hv,← leaving_eq g.invertible]
    rfl
  have k₁ : (eB2 ι) (inserted η Y n) + eB2 ι (thA 0 (Ring.inverse S)) * eA2 κ (thA 0 X) *
      eB2 ι (thA 0 S) = inserted η (incoming X S Y) n := by
    rw [inserted,inserted,incoming,map_add,map_add,map_mul,map_mul,thA_gB,thA_gB,thA_gB,thA_gA,
      free,eB2_site,free,add_assoc]
  have k₂ : eB2 ι (ThermalDefect.outgoing η (exitTerm S Y) n) + eA2 κ (thA 0 X) =
      eA2 κ (inserted η X n) + eB2 ι (thA (Fin.last n) (exitTerm S Y)) := by
    rw [inserted,ThermalDefect.outgoing,map_add,map_add,free,eB2_site,free,eA2_site]
    abel
  have k₃ : eA2 κ (ThermalDefect.outgoing η (exitTerm R X) n) + eA2 κ (thA (Fin.last n) R) *
      eB2 ι (thA (Fin.last n) (exitTerm S Y)) * eA2 κ (thA (Fin.last n) (Ring.inverse R)) =
      ThermalDefect.outgoing η (exitTerm (gA κ R * gB ι S) (incoming X S Y)) n := by
    rw [he,ThermalDefect.outgoing,ThermalDefect.outgoing,map_add,map_add,map_mul,map_mul,thA_gB,
      thA_gA,thA_gA,thA_gA,free,eA2_site,free,add_assoc]
  rw [k₁,k₂] at h₁
  rw [k₃] at h₂
  rw [sweep_split]
  exact h₂.mul_left h₁

/-- A row in another basis of the register. -/
theorem through_turn {Z X : Term ι d} {L D : Matrix ι ι ℂ} (h : Through η Z X) (hl : L * D = 1) :
    Through η (auxHom ι (Fin d) L * Z * auxHom ι (Fin d) D)
      (auxHom ι (Fin d) L * X * auxHom ι (Fin d) D) := by
  have hd : D * L = 1 := mul_eq_one_comm.mp hl
  have hf (k : Type) [Fintype k] [DecidableEq k] : auxHom ι k D * auxHom ι k L = 1 := by
    rw [← map_mul,hd,map_one]
  have hf' (k : Type) [Fintype k] [DecidableEq k] : auxHom ι k L * auxHom ι k D = 1 := by
    rw [← map_mul,hl,map_one]
  have hm {k : Type} [Fintype k] [DecidableEq k] (A B : Matrix (ι × k) (ι × k) ℂ) :
      auxHom ι k L * A * auxHom ι k D * (auxHom ι k L * B * auxHom ι k D) =
        auxHom ι k L * (A * B) * auxHom ι k D := by
    calc
      _ = auxHom ι k L * A * (auxHom ι k D * auxHom ι k L) * B * auxHom ι k D := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hf k,Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have hu : (auxHom ι (Fin d) L * Z * auxHom ι (Fin d) D) *
      (auxHom ι (Fin d) L * Ring.inverse Z * auxHom ι (Fin d) D) = 1 := by
    rw [hm,Ring.mul_inverse_cancel _ h.invertible,Matrix.mul_one,hf']
  have hi : IsUnit (auxHom ι (Fin d) L * Z * auxHom ι (Fin d) D) :=
    isUnit_iff_exists_inv.mpr ⟨_,hu⟩
  have hv : Ring.inverse (auxHom ι (Fin d) L * Z * auxHom ι (Fin d) D) =
      auxHom ι (Fin d) L * Ring.inverse Z * auxHom ι (Fin d) D := by
    calc
      _ = Ring.inverse _ * ((auxHom ι (Fin d) L * Z * auxHom ι (Fin d) D) *
          (auxHom ι (Fin d) L * Ring.inverse Z * auxHom ι (Fin d) D)) := by
        rw [hu,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,Ring.inverse_mul_cancel _ hi,Matrix.one_mul]
  refine ⟨hi,fun n => ?_⟩
  have hx (i : Fin (n+1)) (Y : Term ι d) :
      free η ι n + thA i (auxHom ι (Fin d) L * Y * auxHom ι (Fin d) D) =
        auxHom ι _ L * (free η ι n + thA i Y) * auxHom ι _ D := by
    rw [Matrix.mul_add,Matrix.add_mul,map_mul,map_mul,thA_aux,thA_aux]
    exact congrArg (· + _) (free_turn hl _).symm
  rw [exitTerm,hv,hm,hm,sweep_turn hd hl,inserted,ThermalDefect.outgoing,hx,hx]
  have he := (h.interval n).eq
  rw [SemiconjBy,hm,hm]
  exact congrArg (fun A => auxHom ι _ L * A * auxHom ι _ D) he

end Join

lemma trainOf_centre {d : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {η : Bond d} {R : Gate α d} {X : Term α d} (h : Through η R.R X) (hx : Xᴴ = X) (n : ℕ) :
    (trainOf h hx).centre n = energy η R.R R.Rᴴ (exitTerm R.R X) n :=
  energy_train η (T:=trainOf h hx) (X:=fun b => if b then exitTerm R.R X else X)
    (fun _ _ => rfl) n

private lemma turned_product {A : Type} [Fintype A] [DecidableEq A] {L D U X S : Matrix A A ℂ}
    (h : D * L = 1) : (L * U * D) * (L * X * D) * (L * S * D) = L * (U * X * S) * D := by
  calc
    _ = L * U * (D * L) * X * (D * L) * S * D := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h,Matrix.mul_one,Matrix.mul_one]; simp only [Matrix.mul_assoc]

section Double
variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} {R S : SpectralRow Q} {c : Flows}

namespace Metric
variable {w z : ℂ} {L D : Matrix (R.Aux × S.Aux) (R.Aux × S.Aux) ℂ} (h : Metric R S w z L D)
include h

theorem through (hc : width c + 1 ≤ m) : Through (Q.cellEnergy hc) (cellGate h.site m).R
    (auxHom _ (Fin (d^m)) L * jointInput R S m c w z * auxHom _ (Fin (d^m)) D) := by
  rw [h.cell]
  exact through_turn (through_join (R.gate.through hc h.first) (S.gate.through hc h.second)) h.left

/-- The unitary pair of gates passes its joint input through every interval. -/
def train (hc : width c + 1 ≤ m) : Train (Q.cellEnergy hc) (cellGate h.site m) :=
  trainOf (h.through hc) (h.input_star hc)

omit [NeZero d] in
lemma turned_gate : auxHom _ (Fin (d^m)) L * (pairField R S m c).R w z * auxHom _ (Fin (d^m)) D =
    (cellGate h.site m).R := h.cell.symm

omit [NeZero d] in
lemma turned_star : auxHom _ (Fin (d^m)) L * (pairField R S m c).S w z * auxHom _ (Fin (d^m)) D =
    (cellGate h.site m).Rᴴ := by
  have hu := (R.gate.toHolomorphic.block m).unit w h.first
  have hv := (S.gate.toHolomorphic.block m).unit z h.second
  have hr : gA S.Aux (blockGate m (R.U w)) * gA S.Aux (Ring.inverse (blockGate m (R.U w))) = 1 := by
    rw [← map_mul,Ring.mul_inverse_cancel _ hu,map_one]
  have hs : gB R.Aux (blockGate m (S.U z)) * gB R.Aux (Ring.inverse (blockGate m (S.U z))) = 1 := by
    rw [← map_mul,Ring.mul_inverse_cancel _ hv,map_one]
  have hd := (h.flat (ι:=Fin (d^m)))
  have hi : (cellGate h.site m).R * (auxHom _ (Fin (d^m)) L * (pairField R S m c).S w z *
      auxHom _ (Fin (d^m)) D) = 1 := by
    rw [h.cell]
    calc
      _ = auxHom _ (Fin (d^m)) L * (gA S.Aux (blockGate m (R.U w)) * gB R.Aux (blockGate m (S.U z))) *
          (auxHom _ (Fin (d^m)) D * auxHom _ (Fin (d^m)) L) * (pairField R S m c).S w z *
          auxHom _ (Fin (d^m)) D := by simp only [Matrix.mul_assoc]
      _ = auxHom _ (Fin (d^m)) L * (gA S.Aux (blockGate m (R.U w)) *
          (gB R.Aux (blockGate m (S.U z)) * gB R.Aux (Ring.inverse (blockGate m (S.U z)))) *
          gA S.Aux (Ring.inverse (blockGate m (R.U w)))) * auxHom _ (Fin (d^m)) D := by
        rw [hd.2,Matrix.mul_one]; simp only [pairField,Matrix.mul_assoc]
      _ = 1 := by rw [hs,Matrix.mul_one,hr,Matrix.mul_one,hd.1]
  calc
    _ = (cellGate h.site m).Rᴴ * ((cellGate h.site m).R * (auxHom _ (Fin (d^m)) L *
        (pairField R S m c).S w z * auxHom _ (Fin (d^m)) D)) := by
      rw [← Matrix.mul_assoc,(cellGate h.site m).unit_left,Matrix.one_mul]
    _ = _ := by rw [hi,Matrix.mul_one]

lemma centre (hc : width c + 1 ≤ m) (n : ℕ) : (h.train hc).centre n =
    auxHom _ _ L * (pairField R S m c).energy (Q.cellEnergy hc) n w z * auxHom _ _ D := by
  have hx : (pairField R S m c).Y w z = (pairField R S m c).R w z * jointInput R S m c w z *
      (pairField R S m c).S w z :=
    leaving_eq ((S.gate.toHolomorphic.block m).unit z h.second) _ _
  have he : auxHom _ (Fin (d^m)) L * (pairField R S m c).Y w z * auxHom _ (Fin (d^m)) D =
      exitTerm (cellGate h.site m).R (auxHom _ (Fin (d^m)) L * jointInput R S m c w z *
        auxHom _ (Fin (d^m)) D) := by
    rw [exitTerm,unit_inverse (cellGate h.site m).unit_left,← h.turned_star (m:=m) (c:=c),
      ← h.turned_gate (m:=m) (c:=c),turned_product (h.flat (ι:=Fin (d^m))).2,hx]
  rw [train,trainOf_centre,CutField.energy,energy_turn _ h.left h.right,h.turned_gate,
    h.turned_star,he]

end Metric
end Double
end Kpz.ThermalPressure.Kernel
