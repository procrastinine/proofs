import Kpz.ThermalPressure.KernelPair

/-!
# Two rows that are unitary in a register metric

At complex rapidities the gates of two rows need not be unitary. A change
of basis on the registers can still make their product unitary, and the
joint energy is then Hermitian in the new basis. An expectation at such a
pair of rapidities is bounded by the norm of the observable after the
change of basis, because it comes from an actual Gibbs state.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
open scoped Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.Profile.Cut

/-- A kernel is determined by its values at real rapidities. -/
theorem StripKernel.unique {f : ℝ → ℝ → ℂ} (F H : StripKernel f) {w z : ℂ}
    (hw : w ∈ strip) (hz : z ∈ strip) : F.K w z = H.K w z := by
  have hc : IsPreconnected strip := ThermalPressure.strip_convex.isPreconnected
  have h₀ : ((0:ℝ):ℂ) ∈ strip := strip_real 0
  have ha {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g strip) : AnalyticOnNhd ℂ g strip :=
    hg.analyticOnNhd strip_open
  have hr (v : ℝ) : F.K w v = H.K w v :=
    along_connected hc h₀ (ha (F.left _ (strip_real v))) (ha (H.left _ (strip_real v)))
      (fun u => by rw [F.real,H.real]) hw
  exact along_connected hc h₀ (ha (F.right _ hw)) (ha (H.right _ hw)) hr hz

end Kpz.Profile.Cut

namespace Kpz.ThermalPressure.Kernel

section Sweeps

variable {d n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma list_split (X : Term ι d) (Y : Term κ d) (l : List (Fin n)) (hl : l.Nodup) :
    (l.map fun i => thA i (gA κ X * gB ι Y)).prod =
      eA2 κ (l.map fun i => thA i X).prod * eB2 ι (l.map fun i => thA i Y).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hl
    have hc : Commute (eA2 κ (l.map fun i => thA i X).prod) (eB2 ι (thA i Y)) := by
      rw [map_list_prod]
      refine Commute.list_prod_left _ _ fun z hz => ?_
      simp only [List.map_map,List.mem_map] at hz
      obtain ⟨j,hj,rfl⟩ := hz
      exact comm_eA2_eB2 (fun h : j = i => hi (h ▸ hj)) X Y
    rw [List.map_cons,List.prod_cons,ih hn]
    simp only [List.map_cons,List.prod_cons,map_mul,thA_gA,thA_gB]
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (eB2 ι (thA i Y)),← hc.eq]
    simp only [Matrix.mul_assoc]

lemma sweep_split (X : Term ι d) (Y : Term κ d) (n : ℕ) :
    ThermalDefect.sweep (gA κ X * gB ι Y) n =
      eA2 κ (ThermalDefect.sweep X n) * eB2 ι (ThermalDefect.sweep Y n) :=
  list_split X Y _ (lI_nodup n)

lemma block_split (m : ℕ) (X : Term ι d) (Y : Term κ d) :
    blockGate m (gA κ X * gB ι Y) = gA κ (blockGate m X) * gB ι (blockGate m Y) := by
  rw [blockGate,sweep_split,map_mul,encode_first,encode_second]
  rfl

/-- Changing the register basis at every site is a single change of basis. -/
lemma sweep_turn {L D : Matrix ι ι ℂ} (h : D * L = 1) (h' : L * D = 1) (X : Term ι d) (n : ℕ) :
    ThermalDefect.sweep (auxHom ι (Fin d) L * X * auxHom ι (Fin d) D) n =
      auxHom ι (Cfg d n) L * ThermalDefect.sweep X n * auxHom ι (Cfg d n) D := by
  unfold ThermalDefect.sweep
  induction lI n with
  | nil => simp [← map_mul,h']
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,ih]
    simp only [List.map_cons,List.prod_cons,map_mul,thA_aux]
    have he : auxHom ι (Cfg d n) D * auxHom ι (Cfg d n) L = 1 := by rw [← map_mul,h,map_one]
    calc
      _ = auxHom ι (Cfg d n) L * thA i X * (auxHom ι (Cfg d n) D * auxHom ι (Cfg d n) L) *
          (l.map fun i => thA i X).prod * auxHom ι (Cfg d n) D := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [he,Matrix.mul_one,Matrix.mul_assoc _ (thA i X)]

lemma encode_aux (m : ℕ) (L : Matrix ι ι ℂ) :
    encodeRegister ι d m (auxHom ι (Cfg d m) L) = auxHom ι (Fin (d^m)) L := by
  rw [auxHom_apply,auxHom_apply,encodeRegister,Cells.extend_kron,map_one]

lemma block_turn {L D : Matrix ι ι ℂ} (h : D * L = 1) (h' : L * D = 1) (m : ℕ) (X : Term ι d) :
    blockGate m (auxHom ι (Fin d) L * X * auxHom ι (Fin d) D) =
      auxHom ι (Fin (d^m)) L * blockGate m X * auxHom ι (Fin (d^m)) D := by
  rw [blockGate,sweep_turn h h',map_mul,map_mul,encode_aux,encode_aux]
  rfl

end Sweeps

section
variable {d N : ℕ} [NeZero d] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V}

/-- Register matrices `L`, `D`, inverse to each other, such that `Lᴴ L` is a
metric preserved by the two gates at a common real displacement. -/
structure Metric (R S : SpectralRow Q) (w z : ℂ) (L D : Matrix (R.Aux × S.Aux) (R.Aux × S.Aux) ℂ) :
    Prop where
  first : Jet.Strip.inside w
  second : Jet.Strip.inside z
  left : L * D = 1
  right : D * L = 1
  preserve : ∀ t, (pairPath R.U S.U w z t)ᴴ * auxHom _ (Fin d) (Lᴴ * L) *
    pairPath R.U S.U w z t = auxHom _ (Fin d) (Lᴴ * L)

namespace Metric

variable {R S : SpectralRow Q} {w z : ℂ} {L D : Matrix (R.Aux × S.Aux) (R.Aux × S.Aux) ℂ}
  (h : Metric R S w z L D)
include h

omit [NeZero d] in
lemma flat {ι : Type} [Fintype ι] [DecidableEq ι] :
    auxHom (R.Aux × S.Aux) ι L * auxHom _ ι D = 1 ∧ auxHom (R.Aux × S.Aux) ι D * auxHom _ ι L = 1 := by
  rw [← map_mul,← map_mul,h.left,h.right,map_one]
  exact ⟨rfl,rfl⟩

omit [NeZero d] in
lemma site_unit : (auxHom _ (Fin d) L * ordered R.U S.U w z * auxHom _ (Fin d) D)ᴴ *
    (auxHom _ (Fin d) L * ordered R.U S.U w z * auxHom _ (Fin d) D) = 1 := by
  have hp := h.preserve 0
  rw [pairPath,Complex.ofReal_zero,sub_zero,sub_zero,map_mul,← conjTranspose_auxHom] at hp
  have hf := h.flat (ι:=Fin d)
  have hs : (auxHom (R.Aux × S.Aux) (Fin d) D)ᴴ * (auxHom _ (Fin d) L)ᴴ = 1 := by
    rw [← conjTranspose_mul,hf.1,conjTranspose_one]
  rw [conjTranspose_mul,conjTranspose_mul]
  calc
    _ = (auxHom _ (Fin d) D)ᴴ * ((ordered R.U S.U w z)ᴴ * ((auxHom _ (Fin d) L)ᴴ *
        auxHom _ (Fin d) L) * ordered R.U S.U w z) * auxHom _ (Fin d) D := by
      simp only [Matrix.mul_assoc]
    _ = ((auxHom _ (Fin d) D)ᴴ * (auxHom _ (Fin d) L)ᴴ) *
        (auxHom _ (Fin d) L * auxHom _ (Fin d) D) := by rw [hp]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hs,hf.1,Matrix.mul_one]

/-- The two gates at one site, in the new basis. -/
def site : Gate (R.Aux × S.Aux) d where
  R := auxHom _ (Fin d) L * ordered R.U S.U w z * auxHom _ (Fin d) D
  unit_left := h.site_unit
  unit_right := mul_eq_one_comm.mp h.site_unit

variable {m : ℕ} [NeZero m] {c : Flows}

omit [NeZero d] [NeZero m] in
/-- The two gates on a cell, in the new basis. -/
lemma cell : (cellGate h.site m).R = auxHom _ (Fin (d^m)) L *
    (gA S.Aux (blockGate m (R.U w)) * gB R.Aux (blockGate m (S.U z))) * auxHom _ (Fin (d^m)) D := by
  rw [← block_split]
  exact block_turn h.right h.left m _

/-- The joint input of the two rows on a cell. -/
def _root_.Kpz.ThermalPressure.Kernel.jointInput (R S : SpectralRow Q) (m : ℕ) [NeZero m] (c : Flows)
    (w z : ℂ) : Term (R.Aux × S.Aux) (d^m) :=
  incoming (entrance Q m R.U c w) (blockGate m (S.U z)) (entrance Q m S.U c z)

section
open scoped Matrix.Norms.Operator

lemma input_star (hc : width c + 1 ≤ m) :
    (auxHom _ (Fin (d^m)) L * jointInput R S m c w z * auxHom _ (Fin (d^m)) D)ᴴ =
      auxHom _ (Fin (d^m)) L * jointInput R S m c w z * auxHom _ (Fin (d^m)) D := by
  have hw := Nat.le_of_succ_le hc
  have hu := pair_generates R.gate.toHolomorphic S.gate.toHolomorphic h.first h.second
  have hf := pair_smooth R.gate.toHolomorphic S.gate.toHolomorphic h.first h.second
  have hd := h.flat (ι:=Fin d)
  let M := fun t => auxHom _ (Fin d) L * ThermalDefect.pairField R.U S.U w z t * auxHom _ (Fin d) D
  have hM : Smooth M := (contDiff_const.mul hf).mul contDiff_const
  have hs : Skew M := hu.skew_change hd.1 hd.2 fun t => by
    rw [conjTranspose_auxHom,← map_mul]; exact h.preserve t
  have he := hs.response Q hM hw
  have hr : ∀ t, Wire L (M t) (ThermalDefect.pairField R.U S.U w z t) := fun t => by
    change M t * auxHom _ (Fin d) L = auxHom _ (Fin d) L * _
    rw [Matrix.mul_assoc,hd.2,Matrix.mul_one]
  have hj := Wire.response_map hr Q hM hf hw
  change _ * auxHom _ (Fin (d^m)) L = auxHom _ (Fin (d^m)) L * _ at hj
  rw [ProbeGate.stack R.gate.toHolomorphic S.gate hw h.first h.second] at hj
  have hm : response Q m M c =
      auxHom _ (Fin (d^m)) L * jointInput R S m c w z * auxHom _ (Fin (d^m)) D := by
    rw [jointInput,← hj,Matrix.mul_assoc,(h.flat (ι:=Fin (d^m))).1,Matrix.mul_one]
  rwa [hm] at he

end
end Metric
end

section
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] (η : Bond d)
  {L D : Matrix α α ℂ}

omit [NeZero d] in
lemma free_turn (h : L * D = 1) (A : Obs d n) :
    auxHom α _ L * siteHom α _ A * auxHom α _ D = siteHom α _ A := by
  rw [aux_site_comm,Matrix.mul_assoc,← map_mul,h,map_one,Matrix.mul_one]

/-- The change of basis in the energy at a cut. -/
lemma energy_turn (h : L * D = 1) (h' : D * L = 1) (R S Y : Term α d) (n : ℕ) :
    auxHom α _ L * energy η R S Y n * auxHom α _ D =
      energy η (auxHom α _ L * R * auxHom α _ D) (auxHom α _ L * S * auxHom α _ D)
        (auxHom α _ L * Y * auxHom α _ D) n := by
  have hf : auxHom α (Cfg d (edges n+1)) D * auxHom α _ L = 1 := by rw [← map_mul,h',map_one]
  have hm (A B : Joint α d (edges n+1)) : auxHom α _ L * (A * B) * auxHom α _ D =
      (auxHom α _ L * A * auxHom α _ D) * (auxHom α _ L * B * auxHom α _ D) := by
    calc
      _ = auxHom α _ L * A * (1 * B) * auxHom α _ D := by simp only [Matrix.mul_assoc,Matrix.one_mul]
      _ = _ := by rw [← hf]; simp only [Matrix.mul_assoc]
  have ha (A B : Joint α d (edges n+1)) : auxHom α _ L * (A + B) * auxHom α _ D =
      auxHom α _ L * A * auxHom α _ D + auxHom α _ L * B * auxHom α _ D := by
    rw [Matrix.mul_add,Matrix.add_mul]
  have hs (A B : Joint α d (edges n+1)) : auxHom α _ L * (A - B) * auxHom α _ D =
      auxHom α _ L * A * auxHom α _ D - auxHom α _ L * B * auxHom α _ D := by
    rw [Matrix.mul_sub,Matrix.sub_mul]
  have hb : auxHom α _ L * bridgeBond η α n * auxHom α _ D = bridgeBond η α n := free_turn h _
  have hx (X : Term α d) : thA (centreSite n) (auxHom α _ L * X * auxHom α _ D) =
      auxHom α _ L * thA (centreSite n) X * auxHom α _ D := by
    rw [map_mul,map_mul,thA_aux,thA_aux]
  rw [energy,energy,defect,defect,ha,ha,hs,hm,hm,hb,hx,hx,hx]
  exact congrArg (· + _) (free_turn h _)

lemma energy_star {R S Y : Term α d} (hr : S = Rᴴ) (hy : Yᴴ = Y) (n : ℕ) :
    (energy η R S Y n)ᴴ = energy η R S Y n := by
  have hb : (bridgeBond η α n)ᴴ = bridgeBond η α n := by
    have h := congrArg conjTranspose (free_split (α:=α) η n)
    have hp (b : Bool) : (padHalf b n (free η α (halfEdges b n)))ᴴ =
        padHalf b n (free η α (halfEdges b n)) := by
      exact (map_star (padHalf (α:=α) (d:=d) b n) _).symm.trans (congrArg _ (free_herm η))
    have hf : (splitFree η α n)ᴴ = splitFree η α n := by
      rw [splitFree,conjTranspose_add,hp,hp]
    rw [conjTranspose_add,hf,free_herm,free_split] at h
    exact (add_left_cancel h).symm
  subst hr
  rw [energy,defect]
  simp only [conjTranspose_add,conjTranspose_sub,conjTranspose_mul,free_herm,hb,
    ← thA_conjTranspose,hy,conjTranspose_conjTranspose,Matrix.mul_assoc]

lemma raw_turn {U W : Matrix α α ℂ} (h : W * U = 1) (h' : U * W = 1)
    (E A : Joint α d (edges n+1)) :
    raw η 1 (auxHom α _ U * E * auxHom α _ W) (auxHom α _ U * A * auxHom α _ W) = raw η 1 E A := by
  have hf : auxHom α (Cfg d (edges n+1)) W * auxHom α _ U = 1 := by rw [← map_mul,h,map_one]
  have hg : auxHom α (Cfg d (edges n+1)) U * auxHom α _ W = 1 := by rw [← map_mul,h',map_one]
  have hw : ThermalState.weight (auxHom α _ U * E * auxHom α _ W) 1 =
      auxHom α _ U * ThermalState.weight E 1 * auxHom α _ W := by
    have hi : (auxHom α _ U * E * auxHom α _ W) * auxHom α _ U = auxHom α _ U * E := by
      rw [Matrix.mul_assoc,hf,Matrix.mul_one]
    have he := intertwine_weight hi
    rw [← he,Matrix.mul_assoc (ThermalState.weight _ 1),hg,Matrix.mul_one]
  rw [raw,raw,hw]
  congr 1
  calc
    _ = trace (auxHom α _ U * (ThermalState.weight E 1 * (auxHom α _ W * auxHom α _ U) * A) *
        auxHom α _ W) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hf,Matrix.mul_one,trace_mul_cycle,hf,Matrix.one_mul]

end

section Turn
variable {A : Type} [Fintype A] [DecidableEq A] {a b s t x y G S X L D : Matrix A A ℂ}

private lemma carry_two (h : b * s = 1) :
    a * x * t + a * (b * y * s) * t = a * b * (y + s * x * b) * (s * t) := by
  have e : a * b * (y + s * x * b) * (s * t) =
      a * (b * y * s) * t + a * (b * s) * x * (b * s) * t := by
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
  rw [e,h,Matrix.mul_one,Matrix.mul_one,add_comm]

private lemma inverse_two (h : a * t = 1) (h' : b * s = 1) : (s * t) * (a * b) = 1 := by
  have e : (s * t) * (a * b) = s * (t * a) * b := by simp only [Matrix.mul_assoc]
  rw [e,mul_eq_one_comm.mp h,Matrix.mul_one,mul_eq_one_comm.mp h']

private lemma turned_inverse (h : S * G = 1) (hl : L * D = 1)
    (hu : (L * G * D)ᴴ * (L * G * D) = 1) : L * S * D = (L * G * D)ᴴ := by
  have hi : (L * S * D) * (L * G * D) = 1 := by
    calc
      _ = L * S * (D * L) * G * D := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_eq_one_comm.mp hl,Matrix.mul_one,Matrix.mul_assoc L,h,Matrix.mul_one,hl]
  calc
    _ = (L * S * D) * ((L * G * D) * (L * G * D)ᴴ) := by rw [mul_eq_one_comm.mp hu,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,hi,Matrix.one_mul]

private lemma turned_exit (h : S * G = 1) (hl : L * D = 1)
    (hu : (L * G * D)ᴴ * (L * G * D) = 1) (hx : (L * X * D)ᴴ = L * X * D) :
    (L * (G * X * S) * D)ᴴ = L * (G * X * S) * D := by
  have hd := mul_eq_one_comm.mp hl
  have he : L * (G * X * S) * D = (L * G * D) * (L * X * D) * (L * G * D)ᴴ := by
    rw [← turned_inverse h hl hu]
    calc
      _ = L * G * 1 * X * 1 * S * D := by simp only [Matrix.mul_assoc,Matrix.one_mul]
      _ = _ := by rw [← hd]; simp only [Matrix.mul_assoc]
  rw [he]
  have hp (P Y : Matrix A A ℂ) (hy : Yᴴ = Y) : (P * Y * Pᴴ)ᴴ = P * Y * Pᴴ := by
    rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hy,Matrix.mul_assoc]
  exact hp _ _ hx

end Turn

section
open scoped Matrix.Norms.L2Operator

variable {d N m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {Q : RationalSquare V} {R S : SpectralRow Q} {c : Flows}

omit [NeZero d] in
/-- The outgoing term is the input carried through both gates. -/
lemma leaving_eq {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {U : Term ι d} {W : Term κ d} (hw : IsUnit W) (X : Term ι d) (Y : Term κ d) :
    leaving U (Ring.inverse U) (exitTerm U X) (exitTerm W Y) =
      (gA κ U * gB ι W) * incoming X W Y * (gB ι (Ring.inverse W) * gA κ (Ring.inverse U)) := by
  have hg : gB ι W * gB ι (Ring.inverse W) = 1 := by
    rw [← map_mul,Ring.mul_inverse_cancel _ hw,map_one]
  have h := carry_two (a:=gA κ U) (t:=gA κ (Ring.inverse U)) (x:=gA κ X) (y:=gB ι Y) hg
  rw [leaving,exitTerm,exitTerm,incoming,map_mul,map_mul,map_mul,map_mul]
  exact h

namespace Metric

variable {w z : ℂ} {L D : Matrix (R.Aux × S.Aux) (R.Aux × S.Aux) ℂ}
  (h : Metric R S w z L D)
include h

lemma energy_herm (hc : width c + 1 ≤ m) (n : ℕ) :
    (auxHom _ _ L * (pairField R S m c).energy (Q.cellEnergy hc) n w z * auxHom _ _ D)ᴴ =
      auxHom _ _ L * (pairField R S m c).energy (Q.cellEnergy hc) n w z * auxHom _ _ D := by
  have hu := (R.gate.toHolomorphic.block m).unit w h.first
  have hv := (S.gate.toHolomorphic.block m).unit z h.second
  have hT : (gB R.Aux (Ring.inverse (blockGate m (S.U z))) *
      gA S.Aux (Ring.inverse (blockGate m (R.U w)))) *
      (gA S.Aux (blockGate m (R.U w)) * gB R.Aux (blockGate m (S.U z))) = 1 :=
    inverse_two (by rw [← map_mul,Ring.mul_inverse_cancel _ hu,map_one])
      (by rw [← map_mul,Ring.mul_inverse_cancel _ hv,map_one])
  have hU := (cellGate h.site m).unit_left
  rw [h.cell] at hU
  have hf := (h.flat (ι:=Fin (d^m))).1
  rw [CutField.energy,energy_turn _ h.left h.right]
  refine energy_star _ (turned_inverse hT hf hU) ?_ n
  have hx := turned_exit hT hf hU (h.input_star hc)
  rw [jointInput,← leaving_eq hv] at hx
  exact hx

/-- A joint expectation in the new basis is an average over a Gibbs state. -/
lemma raw_bound (hc : width c + 1 ≤ m) (n : ℕ) (A : Joint (R.Aux × S.Aux) (d^m) (edges n+1))
    {B : ℝ} (hb : ‖auxHom _ _ L * A * auxHom _ _ D‖ ≤ B) :
    ‖raw (Q.cellEnergy hc) 1 ((pairField R S m c).energy (Q.cellEnergy hc) n w z) A‖ ≤
      B * ‖raw (Q.cellEnergy hc) 1 ((pairField R S m c).energy (Q.cellEnergy hc) n w z) 1‖ := by
  rw [← raw_turn _ h.right h.left,raw_gibbs _ _ (h.energy_herm hc n),norm_mul]
  have he : raw (Q.cellEnergy hc) 1 (auxHom _ _ L *
      (pairField R S m c).energy (Q.cellEnergy hc) n w z * auxHom _ _ D) 1 =
      raw (Q.cellEnergy hc) 1 ((pairField R S m c).energy (Q.cellEnergy hc) n w z) 1 := by
    have ht := raw_turn (Q.cellEnergy hc) h.right h.left
      ((pairField R S m c).energy (Q.cellEnergy hc) n w z) 1
    rwa [Matrix.mul_one,(h.flat (ι:=Cfg (d^m) (edges n+1))).1] at ht
  rw [he]
  exact mul_le_mul_of_nonneg_right ((norm_gibbs_le _ _ _ (h.energy_herm hc n)).trans hb)
    (norm_nonneg _)

end Metric

/-- The normalized partition ratio of two rows tends to one in the whole bistrip. -/
lemma pair_mass (hr : Reflective R) (hs : Reflective S) (hc : width c + 1 ≤ m) {w z : ℂ}
    (hw : w ∈ strip) (hz : z ∈ strip) :
    Tendsto (fun n => raw (Q.cellEnergy hc) 1
      ((pairField R S m c).energy (Q.cellEnergy hc) n w z) 1 / (ratio R hc w * ratio S hc z))
      atTop (𝓝 1) := by
  have ho : Observables (fun n (_ _ : ℂ) => (1 : Joint (R.Aux × S.Aux) (d^m) (edges n+1))) :=
    ⟨fun _ => StripField.const _,fun _ _ _ _ =>
      ⟨_,univ_mem,_,univ_mem,1,fun _ _ _ _ _ => norm_one.le⟩⟩
  obtain ⟨K,hK⟩ := pair_kernel R S hc hr hs ho (f:=fun _ _ => 1) (fun u v => by
    refine tendsto_const_nhds.congr fun n => ?_
    exact (gibbs_one _ _ ((pairTrain R S hc u v).centre_herm n)).symm)
  let H : StripKernel (fun _ _ : ℝ => (1:ℂ)) :=
    ⟨fun _ _ => 1,fun _ _ => rfl,fun _ _ => differentiableOn_const _,
      fun _ _ => differentiableOn_const _,continuousOn_const⟩
  have he := hK w hw z hz
  rwa [K.unique H hw hz] at he

/-- The continued expectation is bounded by the observable in the new basis. -/
theorem kernel_bound (hr : Reflective R) (hs : Reflective S) (hc : width c + 1 ≤ m)
    {A : ∀ n, ℂ → ℂ → Joint (R.Aux × S.Aux) (d^m) (edges n+1)} (hA : Observables A)
    {f : ℝ → ℝ → ℂ} (hf : ∀ u v : ℝ, Tendsto (fun n =>
      gibbs ((pairTrain R S hc u v).centre n) 1 (A n u v)) atTop (𝓝 (f u v)))
    (F : StripKernel f) {w z : ℂ} (hw : w ∈ strip) (hz : z ∈ strip)
    {L D : Matrix (R.Aux × S.Aux) (R.Aux × S.Aux) ℂ} (h : Metric R S w z L D) {B : ℝ}
    (hb : ∀ n, ‖auxHom _ _ L * A n w z * auxHom _ _ D‖ ≤ B) : ‖F.K w z‖ ≤ B := by
  obtain ⟨K,hK⟩ := pair_kernel R S hc hr hs hA hf
  rw [F.unique K hw hz]
  have hm := (pair_mass hr hs hc hw hz).norm.const_mul B
  rw [norm_one,mul_one] at hm
  refine le_of_tendsto_of_tendsto (hK w hw z hz).norm hm (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [norm_div,norm_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h.raw_bound hc n _ (hb n)) (norm_nonneg _)

end

end Kpz.ThermalPressure.Kernel
