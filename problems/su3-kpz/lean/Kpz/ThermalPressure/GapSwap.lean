import Kpz.ThermalPressure.GapRow

/-!
# Exchange of a pair of rows with the probe row

A pair of rows at conjugate rapidities is unitary in a suitable basis of the
two registers. The probe row passes through this pair at every real rapidity.
The matrix that exchanges them is the gate of the same pair over a fundamental
spin, with the rapidity of the probe subtracted. This gate has an explicit
formula in terms of the total and the relative spin of the pair.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open Kpz.ThermalCurrent.Laurent (Swaps)
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

section Change
variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] {d : ℕ}

/-- A scalar in the exchange matrix can be removed. -/
lemma swaps_scalar {c : ℂ} (hc : c ≠ 0) {M : PairM α γ} {U : PairM α (Fin d)} {W : PairM γ (Fin d)}
    (h : Swaps (c • M) U W) : Swaps M U W := by
  unfold Swaps at *
  rw [map_smul,Matrix.smul_mul,Matrix.mul_smul] at h
  exact smul_right_injective _ hc h

/-- A change of basis in the first register. -/
lemma swaps_change {M : PairM α γ} {U : PairM α (Fin d)} {W : PairM γ (Fin d)} (h : Swaps M U W)
    {L L' : Mat α} (hl : L' * L = 1) :
    Swaps (auxHom α γ L * M * auxHom α γ L')
      (auxHom α (Fin d) L * U * auxHom α (Fin d) L') W := by
  have h₀ : auxHom (α × γ) (Fin d) M * (Mixed.left α γ (Fin d) U * Mixed.right α γ (Fin d) W) =
    Mixed.right α γ (Fin d) W * Mixed.left α γ (Fin d) U * auxHom (α × γ) (Fin d) M := h
  have hr (X : Mat α) : Mixed.left α γ (Fin d) (auxHom α (Fin d) X) =
      auxHom (α × γ) (Fin d) (auxHom α γ X) := Cut.extend_auxHom _ _ _
  have hc (X : Mat α) : Commute (Mixed.right α γ (Fin d) W)
      (auxHom (α × γ) (Fin d) (auxHom α γ X)) := by
    refine Mixed.ext_entry fun i j => ?_
    rw [Mixed.entry_mul_aux,Mixed.entry_aux_mul,Mixed.entry_extend]
    exact (aux_site_comm X _).symm
  have h₁ : auxHom (α × γ) (Fin d) (auxHom α γ L') * auxHom (α × γ) (Fin d) (auxHom α γ L) = 1 := by
    rw [← map_mul,← map_mul,hl,map_one,map_one]
  change auxHom (α × γ) (Fin d) _ * (Mixed.left α γ (Fin d) _ * Mixed.right α γ (Fin d) W) =
    Mixed.right α γ (Fin d) W * Mixed.left α γ (Fin d) _ * auxHom (α × γ) (Fin d) _
  rw [map_mul,map_mul,map_mul,map_mul,hr,hr]
  set l := auxHom (α × γ) (Fin d) (auxHom α γ L)
  set l' := auxHom (α × γ) (Fin d) (auxHom α γ L')
  set g := auxHom (α × γ) (Fin d) M
  set u := Mixed.left α γ (Fin d) U
  set w := Mixed.right α γ (Fin d) W
  have c₁ : w * l = l * w := (hc L).eq
  have c₂ : w * l' = l' * w := (hc L').eq
  calc
    _ = l * g * (l' * l) * u * (l' * w) := by simp only [Matrix.mul_assoc]
    _ = l * (g * (u * w)) * l' := by
      rw [h₁,Matrix.mul_one,← c₂]; simp only [Matrix.mul_assoc]
    _ = (l * w) * u * g * l' := by rw [h₀]; simp only [Matrix.mul_assoc]
    _ = w * l * u * (l' * l) * g * l' := by
      rw [h₁,Matrix.mul_one,c₁]
    _ = _ := by simp only [Matrix.mul_assoc]

end Change

section Passing
variable {N : ℕ} {d : ℕ} [NeZero d] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {A : LaxFamily.Rep G ι} {B : LaxFamily.Rep G κ}
  {J I J' I' K L : Type} [Fintype J] [Fintype I] [Fintype J'] [Fintype I'] [Fintype K] [Fintype L]
  {P : PairSpectrum A V J} {C : Coordinates J I} {P' : PairSpectrum B V J'} {C' : Coordinates J' I'}
  {E : PairSpectrum A B K} {D : Coordinates K L}

/-- A row at a complex rapidity passes a second row at a real rapidity. -/
theorem channel_pass (h : C.Matches P) (hp : Phases C) (h' : C'.Matches P') (hp' : Phases C')
    (e : D.Matches E) (ep : Phases D) {w : ℂ} (hw : w ∈ strip) (y : ℝ) :
    Swaps (spectralGate E D (w-y)) (spectralGate P C w) (Channel.gate P' C' y).R := by
  let g := auxHom (ι × κ) (Fin d)
  let W := Mixed.right ι κ (Fin d) (Channel.gate P' C' y).R
  have hU : DifferentiableOn ℂ (spectralGate P C) strip := fun z hz =>
    (gate_differentiable P hp (le_of_lt hz)).differentiableWithinAt
  have hT : DifferentiableOn ℂ (fun w => spectralGate E D (w-y)) strip := fun z hz => by
    have hz' : |(z-y).im| < 1/2 := by
      rw [Complex.sub_im,Complex.ofReal_im,sub_zero]; exact hz
    have hd : DifferentiableAt ℂ (fun w : ℂ => w - y) z := by fun_prop
    exact (DifferentiableAt.comp z (gate_differentiable E ep hz'.le) hd).differentiableWithinAt
  have ha : DifferentiableOn ℂ (fun w => g (spectralGate E D (w-y))) strip :=
    g.toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn hT
  have hb : DifferentiableOn ℂ (fun w => Mixed.left ι κ (Fin d) (spectralGate P C w)) strip :=
    (Mixed.left ι κ (Fin d)).toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn hU
  refine along_connected
    (f:=fun w => g (spectralGate E D (w-y)) * (Mixed.left ι κ (Fin d) (spectralGate P C w) * W))
    (g:=fun w => W * Mixed.left ι κ (Fin d) (spectralGate P C w) * g (spectralGate E D (w-y)))
    strip_convex.isPreconnected (Kpz.Profile.Cut.strip_real 0)
    (DifferentiableOn.analyticOnNhd (ha.mul (hb.mul (differentiableOn_const _))) strip_open)
    (DifferentiableOn.analyticOnNhd (((differentiableOn_const _).mul hb).mul ha) strip_open)
    (fun x => ?_) hw
  have he := E.yang_baxter P P' (Channel.raw_continuous ep) (Channel.raw_continuous hp)
    (Channel.raw_continuous hp') (Channel.raw_ratio e) (Channel.raw_ratio h) (Channel.raw_ratio h') x y 0
  rw [sub_zero,sub_zero] at he
  have hs : Swaps _ _ _ := Laurent.swaps_of_legs he
  have hx : (x:ℂ)-y = ((x-y:ℝ):ℂ) := by push_cast; rfl
  rw [hx]
  exact hs

end Passing

section Pairs
variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) (hd : 0 < d-1) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {i : RowIndex d}
  (R : RectangleModule ι d (i.1.val+1) (i.2+1))

omit [NeZero d] [Nonempty ι] in
lemma around_first (X : PairM ι (Fin d)) : around ι X = gA ι X := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
  rw [around,embA_apply,gA_apply]
  simp only [Equiv.coe_fn_mk]

omit [NeZero d] [Nonempty ι] in
lemma lower_second (X : PairM ι (Fin d)) : lower ι X = gB ι X := by
  ext ⟨⟨a,b⟩,c⟩ ⟨⟨a',b'⟩,c'⟩
  rw [lower,embA_apply,gB_apply]
  simp only [Equiv.coe_fn_mk]

lemma strip_shift {z : ℂ} (hz : z ∈ strip) (v : ℝ) : z - v ∈ strip := by
  change |(z-v).im| < 1/2
  rw [Complex.sub_im,Complex.ofReal_im,sub_zero]
  exact hz

/-- The paired gate over a fundamental spin exchanges the pair of rows with the probe row. -/
theorem pair_probe {z : ℂ} (hz : z ∈ strip) (h₀ : 0 ≤ z.im) {L L' : Mat (ι × ι)}
    (M : Metric (rectangleRow hS D R) (rectangleRow hS D R) z (conj z) L L')
    (hl : L = pairLeft R z) (v : ℝ) (m : ℕ) [NeZero m] :
    Swaps (R.pairedGate (z.re-v) (2*z.im)) (cellGate M.site m).R (cellGate (probeGate hS hd D v) m).R := by
  let i₀ : RowIndex d := (⟨0,hd⟩,0)
  have hw := strip_shift hz v
  have hwi : (z-v).im = z.im := by rw [Complex.sub_im,Complex.ofReal_im,sub_zero]
  have hwr : (z-v).re = z.re - v := by rw [Complex.sub_re,Complex.ofReal_re]
  have hwc : conj (z-v) = conj z - v := by rw [map_sub,Complex.conj_ofReal]
  have hlw : pairLeft R (z-v) = L := by rw [hl,pairLeft,pairLeft,hwi]
  obtain ⟨K,B,_⟩ := root_metric hS (site:=i₀) (oneBox d) R hw (by rwa [hwi])
  replace B : Metric (rectangleRow hS (site:=i₀) (oneBox d) R) (rectangleRow hS (site:=i₀) (oneBox d) R)
      (z-v) (conj (z-v)) L K := hlw ▸ B
  have hr : L' * L = 1 := M.right
  have hb : L * K = 1 := B.left
  have hk : K = L' := by
    calc
      K = L' * L * K := by rw [hr,Matrix.one_mul]
      _ = L' := by rw [Matrix.mul_assoc,hb,Matrix.mul_one]
  subst hk
  obtain ⟨c,hc⟩ := box_pair hS hd R hw B hlw.symm
  have hc₀ : c ≠ 0 := by
    rintro rfl
    have hu : (B.site.R)ᴴ * B.site.R = 1 := B.site.unit_left
    have this : ((0:ℂ) • R.pairedGate (z-v).re (2*(z-v).im))ᴴ *
      ((0:ℂ) • R.pairedGate (z-v).re (2*(z-v).im)) = 1 := by rw [← hc]; exact hu
    rw [zero_smul,Matrix.mul_zero] at this
    have h := congrFun (congrFun this (Classical.arbitrary _,0)) (Classical.arbitrary _,0)
    simp at h
  have hs (w : ℂ) (hw : w ∈ strip) :
      Swaps (rowGateAt hS (site:=i₀) (oneBox d) R (w-v)) (rowGateAt hS D R w) (probeGate hS hd D v).R :=
    channel_pass (matches_chart R D hS (rank_bound i) (rank_bound site))
      (phases R D hS (rank_bound i) (rank_bound site))
      (matches_chart (oneBox d) D hS (rank_bound i₀) (rank_bound site))
      (phases (oneBox d) D hS (rank_bound i₀) (rank_bound site))
      (matches_chart R (oneBox d) hS (rank_bound i) (rank_bound i₀))
      (phases R (oneBox d) hS (rank_bound i) (rank_bound i₀)) hw v
  have hp := swaps_change (swaps_prepend (hs z hz) (hs (conj z) (conj_strip hz))) hr
  rw [around_first,lower_second,← hwc] at hp
  have hq : Swaps B.site.R M.site.R (probeGate hS hd D v).R := hp
  rw [hc,hwi,hwr] at hq
  exact Swaps.cell (R:=M.site) (S:=probeGate hS hd D v) (swaps_scalar hc₀ hq) m

end Pairs

end Kpz.ThermalPressure.Kernel
