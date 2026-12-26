import Kpz.ThermalPressure.KernelPole

/-!
# End terms for pairs of rows

The braid relation between a row and the exchange of two physical spins
extends to complex rapidities, and it holds for a pair of rows as well. With
the bound on the pair near the real axis this gives a train for every pair
at conjugate rapidities whose end terms have a common bound.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

open Kpz.Yangian.Mixed (RTT)

section
open scoped Matrix.Norms.Operator

lemma smooth_turn {κ : Type} [Fintype κ] [DecidableEq κ] {F : ℝ → Mat κ} (hF : Smooth F)
    (X Y : Mat κ) : Smooth (fun t => X * F t * Y) :=
  (contDiff_const.mul hF).mul contDiff_const

end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d N : ℕ} [NeZero d]
  {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)} {A : LaxFamily.Rep G ι}
  {J I : Type} [Fintype J] [Fintype I] {P : PairSpectrum A V J} {C : Coordinates J I}

lemma extend_similarity {L D : Mat ι} (h : L * D = 1) (h' : D * L = 1) (Z : PairM ι (Fin d)) :
    extend (Fin d) (similarity h h') Z = auxHom ι (Fin d) L * Z * auxHom ι (Fin d) D := by
  obtain ⟨Z,rfl⟩ := flatten.surjective Z
  rw [extend_flatten]
  have hi : Intertwines L Z ((similarity h h').mapMatrix Z) := fun i j => by
    change L * Z i j = similarity h h' (Z i j) * L
    rw [similarity_apply,Matrix.mul_assoc,h',Matrix.mul_one]
  have he := hi.flatten_eq
  rw [he,Matrix.mul_assoc,← map_mul,h,map_one,Matrix.mul_one]

/-- The braid relation of a row, at complex rapidities. -/
theorem gate_braid (Q : RationalSquare V) (h : C.Matches P) (hp : Phases C) {z : ℂ}
    (hz : z ∈ Kpz.Profile.Cut.strip) (t : ℝ) :
    RTT (spectralGate P C (z-t)) (spectralGate P C z) (Q.R t) := by
  have hc : IsPreconnected Kpz.Profile.Cut.strip := strip_convex.isPreconnected
  have h₀ : ((0:ℝ):ℂ) ∈ Kpz.Profile.Cut.strip := Kpz.Profile.Cut.strip_real 0
  have hU : DifferentiableOn ℂ (spectralGate P C) Kpz.Profile.Cut.strip := fun z hz =>
    (gate_differentiable P hp (le_of_lt hz)).differentiableWithinAt
  have hs : DifferentiableOn ℂ (fun z : ℂ => spectralGate P C (z-t)) Kpz.Profile.Cut.strip := by
    refine hU.comp (by fun_prop) fun z hz => ?_
    change |(z-t).im| < 1/2
    simpa using (show |z.im| < 1/2 from hz)
  have h₁ := (emb12Hom ι (Fin d) (Fin d)).toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn hs
  have h₂ := (emb13Hom ι (Fin d) (Fin d)).toLinearMap.toContinuousLinearMap.differentiable.comp_differentiableOn hU
  refine along_connected hc h₀
    (f:=fun z => emb12 (spectralGate P C (z-t)) * emb13 (spectralGate P C z) * emb23 (Q.R t))
    (g:=fun z => emb23 (Q.R t) * emb13 (spectralGate P C z) * emb12 (spectralGate P C (z-t)))
    (DifferentiableOn.analyticOnNhd ?_ strip_open) (DifferentiableOn.analyticOnNhd ?_ strip_open)
    (fun u => ?_) hz
  · exact (h₁.mul h₂).mul (differentiableOn_const _)
  · exact ((differentiableOn_const _).mul h₂).mul h₁
  · exact (Channel.intertwines Q h hp u).braid t

/-- The braid relation of a pair of rows in another basis of the registers. -/
theorem pair_braid (Q : RationalSquare V) (h : C.Matches P) (hp : Phases C) {z : ℂ}
    (hz : z ∈ Kpz.Profile.Cut.strip) {L D : Mat (ι × ι)} (hl : L * D = 1) (t : ℝ) :
    RTT (pairAt (spectralGate P C) L D z (0-t)) (pairAt (spectralGate P C) L D z 0) (Q.R t) := by
  have h₁ := (RTT.both (gate_braid Q h hp hz t) (gate_braid Q h hp (conj_strip hz) t)).1.map
    (similarity hl (mul_eq_one_comm.mp hl))
  rw [extend_similarity,extend_similarity] at h₁
  unfold pairAt ThermalDefect.ordered
  rw [first_extend,second_extend,first_extend,second_extend,add_zero,add_zero,zero_sub,
    ← sub_eq_add_neg,← sub_eq_add_neg]
  exact h₁

omit [Nonempty ι] [NeZero d] in
lemma turned_unit {L D : Mat ι} {X : PairM ι (Fin d)} (hl : L * D = 1)
    (h : Xᴴ * auxHom ι (Fin d) (Lᴴ * L) * X = auxHom ι (Fin d) (Lᴴ * L)) :
    (auxHom ι (Fin d) L * X * auxHom ι (Fin d) D)ᴴ * (auxHom ι (Fin d) L * X * auxHom ι (Fin d) D) = 1 := by
  have h₁ : auxHom ι (Fin d) L * auxHom ι (Fin d) D = 1 := by rw [← map_mul,hl,map_one]
  have h₂ : (auxHom ι (Fin d) D)ᴴ * (auxHom ι (Fin d) L)ᴴ = 1 := by
    rw [← conjTranspose_mul,h₁,conjTranspose_one]
  rw [map_mul,← conjTranspose_auxHom] at h
  rw [conjTranspose_mul,conjTranspose_mul]
  calc
    _ = (auxHom ι (Fin d) D)ᴴ * (Xᴴ * ((auxHom ι (Fin d) L)ᴴ * auxHom ι (Fin d) L) * X) *
        auxHom ι (Fin d) D := by simp only [Matrix.mul_assoc]
    _ = ((auxHom ι (Fin d) D)ᴴ * (auxHom ι (Fin d) L)ᴴ) * (auxHom ι (Fin d) L * auxHom ι (Fin d) D) := by
      rw [h]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h₁,h₂,Matrix.one_mul]

omit [Nonempty ι] [NeZero d] in
lemma displaced_pair (L D : Mat (ι × ι)) (z : ℂ) (t : ℝ) :
    displaced (pairAt (spectralGate P C) L D z) (0:ℝ) t = auxHom (ι × ι) (Fin d) L *
      pairPath (spectralGate P C) (spectralGate P C) z (conj z) t * auxHom (ι × ι) (Fin d) D := by
  rw [displaced,pairAt,pairPath,Complex.ofReal_zero,zero_sub,← sub_eq_add_neg,← sub_eq_add_neg]

/-- A train for a pair of rows whose end terms are bounded independently of the registers. -/
theorem pair_train (Q : RationalSquare V) (h : C.Matches P) (hp : Phases C) {t k m : ℕ} [NeZero m]
    (hj : ∀ j i, C.pos j i ≤ t) (hk : Fintype.card I ≤ k) {c : Flows}
    (hc : Periodic.width c + 1 ≤ m) {z : ℂ} (hz : z ∈ Kpz.Profile.Cut.strip) {L D : Mat (ι × ι)}
    (M : Metric (Channel.row Q h hp) (Channel.row Q h hp) z (conj z) L D) :
    ∃ T : Train (Q.cellEnergy hc) (cellGate M.site m),
      T.FixedEnds ∧ T.B ≤ endCost m Q c 4 (5^(2*(t*k))) := by
  have hu (t : ℝ) : (displaced (pairAt (spectralGate P C) L D z) (0:ℝ) t)ᴴ *
      displaced (pairAt (spectralGate P C) L D z) (0:ℝ) t = 1 := by
    rw [displaced_pair]
    exact turned_unit M.left (M.preserve t)
  have hr (x : ℝ) : (pairAt (spectralGate P C) L D z x)ᴴ * pairAt (spectralGate P C) L D z x = 1 := by
    have := hu (-x)
    rwa [displaced,Complex.ofReal_neg,Complex.ofReal_zero,sub_neg_eq_add,zero_add] at this
  have hg : Smooth (pairPath (spectralGate P C) (spectralGate P C) z (conj z)) :=
    (pair_generates (Channel.row Q h hp).gate.toHolomorphic
      (Channel.row Q h hp).gate.toHolomorphic M.first M.second).smooth
  have hs : Smooth (displaced (pairAt (spectralGate P C) L D z) (0:ℝ)) := by
    have he : displaced (pairAt (spectralGate P C) L D z) (0:ℝ) = fun t =>
        auxHom (ι × ι) (Fin d) L * pairPath (spectralGate P C) (spectralGate P C) z (conj z) t *
          auxHom (ι × ι) (Fin d) D := funext fun t => displaced_pair L D z t
    rw [he]
    exact smooth_turn hg _ _
  have hi : Displacement.Intertwines Q M.site
      (displaced (pairAt (spectralGate P C) L D z) (0:ℝ)) := by
    refine ⟨hs,hu,fun t => ?_⟩
    have hb := pair_braid Q h hp hz M.left t
    have he : pairAt (spectralGate P C) L D z 0 = M.site.R := by
      rw [pairAt,add_zero,add_zero]; rfl
    rw [he] at hb
    exact hb
  have h₀ := bounded_train (q := 4) (w := 1) (by norm_num) le_rfl
    (by positivity : (0:ℝ) ≤ 5^(2*(t*k))) hi (fun w hw => pair_differentiable hp ?_)
    (fun w hw => pair_bounded hp hj hk hz hr hw) hc
  · simpa only [div_one] using h₀
  have h₁ : |z.im| < 1/2 := hz
  linarith [(abs_le.mp hw).1]

end

end Kpz.ThermalPressure.Kernel
