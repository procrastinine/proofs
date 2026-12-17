import Kpz.ThermalCorrected.ResponseLoss

/-!
# Taylor terms of the two traced remainders

The same scalar prefactor is subtracted for every block length and
every choice of open edges. Its first neglected term is quartic.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Matrix Complex PowerSeries
open scoped Kronecker Matrix.Norms.L2Operator
attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι α : Type} [Fintype α] [DecidableEq α]
    {F : Cartesian.Family ι (Mat α)} {t : Finset ι} {r m l n s p L : ℕ}
open Cartesian Conjugation

open Kpz.Yangian.Corrected.Symmetric.Rotation
open Metric Ring
variable [Nonempty α] {K b : ℝ} {z : ℂ}


open Kpz.CurrentBound Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder

variable {P : Mat α}

open Filter Topology Asymptotics

omit [Nonempty α] in
lemma prefactor_tail (s : ℕ) (Y : Mat α) :
    (fun z => z^2 • (spinScale s • Y) - prefactor s z • Y) =o[𝓝 0]
      (fun z : ℂ => ‖z‖^3) := by
  let g (z : ℂ) := ((spinScale s * cas s) / scalarFactor (cas s) z) • Y
  have hg : ContinuousAt g 0 := by
    unfold g scalarFactor
    fun_prop (disch:=simp)
  have ht := (isLittleO_pow_pow (𝕜:=ℂ) (by decide : 3 < 4)).smul_isBigO
    (isBigO_const_of_tendsto hg.tendsto (one_ne_zero : (1:ℂ) ≠ 0))
  have h₀ : ContinuousAt (scalarFactor (cas s)) 0 := by
    unfold scalarFactor
    fun_prop
  have he : (fun z => z^4 • g z) =ᶠ[𝓝 0]
      fun z => z^2 • (spinScale s • Y) - prefactor s z • Y := by
    filter_upwards [h₀.eventually_ne (show scalarFactor (cas s) 0 ≠ 0 by
      simp [scalarFactor])] with z hz
    dsimp only [g,prefactor]
    rw [smul_smul,smul_smul,← sub_smul]
    congr 1
    field_simp
    unfold scalarFactor
    ring
  refine IsLittleO.congr' ?_ he EventuallyEq.rfl
  simpa only [smul_eq_mul,mul_one,norm_pow] using ht.norm_right

def transferCoeff (P : Mat α) (Y : Cartesian (Mat α)) (s : ℕ) :=
  (-4*variance (state P) Y / (s:ℂ)^2) • spin s 2

def currentCoeff (Z : Cartesian (Mat α)) (s : ℕ) :=
  (8*((s:ℂ)*(s+2)/12)/(s:ℂ)^3) • Z 2

theorem loss_taylor (U : F.Intervals t L K p s) (hb : Disc (budget L K) b)
    (h : F.Tested t r) (hs : 0 < s) (hp : 2 ≤ p)
    (o : ℕ → ℕ) (ho : ∀ j, o j+1 ≤ L) (hl : l ≤ n)
    (hn : ntr P = 1) (hQ : ∀ i, Commute P (Q F.S l n i)) :
    let Y := Q F.S l n
    let Z := F.corrected (F.retained t o) l n
    (fun z => physicalLoss P U o l n z - z^2 • transferCoeff P Y s) =o[𝓝 0]
      (fun z : ℂ => ‖z‖^2) ∧
    (fun z => tracedLoss U o l n z - z^3 • currentCoeff Z s) =o[𝓝 0]
      (fun z : ℂ => ‖z‖^3) := by
  obtain ⟨X,hX,h₀,h₁,h₁',h₂,h₂',h₃⟩ := sweep_coefficients U hb h hs o ho hl hQ
  have hd : 3 ≤ Doublet.order p s :=
    (show 3 ≤ p+1 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have hA := ((hX.restrict (show 2 ≤ Doublet.order p s by omega)).map
    (contract P).toContinuousLinearMap).2
  have hB := ((hX.restrict hd).map trLL.toContinuousLinearMap).2
  simp only [jetSum,Doublet.trunc,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,zero_add,pow_zero,one_smul,pow_one,coeff_mk,
    LinearMap.coe_toContinuousLinearMap',h₀,h₁,h₂,transfer_zero hn,smul_zero,add_zero] at hA
  have htr : ∀ Y : PairM (SymIdx 2 s) α, trLL Y = trL Y := fun _ => rfl
  simp only [jetSum,Doublet.trunc,Finset.sum_range_succ,Finset.range_zero,
    Finset.sum_empty,Nat.reduceAdd,zero_add,pow_zero,pow_one,coeff_mk,
    LinearMap.coe_toContinuousLinearMap',htr,h₀,h₁',h₂',h₃,register_zero,
    smul_zero,add_zero] at hB
  constructor
  · simpa only [physicalLoss,transferCoeff,sub_add_eq_sub_sub] using hA
  · have hC := hB.add (prefactor_tail s (Q F.S l n 2))
    refine hC.congr' (.of_forall fun z => ?_) EventuallyEq.rfl
    unfold tracedLoss currentCoeff spinScale
    have ht (x y u v : Mat α) : x - (y+u) + (y-v) = x-v-u := by abel
    exact ht _ _ _ _

lemma loss_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {y : E} (hn : 0 < n)
    (he : (fun z => f z - z^n • y) =o[𝓝 0] (fun z : ℂ => ‖z‖^n)) : f 0 = 0 := by
  have hh := (he.bound one_pos).self_of_nhds
  simpa [zero_pow hn.ne'] using hh

lemma physical_diff (U : F.Intervals t L K p s) (hb : Disc (budget L K) b)
    (P : Mat α) (o : ℕ → ℕ) (hl : l ≤ n) :
    DifferentiableOn ℂ (physicalLoss P U o l n) (ball 0 b) := by
  let f : PairM (SymIdx 2 s) α →L[ℂ] Mat (SymIdx 2 s) :=
    (contract P).toContinuousLinearMap
  exact (f.differentiable.comp_differentiableOn (sweep_diff U hb o hl)).sub
    (differentiableOn_const _)

lemma traced_diff (U : F.Intervals t L K p s) (hb : Disc (budget L K) b)
    (hs : 0 < s) (o : ℕ → ℕ) (hl : l ≤ n) :
    DifferentiableOn ℂ (tracedLoss U o l n) (ball 0 b) := by
  let f : PairM (SymIdx 2 s) α →L[ℂ] Mat α := trLL.toContinuousLinearMap
  have he : DifferentiableOn ℂ (prefactor s) (ball 0 b) := by
    refine DifferentiableOn.div (c:=fun z => z^2 * spinScale s)
      (d:=scalarFactor (cas s)) (by fun_prop) (by unfold scalarFactor;fun_prop) ?_
    exact fun z hz => scalar_ne hs ((mem_ball_zero_iff.mp hz).le.trans hb.small)
  exact (f.differentiable.comp_differentiableOn (sweep_diff U hb o hl)).sub
    (he.smul (differentiableOn_const _))

end Kpz.ThermalTransport.FiniteRow.SpinMoment

