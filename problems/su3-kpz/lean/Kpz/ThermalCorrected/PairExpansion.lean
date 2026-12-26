import Kpz.ThermalCorrected.PairCore

/-!
# Pair of a current and a later measured operator

We add the expansions around all groups of four cells. The remaining
configurations reach the left end of the chain or the measured operator.
The first kind is exponentially small in the distance to the end. The
second kind is exponentially small in the distance between the two
operators, uniformly in the size of the register spin.
-/

noncomputable section

open Finset

namespace Kpz.ThermalTransport.FiniteRow.Renewal.Cluster.Rates

open Kpz.ThermalState.Block

variable {L : Law} {m : ℕ} (R : Rates L m)

/-- Exponentially tilted mass of the four cells around a site. -/
def coreMass := ∑' x : Core m, Core.mass L x * Real.exp (R.c*Core.size x)

lemma coreMass_nonneg : 0 ≤ R.coreMass :=
  tsum_nonneg fun x => mul_nonneg (Core.positive L x) (Real.exp_pos _).le

lemma core_sum_le (s : Finset (Core m)) :
    ∑ x ∈ s, Core.mass L x * Real.exp (R.c*Core.size x) ≤ R.coreMass :=
  R.core_moment.sum_le_tsum s fun x _ => mul_nonneg (Core.positive L x) (Real.exp_pos _).le

/-- Sum of an exponential with one power of the distance. -/
def tailMass := ∑' h : ℕ, (1+(h:ℝ))*Real.exp (-(R.c*h))

lemma tail_summable : Summable fun h : ℕ => (1+(h:ℝ))*Real.exp (-(R.c*h)) := by
  have hr : ‖Real.exp (-R.c)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_neg_of_pos R.tilt)
  have h₀ := summable_pow_mul_geometric_of_norm_lt_one 0 hr
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  refine (h₀.add h₁).congr fun h => ?_
  rw [show -(R.c*h) = h*(-R.c) by ring,Real.exp_nat_mul]
  ring

lemma tailMass_nonneg : 0 ≤ R.tailMass :=
  tsum_nonneg fun h => mul_nonneg (by positivity) (Real.exp_pos _).le

/-- Summing over the last cut before a site. -/
lemma tail_sum {o i N j : ℕ} (hi : i ≤ N) (hN : N ≤ j) :
    ∑ y ∈ Ico o (i+1), (1+((j-y:ℕ):ℝ))*Real.exp (-(R.c*(N-y:ℕ))) ≤
      R.tailMass*((1+((j-i:ℕ):ℝ))*Real.exp (-(R.c*(N-i:ℕ)))) := by
  have h : ∀ y ∈ Ico o (i+1), (1+((j-y:ℕ):ℝ))*Real.exp (-(R.c*(N-y:ℕ))) ≤
      ((1+((j-i:ℕ):ℝ))*Real.exp (-(R.c*(N-i:ℕ))))*
        ((1+((i-y:ℕ):ℝ))*Real.exp (-(R.c*(i-y:ℕ)))) := by
    intro y hy
    have hy' := mem_Ico.mp hy
    have h₁ : ((j-y:ℕ):ℝ) = ((j-i:ℕ):ℝ)+((i-y:ℕ):ℝ) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    have h₂ : ((N-y:ℕ):ℝ) = ((N-i:ℕ):ℝ)+((i-y:ℕ):ℝ) := by
      rw [← Nat.cast_add]
      congr 1
      omega
    rw [h₁,h₂,mul_add,neg_add,Real.exp_add,mul_mul_mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith [Nat.cast_nonneg (α:=ℝ) (j-i),Nat.cast_nonneg (α:=ℝ) (i-y)]
  refine (sum_le_sum h).trans ?_
  rw [← Finset.mul_sum,mul_comm R.tailMass]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hi' : Set.InjOn (fun y => i-y) (Ico o (i+1) : Set ℕ) := by
    intro x hx y hy he
    have h₁ := mem_Ico.mp (mem_coe.mp hx)
    have h₂ := mem_Ico.mp (mem_coe.mp hy)
    dsimp only at he
    omega
  rw [← sum_image (f:=fun h : ℕ => (1+(h:ℝ))*Real.exp (-(R.c*h))) hi']
  exact R.tail_summable.sum_le_tsum _ fun h _ => mul_nonneg (by positivity) (Real.exp_pos _).le

/-- Trace constant of the cells around a site. -/
def innerCost := R.excess + (L.c+L.K)*R.cellMass

/-- Trace constant of the cells that reach the measured operator. -/
def outerCost := R.excess*(1+(1+R.cellMass)*R.cellMass)

/-- Size of a pair without a free response, per unit distance. -/
def gapFactor (f σ : ℝ) :=
  (L.c+L.K)*R.stringMass*(f+2*σ+f/R.q)+f*R.excess*R.stringMass

lemma gapFactor_nonneg {f σ : ℝ} (hf : 0 ≤ f) (hσ : 0 ≤ σ) : 0 ≤ R.gapFactor f σ := by
  have := R.excess_nonneg
  have := R.stringMass_nonneg
  have := R.pos
  have := add_nonneg L.cpos.le L.bound
  unfold gapFactor
  positivity

/-- Cost of the configurations near the measured operator. -/
def nearCost (f σ : ℝ) := f*R.excess*R.stringMass*R.coreMass*(L.c+L.K) +
  R.outerCost*R.tailMass*R.gapFactor f σ

/-- Cost of the configurations near the end of the chain. -/
def endCost (f A : ℝ) := f*R.excess*R.stringMass*R.coreMass*(A*R.stringMass) +
  R.innerCost*(L.c+L.K+R.excess)

lemma innerCost_nonneg : 0 ≤ R.innerCost :=
  add_nonneg R.excess_nonneg (mul_nonneg (add_nonneg L.cpos.le L.bound) R.cellMass_nonneg)

lemma outerCost_nonneg : 0 ≤ R.outerCost := by
  have := R.excess_nonneg
  have := R.cellMass_nonneg
  unfold outerCost
  positivity

end Kpz.ThermalTransport.FiniteRow.Renewal.Cluster.Rates

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n a b i j k l e o s m y z : ℕ} [NeZero d] {ε : ℝ} {S : Cartesian (One d)}
  {W : Steps (Joint (SymIdx 2 s) d n)} {F : Cartesian (Joint (SymIdx 2 s) d n)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Block.Z η β)} {P J : Obs d n} {G : Joint (SymIdx 2 s) d n}
  {Φ Ψ : AddMonoid.End (Joint (SymIdx 2 s) d n)}

/-- An operation at the sites i and i+1. -/
structure Local2 (i : ℕ) (v : ℝ) (Φ : AddMonoid.End (Joint (SymIdx 2 s) d n)) : Prop where
  follows : ∀ y ≤ i, Follows y Φ
  passes : ∀ a, i+2 ≤ a → Passes a Φ
  blind : Blind Φ
  nonneg : 0 ≤ v
  bound : ∀ Z, ‖Φ Z‖ ≤ v*‖Z‖

lemma Local2.left (h₁ : After i J) (h₂ : Before (i+2) J) :
    Local2 i ‖J‖ (leftOf s J) where
  follows _ hy := Follows.left (h₁.weaken hy)
  passes _ ha := Passes.left (Misses.site (h₂.weaken ha))
  blind := Blind.left J
  nonneg := norm_nonneg _
  bound Z := (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_siteHom _ _) (norm_nonneg _))

lemma Local2.right (h₁ : After i J) (h₂ : Before (i+2) J) :
    Local2 i ‖J‖ (rightOf s J) where
  follows _ hy := Follows.right (h₁.weaken hy)
  passes _ ha := Passes.right (Misses.site (h₂.weaken ha))
  blind := Blind.right J
  nonneg := norm_nonneg _
  bound Z := (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (norm_siteHom _ _)
    (norm_nonneg _)).trans_eq (mul_comm _ _))

/-- Unnormalized pair in the free state with an insertion at the left end. -/
def pairing (Θ : Scale (Block.Z η β)) (W : Steps (Joint (SymIdx 2 s) d n)) (j : ℕ)
    (F : Cartesian (Joint (SymIdx 2 s) d n)) (G : Joint (SymIdx 2 s) d n)
    (Φ : AddMonoid.End (Joint (SymIdx 2 s) d n)) : ℂ :=
  ntr (siteHom _ _ (free η β Θ n 0 n) * (G * Φ (seen W j F 0 2)))

/-- The closed terms of the pair. -/
def pairMain (Θ : Scale (Block.Z η β)) (W : Steps (Joint (SymIdx 2 s) d n)) (i j e o m : ℕ)
    (F : Cartesian (Joint (SymIdx 2 s) d n)) (G : Joint (SymIdx 2 s) d n)
    (Φ : AddMonoid.End (Joint (SymIdx 2 s) d n)) : ℂ :=
  ∑ k ∈ Core.fit m (i-o) (j-e-i), Core.mass (law η β Θ) k •
    coreMain Θ W j e o m F G Φ (i-Core.site k) (Core.cells k)

lemma weighted_joint {w : ℝ} (hP : Weighted 0 n w P) (G Z : Joint (SymIdx 2 s) d n) :
    ‖ntr (siteHom _ _ P * (G * Z))‖ ≤ w*(‖G‖*‖Z‖) :=
  (hP.joint _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) hP.nonneg_mass)

namespace Strip
variable (H : Strip W S e ε)
include H

lemma excess_linear (hc : ∀ i, η.Conserves (S i)) (R : Cluster.Rates (law η β Θ) m)
    (hε : 0 ≤ ε) (hq : 2*ε ≤ R.q) (hF : Probe S j e F)
    (hm : e ≤ m+1) (he : e ≤ o) (ho : 0 < o)
    (hG : Past o G) (hGS : ∀ i, Commute G (totalSpin S n s 0 o i))
    (hy : o ≤ y) (hj : y+e ≤ j) (hn : j ≤ n) {v w f : ℝ} (hP : Weighted y n w P)
    (hΦ : ∀ y' ≤ y, Follows y' Φ) (hB : Blind Φ)
    (hv : 0 ≤ v) (hΦ' : ∀ Z, ‖Φ Z‖ ≤ v*‖Z‖) (hf : 2*ε*‖F 2‖ ≤ f)
    (hFT : ‖F 2 - axis (spin s) _‖ ≤ f) :
    ‖ntr (siteHom _ _ (selected η β Θ m n 0 y * P) * (G * Φ (seen W j F 0 2)))‖ ≤
      w*(‖G‖*v*R.gapFactor f ‖S 2‖)*(1+((j-y:ℕ):ℝ)) := by
  have hE := R.excess_nonneg
  have hM := R.stringMass_nonneg
  have hq₀ := R.pos
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hf₀ : 0 ≤ f := (norm_nonneg _).trans hFT
  have hw := hP.nonneg_mass
  have h := H.excess (Θ:=Θ) (P:=P) (Φ:=Φ) (y:=y) hc R hε hq hF hm he
    ho hG hGS hy hj hn hP hΦ hB hv hΦ'
  refine h.trans ?_
  have hx : Real.exp (-(R.c*(y-o:ℕ))) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg R.tilt.le (Nat.cast_nonneg _)))
  have hD : (0:ℝ) ≤ ((j-y:ℕ):ℝ) := Nat.cast_nonneg _
  have hz : ‖F 2 - axis (spin s) (Cfg d n)‖ + 2*((j-y:ℕ)*‖S 2‖) + 2*ε*‖F 2‖/R.q ≤
      (f+2*‖S 2‖+f/R.q)*(1+((j-y:ℕ):ℝ)) := by
    have h₁ : 2*ε*‖F 2‖/R.q ≤ f/R.q := div_le_div_of_nonneg_right hf hq₀.le
    have h₂ : 0 ≤ f/R.q := by positivity
    have h₃ := norm_nonneg (S 2)
    nlinarith [mul_nonneg hf₀ hD,mul_nonneg h₂ hD]
  calc
    _ ≤ w*(v*‖G‖*((law η β Θ).c+(law η β Θ).K)*R.stringMass)*
            ((f+2*‖S 2‖+f/R.q)*(1+((j-y:ℕ):ℝ))) +
        w*‖G‖*v*f*R.excess*R.stringMass*1 := by gcongr
    _ ≤ w*(v*‖G‖*((law η β Θ).c+(law η β Θ).K)*R.stringMass)*
            ((f+2*‖S 2‖+f/R.q)*(1+((j-y:ℕ):ℝ))) +
        w*‖G‖*v*f*R.excess*R.stringMass*(1+((j-y:ℕ):ℝ)) := by
      gcongr
      linarith
    _ = _ := by
      unfold Cluster.Rates.gapFactor
      ring

set_option maxHeartbeats 1000000 in
theorem pair_expansion (hc : ∀ i, η.Conserves (S i)) (hs : 0 < s) (hF : Probe S j e F)
    (R : Cluster.Rates (law η β Θ) m) (hε : 0 ≤ ε) (hq : 2*ε ≤ R.q)
    (hm : e ≤ m+1) (he : e ≤ o) (ho : 0 < o)
    (hG : Past o G) (hGS : ∀ i, Commute G (totalSpin S n s 0 o i))
    (hoi : o ≤ i) (hij : i+e < j) (hn : j ≤ n) {v A f : ℝ} (hΦ : Local2 i v Φ)
    (hA : ∀ a ≤ n, ‖answer η β Θ W j F a‖ ≤ A)
    (hT : 2*ε*‖axis (spin s) (Cfg d n)‖ ≤ f) (hf : 2*ε*‖F 2‖ ≤ f)
    (hFT : ‖F 2 - axis (spin s) _‖ ≤ f) :
    ‖pairing Θ W j F G Φ - pairMain Θ W i j e o m F G Φ‖ ≤
      ‖G‖*v*(R.nearCost f ‖S 2‖*((1+((j-i:ℕ):ℝ))*Real.exp (-(R.c*(j-e-i:ℕ)))) +
        R.endCost f A*((1+‖F 2‖)*(((i+1:ℕ):ℝ)*Real.exp (-(R.c*(i-o:ℕ)))))) := by
  have hv := hΦ.nonneg
  have hE := R.excess_nonneg
  have hM := R.stringMass_nonneg
  have hC := R.coreMass_nonneg
  have hI := R.innerCost_nonneg
  have hO := R.outerCost_nonneg
  have hq₀ := R.pos
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hA₀ := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hf₀ : 0 ≤ f := (norm_nonneg _).trans hFT
  obtain ⟨N,hN⟩ : ∃ N, N = j-e := ⟨_,rfl⟩
  have hsel (y : ℕ) (hy : y ≤ n) :
      Weighted 0 y (Cell.cutMass (law η β Θ) m y) (selected η β Θ m n 0 y) := by
    have h := selected_weighted (m:=m) (n:=n) (a:=0) (k:=y) η β Θ (by omega)
    rwa [Nat.zero_add] at h
  have hcut (y : ℕ) : Cell.cutMass (law η β Θ) m y ≤ (law η β Θ).c+(law η β Θ).K :=
    (Cell.cutMass_le _ m y).trans ((law η β Θ).upper y)
  let q (X : Obs d n) := ntr (siteHom _ _ X * (G * Φ (seen W j F 0 2)))
  have hqa (X Y : Obs d n) : q (X+Y) = q X+q Y := by
    simp only [q,map_add,Matrix.add_mul,ntr_add]
  have hqs {ι : Type} (s : Finset ι) (f : ι → Obs d n) :
      q (∑ x ∈ s, f x) = ∑ x ∈ s, q (f x) := by
    simp only [q,map_sum,Finset.sum_mul,ntr_sum]
  have hqr (x : ℝ) (X : Obs d n) : q (x • X) = x • q X := by
    simp only [q,← Complex.coe_smul,map_smul,Matrix.smul_mul,ntr_smul,smul_eq_mul]
  have hb {w : ℝ} {X : Obs d n} (hX : Weighted 0 n w X) : ‖q X‖ ≤ w*(‖G‖*(v*‖F 2‖)) := by
    refine (weighted_joint hX G _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hX.nonneg_mass)
    exact (hΦ.bound _).trans_eq (by rw [seen_norm])
  have hdec := core_decomposition (η:=η) (β:=β) (T:=Θ) (n:=n) m ho hoi
    (show i < N by omega) (by omega)
  have hsplit : pairing Θ W j F G Φ - pairMain Θ W i j e o m F G Φ =
      ∑ k ∈ Core.fit m (i-o) (N-i), Core.mass (law η β Θ) k •
        (q (selected η β Θ m n 0 (i-Core.site k) *
          (stringAt η β n (i-Core.site k) (Core.cells k) *
            free η β Θ n (i-Core.site k+Core.size k) (n-(i-Core.site k+Core.size k)))) -
          coreMain Θ W j e o m F G Φ (i-Core.site k) (Core.cells k)) +
      (∑ y ∈ range o, q (selected η β Θ m n 0 y * across η β Θ m n i N y) +
        ∑ y ∈ Ico o (i+1), q (earlier η β Θ m n 0 y (y-o) * interior η β Θ m n i N y) +
        ∑ y ∈ Ico o (i+1), q (selected η β Θ m n 0 y * leftover η β Θ m n i N y)) := by
    change q (free η β Θ n 0 n) - _ = _
    rw [hdec,hqa,hqa,hqa,hqs,hqs,hqs,hqs,pairMain,← hN]
    simp only [hqr,smul_sub,sum_sub_distrib,stringAt]
    abel
  -- the four cells around the current
  have h₁ : ‖∑ k ∈ Core.fit m (i-o) (N-i), Core.mass (law η β Θ) k •
        (q (selected η β Θ m n 0 (i-Core.site k) *
          (stringAt η β n (i-Core.site k) (Core.cells k) *
            free η β Θ n (i-Core.site k+Core.size k) (n-(i-Core.site k+Core.size k)))) -
          coreMain Θ W j e o m F G Φ (i-Core.site k) (Core.cells k))‖ ≤
      ‖G‖*v*f*R.excess*R.stringMass*R.coreMass*(A*R.stringMass*Real.exp (-(R.c*(i-o:ℕ))) +
        ((law η β Θ).c+(law η β Θ).K)*Real.exp (-(R.c*(N-i:ℕ)))) := by
    have hk : ∀ k ∈ Core.fit m (i-o) (N-i), ‖Core.mass (law η β Θ) k •
        (q (selected η β Θ m n 0 (i-Core.site k) *
          (stringAt η β n (i-Core.site k) (Core.cells k) *
            free η β Θ n (i-Core.site k+Core.size k) (n-(i-Core.site k+Core.size k)))) -
          coreMain Θ W j e o m F G Φ (i-Core.site k) (Core.cells k))‖ ≤
        ‖G‖*v*f*R.excess*R.stringMass*(A*R.stringMass*Real.exp (-(R.c*(i-o:ℕ))) +
          ((law η β Θ).c+(law η β Θ).K)*Real.exp (-(R.c*(N-i:ℕ)))) *
          (Core.mass (law η β Θ) k * Real.exp (R.c*Core.size k)) := by
      intro k hk
      have hk' := Core.mem_fit.mp hk
      have h₂ := Core.right k
      have h₃ := Core.lower k
      have hp := Core.positive (law η β Θ) k
      have ht : Cell.total (Core.cells k) = Core.size k := rfl
      have h := H.core_error (Θ:=Θ) (Φ:=Φ) (y:=i-Core.site k) (t:=Core.cells k) hc hs hF R hε
        hq hm he ho hG hGS (by omega) (by omega) (by omega) hn
        (fun y' hy' => hΦ.follows y' (by omega)) (fun a ha => hΦ.passes a (by omega))
        hv hΦ.bound hA hT hf
      rw [ht,← hN] at h
      rw [norm_smul,Real.norm_of_nonneg hp]
      refine (mul_le_mul_of_nonneg_left h hp).trans ?_
      have e₁ : Real.exp (-(R.c*(i-Core.site k-o:ℕ))) ≤
          Real.exp (-(R.c*(i-o:ℕ))) * Real.exp (R.c*Core.size k) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h : ((i-o:ℕ):ℝ) ≤ ((i-Core.site k-o:ℕ):ℝ)+Core.size k := by
          exact_mod_cast (by omega : i-o ≤ (i-Core.site k-o)+Core.size k)
        nlinarith [R.tilt]
      have e₂ : Real.exp (-(R.c*(N-(i-Core.site k+Core.size k):ℕ))) ≤
          Real.exp (-(R.c*(N-i:ℕ))) * Real.exp (R.c*Core.size k) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h : ((N-i:ℕ):ℝ) ≤ ((N-(i-Core.site k+Core.size k):ℕ):ℝ)+Core.size k := by
          exact_mod_cast (by omega : N-i ≤ (N-(i-Core.site k+Core.size k))+Core.size k)
        nlinarith [R.tilt]
      calc
        _ ≤ Core.mass (law η β Θ) k * (‖G‖*v*f*R.excess*R.stringMass*
            (A*R.stringMass*(Real.exp (-(R.c*(i-o:ℕ)))*Real.exp (R.c*Core.size k)) +
              ((law η β Θ).c+(law η β Θ).K)*
                (Real.exp (-(R.c*(N-i:ℕ)))*Real.exp (R.c*Core.size k)))) := by gcongr
        _ = _ := by ring
    refine (norm_sum_le _ _).trans ((sum_le_sum hk).trans ?_)
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (R.core_sum_le _) (by positivity)).trans_eq (by ring)
  -- the last cut before the current is close to the end of the chain
  have h₂ : ‖∑ y ∈ range o, q (selected η β Θ m n 0 y * across η β Θ m n i N y)‖ ≤
      ((i+1:ℕ):ℝ)*(((law η β Θ).c+(law η β Θ).K)*
        (R.innerCost*Real.exp (-(R.c*(i-o:ℕ))))*(‖G‖*(v*‖F 2‖))) := by
    refine (norm_sum_le_of_le _ (n:=fun _ => ((law η β Θ).c+(law η β Θ).K)*
        (R.innerCost*Real.exp (-(R.c*(i-o:ℕ))))*(‖G‖*(v*‖F 2‖))) fun y hy => ?_).trans ?_
    · have hy' := mem_range.mp hy
      obtain ⟨u,hu,hB⟩ := across_weighted (T:=Θ) (n:=n) (y:=y) (o:=i) (N:=N) R (by omega)
        (by omega) (by omega)
      have hu₀ := hB.nonneg_mass
      refine (hb ((hsel y (by omega)).mul hB (Nat.zero_le _) (by omega))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (hcut y) (hu.trans ?_) hu₀ hc₀) (by positivity))
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left ?_ R.tilt.le))) hI
      exact_mod_cast (by omega : i-o ≤ i-y)
    · rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : o ≤ i+1)) (by positivity)
  have h₃ : ‖∑ y ∈ Ico o (i+1),
      q (earlier η β Θ m n 0 y (y-o) * interior η β Θ m n i N y)‖ ≤
      ((i+1:ℕ):ℝ)*(R.excess*(R.innerCost*Real.exp (-(R.c*(i-o:ℕ))))*(‖G‖*(v*‖F 2‖))) := by
    refine (norm_sum_le_of_le _ (n:=fun _ =>
        R.excess*(R.innerCost*Real.exp (-(R.c*(i-o:ℕ))))*(‖G‖*(v*‖F 2‖))) fun y hy => ?_).trans ?_
    · have hy' := mem_Ico.mp hy
      obtain ⟨u,hu,hB⟩ := interior_weighted (T:=Θ) (n:=n) (y:=y) (i:=i) (N:=N) R (by omega)
        (by omega) (by omega)
      obtain ⟨w,hw,hD⟩ := earlier_weighted (n:=n) (a:=0) (k:=y) (e:=y-o) η β Θ R (by omega)
      rw [Nat.zero_add] at hD
      have hu₀ := hB.nonneg_mass
      have hw₀ := hD.nonneg_mass
      refine (hb (hD.mul hB (Nat.zero_le _) (by omega))).trans
        (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have hx : Real.exp (-(R.c*(y-o:ℕ)))*Real.exp (-(R.c*(i-y:ℕ))) =
          Real.exp (-(R.c*(i-o:ℕ))) := by
        rw [← Real.exp_add]
        congr 1
        have h : ((i-o:ℕ):ℝ) = ((y-o:ℕ):ℝ)+((i-y:ℕ):ℝ) := by
          rw [← Nat.cast_add]
          congr 1
          omega
        rw [h]
        ring
      calc
        _ ≤ (R.excess*Real.exp (-(R.c*(y-o:ℕ))))*(R.innerCost*Real.exp (-(R.c*(i-y:ℕ)))) :=
          mul_le_mul hw hu hu₀ (by positivity)
        _ = _ := by rw [mul_mul_mul_comm,hx,mul_assoc]
    · rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i+1-o ≤ i+1))
        (by positivity)
  -- no cut between the current and the measured operator
  have h₄ : ‖∑ y ∈ Ico o (i+1), q (selected η β Θ m n 0 y * leftover η β Θ m n i N y)‖ ≤
      ‖G‖*v*(R.outerCost*(((law η β Θ).c+(law η β Θ).K)*R.stringMass*(f+2*‖S 2‖+f/R.q) +
        f*R.excess*R.stringMass)) *
        (R.tailMass*((1+((j-i:ℕ):ℝ))*Real.exp (-(R.c*(N-i:ℕ))))) := by
    have hy : ∀ y ∈ Ico o (i+1), ‖q (selected η β Θ m n 0 y * leftover η β Θ m n i N y)‖ ≤
        ‖G‖*v*(R.outerCost*(((law η β Θ).c+(law η β Θ).K)*R.stringMass*(f+2*‖S 2‖+f/R.q) +
          f*R.excess*R.stringMass)) * ((1+((j-y:ℕ):ℝ))*Real.exp (-(R.c*(N-y:ℕ)))) := by
      intro y hy
      have hy' := mem_Ico.mp hy
      obtain ⟨u,hu,hB⟩ := leftover_weighted (T:=Θ) (n:=n) (y:=y) (i:=i) (N:=N) R (by omega)
        (by omega) (by omega)
      change u ≤ R.outerCost*_ at hu
      have h := H.excess_linear (Θ:=Θ) (Φ:=Φ) (y:=y) hc R hε hq hF hm he ho hG hGS hy'.1
        (by omega) hn hB (fun y' h => hΦ.follows y' (by omega)) hΦ.blind hv hΦ.bound hf hFT
      have h₀ : 0 ≤ R.gapFactor f ‖S 2‖ := R.gapFactor_nonneg hf₀ (norm_nonneg _)
      refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu
        (by positivity)) (by positivity)).trans_eq ?_)
      unfold Cluster.Rates.gapFactor
      ring
    refine (norm_sum_le _ _).trans ((sum_le_sum hy).trans ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (R.tail_sum (by omega) (by omega)) ?_
    have := norm_nonneg (S 2)
    positivity
  rw [hsplit,← hN]
  refine (norm_add_le _ _).trans ((add_le_add h₁ ((norm_add₃_le).trans
    (add_le_add (add_le_add h₂ h₃) h₄))).trans ?_)
  obtain ⟨X,hX⟩ : ∃ X, X = Real.exp (-(R.c*(i-o:ℕ))) := ⟨_,rfl⟩
  obtain ⟨Y,hY⟩ : ∃ Y, Y = Real.exp (-(R.c*(N-i:ℕ))) := ⟨_,rfl⟩
  rw [← hX,← hY]
  have hX₀ : 0 < X := hX ▸ Real.exp_pos _
  have hY₀ : 0 < Y := hY ▸ Real.exp_pos _
  have hi₀ : (1:ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ i+1)
  have hD : (0:ℝ) ≤ ((j-i:ℕ):ℝ) := Nat.cast_nonneg _
  have hF₀ := norm_nonneg (F 2)
  have hG₀ := norm_nonneg G
  have a₁ : ‖G‖*v*f*R.excess*R.stringMass*R.coreMass*(A*R.stringMass*X) ≤
      ‖G‖*v*(f*R.excess*R.stringMass*R.coreMass*(A*R.stringMass))*
        ((1+‖F 2‖)*(((i+1:ℕ):ℝ)*X)) := by
    have h : X ≤ (1+‖F 2‖)*(((i+1:ℕ):ℝ)*X) := by
      nlinarith [mul_nonneg hF₀ (mul_nonneg (Nat.cast_nonneg (α:=ℝ) (i+1)) hX₀.le)]
    calc
      _ = ‖G‖*v*(f*R.excess*R.stringMass*R.coreMass*(A*R.stringMass))*X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have a₂ : ‖G‖*v*f*R.excess*R.stringMass*R.coreMass*
        (((law η β Θ).c+(law η β Θ).K)*Y) ≤
      ‖G‖*v*(f*R.excess*R.stringMass*R.coreMass*((law η β Θ).c+(law η β Θ).K))*
        ((1+((j-i:ℕ):ℝ))*Y) := by
    calc
      _ = ‖G‖*v*(f*R.excess*R.stringMass*R.coreMass*((law η β Θ).c+(law η β Θ).K))*Y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have a₃ : ((i+1:ℕ):ℝ)*(((law η β Θ).c+(law η β Θ).K)*(R.innerCost*X)*(‖G‖*(v*‖F 2‖))) +
        ((i+1:ℕ):ℝ)*(R.excess*(R.innerCost*X)*(‖G‖*(v*‖F 2‖))) ≤
      ‖G‖*v*(R.innerCost*((law η β Θ).c+(law η β Θ).K+R.excess))*
        ((1+‖F 2‖)*(((i+1:ℕ):ℝ)*X)) := by
    calc
      _ = ‖G‖*v*(R.innerCost*((law η β Θ).c+(law η β Θ).K+R.excess))*
          (‖F 2‖*(((i+1:ℕ):ℝ)*X)) := by ring
      _ ≤ _ := by gcongr; linarith
  unfold Cluster.Rates.nearCost Cluster.Rates.endCost Cluster.Rates.gapFactor
  linarith only [a₁,a₂,a₃]

end Strip

end Kpz.ThermalTransport.FiniteRow.SpinMoment
