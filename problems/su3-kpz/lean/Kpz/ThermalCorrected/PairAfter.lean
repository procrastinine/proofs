import Kpz.ThermalCorrected.PairExpansion

/-!
# Pair of a current and an earlier measured operator

When there is a selected cut after the measured operator and before the
current, the average factorizes and the zero mean of the current makes it
vanish. The other configurations have a long cell between the two
operators. Their total contribution decays exponentially in the distance,
uniformly in the size of the register spin.
-/

noncomputable section

open Finset

namespace Kpz.ThermalTransport.FiniteRow.Renewal

open Matrix Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Setting
open Kpz.Rows Kpz.Yangian Kpz.ThermalState Kpz.ThermalState.Block Kpz.Experiment
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {d n m o i y M : ℕ} [NeZero d] (η : Bond d) (β : ℝ) (T : Scale (Z η β))

/-- No selected cut lies after y up to o, or after M up to i. -/
def gapped (m n o M i y : ℕ) : Obs d n :=
  beyond η β T m n y (n-y) (i-y) +
    ∑ x ∈ crossing m o M y, Cell.prob (law η β T) x • (cellAt η β n y x *
      ∑ y' ∈ Ico (y+Cell.size x) (M+1), selected η β T m n (y+Cell.size x) (y'-(y+Cell.size x)) *
        beyond η β T m n y' (n-y') (i-y'))

variable {η β T} (R : Cluster.Rates (law η β T) m)
include R

/-- Trace constant of a long cell in the gap between two sites. -/
def _root_.Kpz.ThermalTransport.FiniteRow.Renewal.Cluster.Rates.gapCost
    {L : Law} {m : ℕ} (R : Cluster.Rates L m) (e : ℕ) :=
  R.excess*(1+R.cellMass*((e:ℝ)*(L.c+L.K)))

theorem gapped_weighted (hy : y ≤ o) (ho : o ≤ M) (hi : M ≤ i) (hn : i ≤ n) :
    ∃ w, w ≤ R.gapCost (M-o)*Real.exp (-(R.c*(i-M:ℕ)))*Real.exp (-(R.c*(o-y:ℕ))) ∧
      Weighted y n w (gapped η β T m n o M i y) := by
  have hE := R.excess_nonneg
  have hC := R.cellMass_nonneg
  have hc := add_nonneg (law η β T).cpos.le (law η β T).bound
  obtain ⟨u,hu,hB⟩ := beyond_at (T:=T) (y:=y) (N:=i) R (by omega) hn
  have hx : ∀ x ∈ crossing m o M y, ∃ w,
      w ≤ (((M-o:ℕ):ℝ)*((law η β T).c+(law η β T).K)*R.excess*Real.exp (-(R.c*(i-M:ℕ)))) ∧
      Weighted (y+Cell.size x) n w (∑ y' ∈ Ico (y+Cell.size x) (M+1),
        selected η β T m n (y+Cell.size x) (y'-(y+Cell.size x)) *
          beyond η β T m n y' (n-y') (i-y')) := by
    intro x hx
    have hx' := (mem_crossing (by omega)).mp hx
    have hy' : ∀ y' ∈ Ico (y+Cell.size x) (M+1), ∃ w,
        w ≤ ((law η β T).c+(law η β T).K)*(R.excess*Real.exp (-(R.c*(i-M:ℕ)))) ∧
        Weighted (y+Cell.size x) n w (selected η β T m n (y+Cell.size x) (y'-(y+Cell.size x)) *
          beyond η β T m n y' (n-y') (i-y')) := by
      intro y' hy'
      have h := mem_Ico.mp hy'
      obtain ⟨v,hv,hD⟩ := beyond_at (T:=T) (y:=y') (N:=i) R (by omega) hn
      have hs := selected_weighted (m:=m) (n:=n) (a:=y+Cell.size x)
        (k:=y'-(y+Cell.size x)) η β T (by omega)
      rw [show y+Cell.size x+(y'-(y+Cell.size x)) = y' by omega] at hs
      refine ⟨_,mul_le_mul ((Cell.cutMass_le _ _ _).trans ((law η β T).upper _))
        (hv.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
          (mul_le_mul_of_nonneg_left ?_ R.tilt.le))) hE)) hD.nonneg_mass hc,
        hs.mul hD (by omega) (by omega)⟩
      exact_mod_cast (by omega : i-M ≤ i-y')
    choose! w hw hD using hy'
    refine ⟨_,(sum_le_sum hw).trans ?_,Weighted.sum hD⟩
    rw [sum_const,Nat.card_Ico,nsmul_eq_mul]
    have h : ((M+1-(y+Cell.size x):ℕ):ℝ) ≤ ((M-o:ℕ):ℝ) := by exact_mod_cast (by omega)
    exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring)
  choose! w hw hD using hx
  refine ⟨_,?_,hB.add (Weighted.sum fun x hx => ((cellAt_weighted η β
    (by have := (mem_crossing (o:=o) (by omega)).mp hx; omega)).mul (hD x hx)
      (Nat.le_add_right ..) (by have := (mem_crossing (o:=o) (by omega)).mp hx; omega)).smul
        (Cell.positive (law η β T) x).le)⟩
  have h₁ := R.long_mass (e:=o-y) (crossing m o M y)
    (fun x hx => by have := (mem_crossing (o:=o) (by omega)).mp hx; omega)
  have h₂ : Real.exp (-(R.c*(i-y:ℕ))) ≤
      Real.exp (-(R.c*(i-M:ℕ)))*Real.exp (-(R.c*(o-y:ℕ))) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h : ((i-M:ℕ):ℝ)+((o-y:ℕ):ℝ) ≤ ((i-y:ℕ):ℝ) := by exact_mod_cast (by omega)
    nlinarith [R.tilt]
  have h₃ : ∑ x ∈ crossing m o M y, Cell.prob (law η β T) x*(1*w x) ≤
      (((M-o:ℕ):ℝ)*((law η β T).c+(law η β T).K)*R.excess*Real.exp (-(R.c*(i-M:ℕ)))) *
        (R.cellMass*Real.exp (-(R.c*(o-y:ℕ)))) := by
    refine le_trans (sum_le_sum fun x hx => ?_)
      ((Finset.sum_mul ..).symm.trans_le ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_left h₁ (by positivity))))
    rw [one_mul]
    exact mul_le_mul_of_nonneg_left (hw x hx) (Cell.positive _ x).le
  refine (add_le_add (hu.trans (mul_le_mul_of_nonneg_left h₂ hE)) h₃).trans_eq ?_
  unfold Cluster.Rates.gapCost
  ring

end Kpz.ThermalTransport.FiniteRow.Renewal

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n a b i j k l e o s m y z M : ℕ} [NeZero d] {ε : ℝ} {S : Cartesian (One d)}
  {W : Steps (Joint (SymIdx 2 s) d n)} {F : Cartesian (Joint (SymIdx 2 s) d n)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Block.Z η β)} {P J : Obs d n} {G : Joint (SymIdx 2 s) d n}
  {Φ Ψ : AddMonoid.End (Joint (SymIdx 2 s) d n)}

/-- The operation has zero mean in the free state behind any cut up to i. -/
def Centred (Θ : Scale (Block.Z η β)) (i : ℕ)
    (Φ : AddMonoid.End (Joint (SymIdx 2 s) d n)) : Prop :=
  ∀ z ≤ i, ∀ X, Past z X → ∀ Z, Past z Z →
    ntr (siteHom _ _ (free η β Θ n z (n-z)) * (X * Φ Z)) = 0

lemma centred_mean {z : ℕ} (hz : z ≤ n) (hJ : After z J)
    (h : ntr (free η β Θ n z (n-z) * J) = 0) {X Z : Joint (SymIdx 2 s) d n}
    (hX : Past z X) (hZ : Past z Z) :
    ntr (siteHom _ _ (free η β Θ n z (n-z)) * (X * (siteHom _ _ J * Z))) = 0 := by
  have hf := (free_weighted (n:=n) (a:=z) (k:=n-z) η β Θ (by omega)).left
  have hfJ : After z (free η β Θ n z (n-z) * J) := hf.mul hJ
  rw [← Matrix.mul_assoc X,(commute_past hX hJ).eq,Matrix.mul_assoc _ X,← Matrix.mul_assoc,
    ← map_mul,split_past hfJ (hX.mul hZ),h,zero_mul]

lemma Centred.left (hn : i ≤ n) (hJ : After i J)
    (h : ∀ z ≤ i, ntr (free η β Θ n z (n-z) * J) = 0) : Centred Θ i (leftOf s J) :=
  fun z hz _ hX Z hZ => centred_mean (hz.trans hn) (hJ.weaken hz) (h z hz) hX hZ

lemma Centred.right (hn : i ≤ n) (hJ : After i J)
    (h : ∀ z ≤ i, ntr (free η β Θ n z (n-z) * J) = 0) : Centred Θ i (rightOf s J) := by
  intro z hz X hX Z hZ
  rw [rightOf_apply,(commute_past hZ (hJ.weaken hz)).eq]
  exact centred_mean (hz.trans hn) (hJ.weaken hz) (h z hz) hX hZ

/-- Only the gapped configurations contribute behind a cut. -/
lemma Centred.gap (h : Centred Θ i Φ) (hy : y ≤ o) (ho : o < M) (hi : M < i) (hn : i ≤ n)
    {X : Obs d n} (hX : Before y X) (hG : Past y G) {Z : Joint (SymIdx 2 s) d n}
    (hZ : Past (M+1) Z) :
    ntr (siteHom _ _ (X * across η β Θ m n o i y) * (G * Φ Z)) =
      ntr (siteHom _ _ (X * gapped η β Θ m n o M i y) * (G * Φ Z)) := by
  let q (D : Obs d n) := ntr (siteHom _ _ (X*D) * (G * Φ Z))
  have hqa (D D' : Obs d n) : q (D+D') = q D+q D' := by
    simp only [q,Matrix.mul_add,Matrix.add_mul,map_add,ntr_add]
  have hqs {ι : Type} (s : Finset ι) (f : ι → Obs d n) :
      q (∑ x ∈ s, f x) = ∑ x ∈ s, q (f x) := by
    simp only [q,Finset.mul_sum,Finset.sum_mul,map_sum,ntr_sum]
  have hqr (x : ℝ) (D : Obs d n) : q (x • D) = x • q D := by
    simp only [q,← Complex.coe_smul,Matrix.mul_smul,Matrix.smul_mul,map_smul,ntr_smul,
      smul_eq_mul]
  have hz : ∀ z, M < z → z ≤ i → ∀ D : Obs d n, Before z D →
      q (D * free η β Θ n z (n-z)) = 0 := by
    intro z hz hzi D hD
    change ntr (siteHom _ _ (X*(D*_)) * (G * Φ Z)) = 0
    have hXD : Before z (X*D) := (hX.weaken (by omega)).mul hD
    have hf := (free_weighted (n:=n) (a:=z) (k:=n-z) η β Θ (by omega)).left
    rw [← Matrix.mul_assoc X,(commute_separate hXD hf).eq,map_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc _ G]
    exact h z hzi _ ((Misses.site hXD).mul (hG.mono fun _ h => by omega)) Z
      (hZ.mono fun _ h => by omega)
  have hsplit : crossing m o i y = crossing m o M y ∪ crossing m M i y := by
    ext x
    rw [mem_union,mem_crossing (by omega),mem_crossing (by omega),mem_crossing (by omega)]
    omega
  have hd : Disjoint (crossing m o M y) (crossing m M i y) := by
    rw [disjoint_left]
    intro x hx hx'
    have h₁ := (mem_crossing (by omega)).mp hx
    have h₂ := (mem_crossing (by omega)).mp hx'
    omega
  change q _ = q _
  rw [across,gapped,hqa,hqa,hsplit,sum_union hd,hqa,add_comm (_+_) (q (beyond _ _ _ _ _ _ _ _))]
  refine congrArg (_ + ·) ?_
  have h₁ : q (∑ x ∈ crossing m M i y, Cell.prob (law η β Θ) x •
      (cellAt η β n y x * free η β Θ n (y+Cell.size x) (n-(y+Cell.size x)))) = 0 := by
    rw [hqs]
    refine sum_eq_zero fun x hx => ?_
    have h₂ := (mem_crossing (by omega)).mp hx
    rw [hqr,hz _ h₂.1 h₂.2 _ (cellAt_weighted η β (by omega)).right,smul_zero]
  rw [h₁,add_zero,hqs,hqs]
  refine sum_congr rfl fun x hx => ?_
  have h₂ := (mem_crossing (by omega)).mp hx
  rw [hqr,hqr,free_crossing (η:=η) (β:=β) (T:=Θ) (a:=y+Cell.size x) (o:=M) (N:=i) m h₂.2 hi hn,
    Finset.mul_sum,Finset.mul_sum,hqs,hqs]
  refine congrArg _ (sum_congr rfl fun y' hy' => ?_)
  have h₃ := mem_Ico.mp hy'
  have hs := selected_weighted (m:=m) (n:=n) (a:=y+Cell.size x)
    (k:=y'-(y+Cell.size x)) η β Θ (by omega)
  rw [show y+Cell.size x+(y'-(y+Cell.size x)) = y' by omega] at hs
  have hc : Before y' (cellAt η β n y x *
      selected η β Θ m n (y+Cell.size x) (y'-(y+Cell.size x))) :=
    ((cellAt_weighted η β (by omega)).right.weaken h₃.1).mul hs.right
  rw [across,← Matrix.mul_assoc,Matrix.mul_add,hqa,Matrix.mul_assoc _ _ (beyond _ _ _ _ _ _ _ _),
    Finset.mul_sum,hqs]
  refine (congrArg (· + _) (sum_eq_zero fun x' hx' => ?_)).trans (zero_add _)
  have h₄ := (mem_crossing (by omega)).mp hx'
  rw [Matrix.mul_smul,hqr,← Matrix.mul_assoc,hz _ h₄.1 h₄.2 _
    ((hc.weaken (Nat.le_add_right _ _)).mul (cellAt_weighted η β (by omega)).right),smul_zero]

/-- Cost of the pair with an earlier measured operator. -/
def _root_.Kpz.ThermalTransport.FiniteRow.Renewal.Cluster.Rates.afterCost
    {L : Law} {m : ℕ} (R : Cluster.Rates L m) (e : ℕ) (f σ : ℝ) :=
  (R.innerCost+R.gapCost (2*e))*R.gapFactor f σ*(R.tailMass*(1+(e:ℝ)))

namespace Strip
variable (H : Strip W S e ε)
include H

lemma seen_past (hF : Past (j+e) (F 2)) : Past (j+e) (seen W j F 0 2) :=
  Misses.turn ((H.support 0 j (Nat.zero_le _)).mono (by omega)).inverse hF

theorem pair_after (hc : ∀ i, η.Conserves (S i)) (hF : Probe S j e F)
    (hFp : Past (j+e) (F 2)) (R : Cluster.Rates (law η β Θ) m) (hε : 0 ≤ ε)
    (hq : 2*ε ≤ R.q) (hm : e ≤ m+1) (he₀ : 0 < e) (he : e ≤ o)
    (hG : Past o G) (hGS : ∀ i, Commute G (totalSpin S n s 0 o i))
    (hoj : o+e ≤ j) (hij : j ≤ i+e) (hi : i ≤ n) (hn : j ≤ n) {v f : ℝ}
    (hΦ : Local2 i v Φ) (hΦ₀ : Centred Θ i Φ)
    (hf : 2*ε*‖F 2‖ ≤ f) (hFT : ‖F 2 - axis (spin s) _‖ ≤ f) :
    ‖pairing Θ W j F G Φ‖ ≤
      ‖G‖*v*(R.afterCost e f ‖S 2‖*Real.exp (-(R.c*(i-(j+e):ℕ))) +
        ((law η β Θ).c+(law η β Θ).K)*R.innerCost*
          (‖F 2‖*((j:ℝ)*Real.exp (-(R.c*(j-e-o:ℕ)))))) := by
  have hv := hΦ.nonneg
  have hI := R.innerCost_nonneg
  have hE := R.excess_nonneg
  have hC := R.cellMass_nonneg
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hf₀ : 0 ≤ f := (norm_nonneg _).trans hFT
  have hg := R.gapFactor_nonneg hf₀ (norm_nonneg (S 2))
  have hgc : 0 ≤ R.gapCost (2*e) := by unfold Cluster.Rates.gapCost; positivity
  obtain ⟨N,hN⟩ : ∃ N, N = j-e := ⟨_,rfl⟩
  have hsel (y : ℕ) (hy : y ≤ n) :
      Weighted 0 y (Cell.cutMass (law η β Θ) m y) (selected η β Θ m n 0 y) := by
    have h := selected_weighted (m:=m) (n:=n) (a:=0) (k:=y) η β Θ (by omega)
    rwa [Nat.zero_add] at h
  have hcut (y : ℕ) : Cell.cutMass (law η β Θ) m y ≤ (law η β Θ).c+(law η β Θ).K :=
    (Cell.cutMass_le _ m y).trans ((law η β Θ).upper y)
  let q (X : Obs d n) := ntr (siteHom _ _ X * (G * Φ (seen W j F 0 2)))
  have hqs {ι : Type} (s : Finset ι) (f : ι → Obs d n) :
      q (∑ x ∈ s, f x) = ∑ x ∈ s, q (f x) := by
    simp only [q,map_sum,Finset.sum_mul,ntr_sum]
  have hb {w : ℝ} {X : Obs d n} (hX : Weighted 0 n w X) : ‖q X‖ ≤ w*(‖G‖*(v*‖F 2‖)) := by
    refine (weighted_joint hX G _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) hX.nonneg_mass)
    exact (hΦ.bound _).trans_eq (by rw [seen_norm])
  obtain ⟨B,hB⟩ : ∃ B, B = (R.innerCost+R.gapCost (2*e))*Real.exp (-(R.c*(i-(j+e):ℕ))) :=
    ⟨_,rfl⟩
  have hB₀ : 0 ≤ B := hB ▸ by positivity
  -- a limit for the next cell, and the part that contributes
  obtain ⟨I,hNI,hIn,hL⟩ : ∃ I, N < I ∧ I ≤ n ∧ ∀ y ∈ Ico o (N+1), ∃ L : Obs d n, ∃ w,
      w ≤ B*Real.exp (-(R.c*(N-y:ℕ))) ∧ Weighted y n w L ∧
      q (selected η β Θ m n 0 y * across η β Θ m n N I y) = q (selected η β Θ m n 0 y * L) := by
    by_cases h : i < j+e
    · refine ⟨n,by omega,le_rfl,fun y hy => ?_⟩
      have hy' := mem_Ico.mp hy
      obtain ⟨w,hw,hD⟩ := across_weighted (T:=Θ) (n:=n) (y:=y) (o:=N) (N:=n) R (by omega)
        (by omega) le_rfl
      refine ⟨_,w,hw.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le),hD,rfl⟩
      rw [hB,show i-(j+e) = 0 by omega,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,mul_one]
      exact le_add_of_nonneg_right hgc
    · refine ⟨i,by omega,hi,fun y hy => ?_⟩
      have hy' := mem_Ico.mp hy
      obtain ⟨w,hw,hD⟩ := gapped_weighted (T:=Θ) (n:=n) (y:=y) (o:=N) (M:=j+e-1) (i:=i) R
        (by omega) (by omega) (by omega) hi
      refine ⟨_,w,hw.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le),hD,?_⟩
      · rw [hB]
        have h₁ : R.gapCost (j+e-1-N) ≤ R.innerCost+R.gapCost (2*e) := by
          have h : ((j+e-1-N:ℕ):ℝ) ≤ ((2*e:ℕ):ℝ) := by exact_mod_cast (by omega)
          have h' : R.gapCost (j+e-1-N) ≤ R.gapCost (2*e) := by
            unfold Cluster.Rates.gapCost
            gcongr
          linarith
        have h₂ : Real.exp (-(R.c*(i-(j+e-1):ℕ))) ≤ Real.exp (-(R.c*(i-(j+e):ℕ))) :=
          Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
            (by exact_mod_cast (by omega : i-(j+e) ≤ i-(j+e-1))) R.tilt.le))
        exact mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity)
      · have hP : Past (j+e-1+1) (seen W j F 0 2) := by
          rw [show j+e-1+1 = j+e by omega]
          exact H.seen_past hFp
        exact hΦ₀.gap (m:=m) (y:=y) (o:=N) (M:=j+e-1) (by omega) (by omega) (by omega) hi
          (hsel y (by omega)).right (hG.mono fun _ h => by omega) hP
  choose! L w hw hD hqL using hL
  have hdec := free_crossing (η:=η) (β:=β) (T:=Θ) (n:=n) (a:=0) (o:=N) (N:=I) m
    (Nat.zero_le _) hNI hIn
  simp only [Nat.sub_zero] at hdec
  have hsplit : pairing Θ W j F G Φ =
      ∑ y ∈ range o, q (selected η β Θ m n 0 y * across η β Θ m n N I y) +
        ∑ y ∈ Ico o (N+1), q (selected η β Θ m n 0 y * L y) := by
    change q (free η β Θ n 0 n) = _
    rw [hdec,hqs,← sum_Ico_consecutive _ (Nat.zero_le o) (by omega : o ≤ N+1),
      Nat.Ico_zero_eq_range,sum_congr rfl hqL]
  have h₁ : ‖∑ y ∈ range o, q (selected η β Θ m n 0 y * across η β Θ m n N I y)‖ ≤
      (j:ℝ)*(((law η β Θ).c+(law η β Θ).K)*
        (R.innerCost*Real.exp (-(R.c*(N-o:ℕ))))*(‖G‖*(v*‖F 2‖))) := by
    refine (norm_sum_le_of_le _ (n:=fun _ => ((law η β Θ).c+(law η β Θ).K)*
        (R.innerCost*Real.exp (-(R.c*(N-o:ℕ))))*(‖G‖*(v*‖F 2‖))) fun y hy => ?_).trans ?_
    · have hy' := mem_range.mp hy
      obtain ⟨u,hu,hA⟩ := across_weighted (T:=Θ) (n:=n) (y:=y) (o:=N) (N:=I) R (by omega)
        (by omega) hIn
      refine (hb ((hsel y (by omega)).mul hA (Nat.zero_le _) (by omega))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (hcut y) (hu.trans ?_) hA.nonneg_mass hc₀)
          (by positivity))
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left ?_ R.tilt.le))) hI
      exact_mod_cast (by omega : N-o ≤ N-y)
    · rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : o ≤ j)) (by positivity)
  have h₂ : ‖∑ y ∈ Ico o (N+1), q (selected η β Θ m n 0 y * L y)‖ ≤
      B*(‖G‖*v*R.gapFactor f ‖S 2‖)*(R.tailMass*(1+(e:ℝ))) := by
    have hy : ∀ y ∈ Ico o (N+1), ‖q (selected η β Θ m n 0 y * L y)‖ ≤
        B*(‖G‖*v*R.gapFactor f ‖S 2‖)*((1+((j-y:ℕ):ℝ))*Real.exp (-(R.c*(N-y:ℕ)))) := by
      intro y hy
      have hy' := mem_Ico.mp hy
      have h := H.excess_linear (Θ:=Θ) (Φ:=Φ) (y:=y) hc R hε hq hF hm he (by omega) hG hGS
        hy'.1 (by omega) hn (hD y hy) (fun y' h => hΦ.follows y' (by omega)) hΦ.blind hv
        hΦ.bound hf hFT
      refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw y hy)
        (by positivity)) (by positivity)).trans_eq (by ring))
    refine (norm_sum_le _ _).trans ((sum_le_sum hy).trans ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((R.tail_sum le_rfl (by omega)).trans_eq ?_) (by positivity)
    rw [Nat.sub_self,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero,mul_one,
      show j-N = e by omega]
  rw [hsplit,← hN]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  rw [hB]
  unfold Cluster.Rates.afterCost
  ring

end Strip

end Kpz.ThermalTransport.FiniteRow.SpinMoment
