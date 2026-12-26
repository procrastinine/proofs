import Kpz.ThermalCorrected.ChainPair
import Kpz.ThermalCorrected.ChargeRow
import Kpz.ThermalCorrected.StationaryKernel

/-!
# Plane waves of transported spins

The spin that a row of unitary windows transports is a plane wave of
operators, one for each cut. The pairs of these waves are sums of the pairs
of single operators.
-/

noncomputable section

open Finset Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
open Kpz.ThermalTransport.Weighted (symPair)
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n i j a c e s m w N : ℕ} [NeZero d] {J C g T κ γ ε : ℝ} {S : Cartesian (One d)}
  {η : Bond d} {β k : ℝ} {Θ : Scale (Block.Z η β)} {W : ∀ n, Steps (Joint (SymIdx 2 s) d n)}
  {H₀ G : Joint (SymIdx 2 s) d n} {t : ℂ} {M : Obs d 2}

/-- The average of two plane waves. -/
lemma wave_pairs {A : ℕ → Joint (SymIdx 2 s) d n} (hA : ∀ x, (A x)ᴴ = A x)
    (B : ℕ → Joint (SymIdx 2 s) d n) (H₀ : Joint (SymIdx 2 s) d n) (β k : ℝ) (N : ℕ) :
    symPair H₀ β (plane k N A) (plane k N B) =
      ∑ x ∈ range N, ∑ y ∈ range N, ph k ((y:ℤ)-x) * symMean H₀ β (A x) (B y) := by
  have h₁ : gibbs H₀ β ((plane k N A)ᴴ * plane k N B) =
      ∑ x ∈ range N, ∑ y ∈ range N, ph k ((y:ℤ)-x) * gibbs H₀ β (A x*B y) := by
    rw [plane,plane,conjTranspose_sum,Finset.sum_mul,gibbs_sum]
    simp only [Finset.mul_sum,conjTranspose_smul,hA,smul_mul_assoc,mul_smul_comm,
      gibbs_sum,gibbs_smul,Complex.star_def,← ph_neg,← mul_assoc,← ph_add,sub_eq_add_neg]
  have h₂ : gibbs H₀ β (plane k N B * (plane k N A)ᴴ) =
      ∑ x ∈ range N, ∑ y ∈ range N, ph k ((y:ℤ)-x) * gibbs H₀ β (B y*A x) := by
    rw [plane,plane,conjTranspose_sum,Finset.mul_sum,gibbs_sum]
    simp only [Finset.sum_mul,conjTranspose_smul,hA,smul_mul_assoc,mul_smul_comm,
      gibbs_sum,gibbs_smul,Complex.star_def,← ph_neg,Finset.mul_sum,← mul_assoc,← ph_add,
      sub_eq_add_neg,add_comm]
  rw [symPair,h₁,h₂,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib,sum_div]
  refine sum_congr rfl fun y _ => ?_
  rw [symMean]
  ring

/-- The transported spin at one cut. -/
def spinCut (V : Steps (Joint (SymIdx 2 s) d n)) (S : Cartesian (One d)) (e j : ℕ) :
    Joint (SymIdx 2 s) d n := seen V j (measuredAt V S j e) 0 2

/-- The transport of the spins to the left of a cut is local at the cut. -/
lemma Strip.carried_cut {V : Steps (Joint (SymIdx 2 s) d n)} (H : Strip V S e ε)
    (hj : e ≤ j) (hn : j+e ≤ n) :
    carried (row V 0 n) (auxHom _ _ (Symmetric.spin s 2) + siteHom _ _ (spinOn S n 0 j 2))
      (siteHom _ _ (spinOn S n 0 j 2)) = spinCut V S e j := by
  obtain ⟨Q,hQ⟩ : ∃ Q, Q = siteHom (SymIdx 2 s) (Cfg d n) (spinOn S n 0 j 2) := ⟨_,rfl⟩
  obtain ⟨T,hT⟩ : ∃ T, T = auxHom (SymIdx 2 s) (Cfg d n) (Symmetric.spin s 2) := ⟨_,rfl⟩
  have h₁ : Commute (row V 0 j : Joint (SymIdx 2 s) d n) (T+Q) := by
    rw [hT,hQ]
    exact H.total 0 j (Nat.zero_le _) (by omega) 2
  have h₂ : Commute (row V j n : Joint (SymIdx 2 s) d n) Q := by
    rw [hQ]
    exact commute_later (a:=j) ((H.support j n (by omega)).mono fun _ h => .inl h)
      ((spinOn_avoid 0 j 2).mono fun _ h => .inr h)
  have h₃ : turn (edge V e j) (siteHom (SymIdx 2 s) (Cfg d n) (spinOn S n 0 (j-e) 2)) =
      siteHom (SymIdx 2 s) (Cfg d n) (spinOn S n 0 (j-e) 2) := by
    have h : Commute (edge V e j : Joint (SymIdx 2 s) d n)
        (siteHom (SymIdx 2 s) (Cfg d n) (spinOn S n 0 (j-e) 2)) :=
      commute_later (a:=j-e) ((H.edge_support hj).mono fun _ h => .inl h)
        ((spinOn_avoid 0 (j-e) 2).mono fun _ h => .inr h)
    exact turn_fixed h
  have h₄ : row V 0 n = row V j n * (edge V e j)⁻¹ * row V 0 j := by
    rw [edge,inv_inv,← H.memory.join_exact (by omega : 0 ≤ j-e) (by omega) hn,join]
    group
  have h₅ : measuredAt V S j e 2 = (T+Q) - turn (edge V e j) Q := by
    rw [measuredAt,← hT,hQ,spinOn_split (Nat.zero_le (j-e)) (by omega : j-e ≤ j),map_add,map_add,h₃]
    abel
  rw [← hQ,← hT,carried,spinCut,seen,h₅,map_sub]
  have h₆ : turn (row V 0 j)⁻¹ (T+Q) = T+Q := turn_fixed (inverse_commute h₁)
  have h₇ : conjugate (row V 0 n)⁻¹ Q = turn (row V 0 j)⁻¹ (turn (edge V e j) Q) := by
    have h₈ : (row V 0 n)⁻¹ = (row V 0 j)⁻¹ * (edge V e j * (row V j n)⁻¹) := by
      rw [h₄]
      group
    have h₉ : turn (row V j n)⁻¹ Q = Q := turn_fixed (inverse_commute h₂)
    rw [h₈]
    refine (conjugate_comp _ _ _).trans (congrArg (conjugate (row V 0 j)⁻¹) ?_)
    exact (conjugate_comp _ _ _).trans (congrArg (conjugate (edge V e j)) h₉)
  rw [h₆,h₇]

/-- Constant for the size of the transported spin, without its dependence on the
auxiliary spin. -/
def sizeCost (R : Cluster.Rates (law η β Θ) m) (e : ℕ) (p σ v T g : ℝ) : ℝ :=
  2*(T*(g*(1+p)*((law η β Θ).c+(law η β Θ).K)*
    R.laterCost (1+p) (p*R.excess*R.stringMass) (v*R.driveMass e p σ) (1+p)) + (1+p)^2) +
      (4*e+1)*(1+p)^2

lemma later_scale (R : Cluster.Rates (law η β Θ) m) {A B T F q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hT : 0 ≤ T) (hF : 0 ≤ F) (hq : 1 ≤ q) :
    R.laterCost (A*q) B (q^2*T) (F*q) ≤ q^3*R.laterCost A B T F := by
  have h₁ := R.excess_nonneg
  have h₂ := R.stringMass_nonneg
  have h₃ := R.tailMass_nonneg
  have h₄ := R.cellMass_nonneg
  have h₅ : 1 ≤ q^3 := one_le_pow₀ hq
  have h₆ : q ≤ q^3 := le_self_pow₀ hq (by norm_num)
  unfold Cluster.Rates.laterCost
  calc
    _ = R.tailMass*(R.cellMass*(q^3*(A*R.stringMass*T) + 1*(B*R.tailMass)) +
        q*(R.excess*F*R.tailMass)) := by ring
    _ ≤ R.tailMass*(R.cellMass*(q^3*(A*R.stringMass*T) + q^3*(B*R.tailMass)) +
        q^3*(R.excess*F*R.tailMass)) := by gcongr
    _ = _ := by ring

namespace Sweeps
variable (H : Sweeps W S e (J/s)) (hJ : 0 ≤ J) (hc : ∀ i, η.Conserves (S i))
  (R : Cluster.Rates (law η β Θ) m) (hR : R.Scales w e s) (hq : 2*(J/s) ≤ R.q)
  (hm : e ≤ m+1) (E : EndState S Θ H₀ G t κ T g)
include H hJ hc hR hq hm E

/-- The double sum of the pairs of transported spins. -/
theorem size_sum {v : ℝ} (ha : 2*s ≤ a) (hN : a+N+s ≤ n) (hN' : N*κ*(s:ℝ)^2 ≤ 1) (hv : 0 < v)
    (hf : Summable fun c => ‖flow Θ W e m c‖)
    (hf' : ∑' c, ‖flow Θ W e m c‖ ≤ 1-(v*(s:ℝ)^2)⁻¹) :
    ∑ x ∈ range N, ∑ y ∈ range N, ‖symMean H₀ β (spinCut (W n) S e (a+x)) (spinCut (W n) S e (a+y))‖ ≤
      N*(sizeCost R e (probeCost J ‖S 2‖ e) ‖S 2‖ v T g*(s:ℝ)^4) := by
  classical
  have hp₀ : 0 ≤ probeCost J ‖S 2‖ e := probeCost_nonneg hJ (norm_nonneg _)
  have hlater (b : ℕ) (hb : 2*s ≤ b) {u : Finset ℕ} (hu : ∀ j ∈ u, b+2*e < j ∧ j+s ≤ n)
      (hu' : u.card ≤ N) :=
    H.later_spins (Θ:=Θ) hJ hc R hR hq hm E hb hu (le_trans (by have := E.positive; gcongr) hN') (by have := hR.pos; positivity) hf hf'
  have hdm := driveMass_nonneg R e hp₀ (norm_nonneg (S 2))
  obtain ⟨p,hp⟩ : ∃ p, p = probeCost J ‖S 2‖ e := ⟨_,rfl⟩
  rw [← hp] at hlater hdm ⊢
  rw [← hp] at hp₀
  have h₄ := hR.low
  have hw := hR.wide
  have hs₁ := hR.one_le
  have hs₀ := hR.pos
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hT₀ := E.cost_nonneg
  have hg₀ := E.factor_nonneg
  have h₁ := R.excess_nonneg
  have h₂ := R.stringMass_nonneg
  obtain ⟨Y,hY⟩ : ∃ Y, Y = T*(g*(1+p)*((law η β Θ).c+(law η β Θ).K)*
    R.laterCost (1+p) (p*R.excess*R.stringMass) (v*R.driveMass e p ‖S 2‖) (1+p)) := ⟨_,rfl⟩
  have hbound : T*(g*((1+p)*s)*((law η β Θ).c+(law η β Θ).K)*
        R.laterCost ((1+p)*s) (p*R.excess*R.stringMass)
          ((v*(s:ℝ)^2)⁻¹⁻¹*R.driveMass e p ‖S 2‖) ((1+p)*s)) + (1+p)^2 ≤
      (Y+(1+p)^2)*(s:ℝ)^4 := by
    have h := later_scale R (A:=1+p) (B:=p*R.excess*R.stringMass)
      (T:=v*R.driveMass e p ‖S 2‖) (F:=1+p) (by positivity) (by positivity) (by positivity)
      (by positivity) hs₁
    have he : (v*(s:ℝ)^2)⁻¹⁻¹*R.driveMass e p ‖S 2‖ = (s:ℝ)^2*(v*R.driveMass e p ‖S 2‖) := by
      rw [inv_inv]
      ring
    have hq₀ : 0 ≤ (1+p)^2 := by positivity
    rw [he,add_mul Y]
    refine add_le_add ?_ (le_mul_of_one_le_right hq₀ (one_le_pow₀ hs₁))
    calc
      _ ≤ T*(g*((1+p)*s)*((law η β Θ).c+(law η β Θ).K)*
          ((s:ℝ)^3*R.laterCost (1+p) (p*R.excess*R.stringMass) (v*R.driveMass e p ‖S 2‖) (1+p))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) hT₀
      _ = _ := by rw [hY]; ring
  let D (x : ℕ) := spinCut (W n) S e (a+x)
  let f (x y : ℕ) : ℝ := if x+2*e < y then ‖symMean H₀ β (D x) (D y)‖ else 0
  have hf₀ (x y : ℕ) : 0 ≤ f x y := by
    dsimp only [f]
    split
    · exact norm_nonneg _
    · exact le_rfl
  have hD (x : ℕ) (hx : x < N) : ‖D x‖ ≤ (1+p)*s := by
    change ‖seen (W n) (a+x) (measuredAt (W n) S (a+x) e) 0 2‖ ≤ _
    rw [Strip.seen_norm,hp]
    exact measured_norm (H.strip n) (by omega) hJ (by omega) (by omega)
  have hrow (x : ℕ) (hx : x ∈ range N) : ∑ y ∈ range N, f x y ≤ (Y+(1+p)^2)*(s:ℝ)^4 := by
    have hx' := mem_range.mp hx
    have h := hlater (a+x) (by omega) (u:=((range N).filter (x+2*e < ·)).map (addLeftEmbedding a))
      (fun j hj => by
        obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hj
        obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
        have hy₃ := mem_range.mp hy₁
        change a+x+2*e < a+y ∧ a+y+s ≤ n
        omega)
      (by
        rw [card_map]
        exact (card_filter_le _ _).trans (by rwa [card_range]))
    rw [sum_map] at h
    refine (le_of_eq ?_).trans (h.trans hbound)
    exact (sum_filter _ _).symm
  have hnear (x : ℕ) (hx : x ∈ range N) :
      ∑ y ∈ range N, (if x ≤ y+2*e ∧ y ≤ x+2*e then ((1+p)*s)^2 else 0) ≤
        (4*e+1)*((1+p)*s)^2 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have h : (range N).filter (fun y => x ≤ y+2*e ∧ y ≤ x+2*e) ⊆ Finset.Icc (x-2*e) (x+2*e) :=
      fun y hy => by
        have := (mem_filter.mp hy).2
        exact mem_Icc.mpr (by omega)
    have h' := card_le_card h
    rw [Nat.card_Icc] at h'
    have h'' : ((range N).filter (fun y => x ≤ y+2*e ∧ y ≤ x+2*e)).card ≤ 4*e+1 := by omega
    exact_mod_cast h''
  have ht (x : ℕ) (hx : x ∈ range N) (y : ℕ) (hy : y ∈ range N) :
      ‖symMean H₀ β (D x) (D y)‖ ≤
        f x y + f y x + (if x ≤ y+2*e ∧ y ≤ x+2*e then ((1+p)*s)^2 else 0) := by
    by_cases h₁ : x+2*e < y
    · rw [show f x y = ‖symMean H₀ β (D x) (D y)‖ from ite_eq_left h₁,ite_eq_right (by omega),add_zero]
      exact le_add_of_nonneg_right (hf₀ _ _)
    by_cases h₂ : y+2*e < x
    · rw [show f y x = ‖symMean H₀ β (D y) (D x)‖ from ite_eq_left h₂,ite_eq_right (by omega),add_zero,
        symMean_comm]
      exact le_add_of_nonneg_left (hf₀ _ _)
    · rw [ite_eq_left (by omega)]
      refine le_trans ?_ (le_add_of_nonneg_left (add_nonneg (hf₀ _ _) (hf₀ _ _)))
      refine (E.mean_bound _ _).trans ((mul_le_mul (hD x (mem_range.mp hx)) (hD y (mem_range.mp hy))
        (norm_nonneg _) (by positivity)).trans_eq (sq _).symm)
  refine (sum_le_sum fun x hx => sum_le_sum fun y hy => ht x hx y hy).trans ?_
  simp only [sum_add_distrib]
  rw [sum_comm (f:=fun x y => f y x)]
  have h₃ := sum_le_card_nsmul _ _ _ hrow
  have h₅ := sum_le_card_nsmul _ _ _ hnear
  rw [card_range,nsmul_eq_mul] at h₃ h₅
  refine (add_le_add (add_le_add h₃ h₃) h₅).trans ?_
  rw [sizeCost,← hY]
  have h₆ : (s:ℝ)^2 ≤ (s:ℝ)^4 := pow_le_pow_right₀ hs₁ (by norm_num)
  calc
    _ = (N:ℝ)*((2*(Y+(1+p)^2))*(s:ℝ)^4 + (4*e+1)*(1+p)^2*(s:ℝ)^2) := by ring
    _ ≤ (N:ℝ)*((2*(Y+(1+p)^2))*(s:ℝ)^4 + (4*e+1)*(1+p)^2*(s:ℝ)^4) := by gcongr
    _ = _ := by ring

end Sweeps

end Kpz.ThermalTransport.FiniteRow.SpinMoment
