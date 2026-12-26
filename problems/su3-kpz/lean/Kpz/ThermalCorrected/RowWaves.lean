import Kpz.ThermalCorrected.MarkTotal

/-!
# Waves of one row

The spin transported by a row is a plane wave of operators that are local
at one cut each. The spin current has mean zero in every free interval.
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
open Kpz.ThermalState.Block
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n i j c e s N z : ℕ} [NeZero d] {ε : ℝ} {S : Cartesian (One d)}
  {η : Bond d} {β k : ℝ} {Θ : Scale (Block.Z η β)} {q : One d}

/-- A bond observable with zero mean in every free interval. -/
def Silent (η : Bond d) (β : ℝ) (M : Obs d 2) : Prop :=
  ∀ ⦃l i : ℕ⦄, i+2 ≤ l+1 → gibbs (η.HZ 0 (l+1)) β (padL d 0 (l+1) i 2 M) = 0

lemma current_free (hc : η.Conserves q) (β : ℝ) : Silent η β (η.jcur2 q) := by
  intro l i hi
  have h := current_bond (n:=l) hc (⟨i,by omega⟩ : Fin l)
  rw [← h,Kpz.ThermalState.current,gibbs_neg,
    gibbs_spinDeriv (η.HZ 0 (l+1)) (η.HZ 0 (l+1)) _ β (Commute.refl _),neg_zero]

theorem Silent.trace {M : Obs d 2} (hc : Silent η β M) (hz : z ≤ i) (hi : i+2 ≤ n) :
    ntr (Renewal.free η β Θ n z (n-z) * padL d 0 n i 2 M) = 0 := by
  obtain ⟨l,hl⟩ : ∃ l, n-z = l+1 := ⟨n-z-1,by omega⟩
  have hf : Renewal.free η β Θ n z (n-z) =
      padL d 0 n z (l+1) (Renewal.free η β Θ (l+1) 0 (l+1)) := by
    have h := free_shift (η:=η) (β:=β) (Θ:=Θ) (n:=n) (o:=z) (k:=l+1) (a:=0) (l:=l+1)
      (by omega) (by omega)
    rw [hl]
    exact h.symm
  have hp : padL d 0 n i 2 M =
      padL d 0 n z (l+1) (padL d 0 (l+1) (i-z) 2 M) := by
    rw [pad_nested (by omega) (by omega),show z+(i-z) = i by omega]
  rw [hf,hp,← padL_mul (by omega),ntr_pad (by omega)]
  have h₁ := hc (show i-z+2 ≤ l+1 by omega)
  have h₂ := normalizer_gibbs (η.HZ_conjTranspose 0 (l+1)) (β:=β)
    (A:=padL d 0 (l+1) (i-z) 2 M)
  rw [free_state,← Complex.coe_smul,Matrix.smul_mul,ntr_smul,← h₂,h₁,mul_zero,mul_zero]

/-- The spin current has mean zero in a free interval. -/
theorem current_silent (hc : η.Conserves q) (hz : z ≤ i) (hi : i+2 ≤ n) :
    ntr (Renewal.free η β Θ n z (n-z) * padL d 0 n i 2 (η.jcur2 q)) = 0 :=
  Silent.trace (current_free hc β) hz hi

section Star
variable {V : Steps (Joint (SymIdx 2 s) d n)}

omit [NeZero d] in
lemma turn_star (U : unitary (Joint (SymIdx 2 s) d n)) (Z : Joint (SymIdx 2 s) d n) :
    (turn U Z)ᴴ = turn U Zᴴ := by
  change ((U : Joint (SymIdx 2 s) d n) * Z * star (U : Joint (SymIdx 2 s) d n))ᴴ =
    (U : Joint (SymIdx 2 s) d n) * Zᴴ * star (U : Joint (SymIdx 2 s) d n)
  rw [conjTranspose_mul,conjTranspose_mul,star_eq_conjTranspose,conjTranspose_conjTranspose,mul_assoc]

omit [NeZero d] in
lemma cut_star (U E : unitary (Joint (SymIdx 2 s) d n)) {X Y : Joint (SymIdx 2 s) d n}
    (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    (turn U (X + (Y - turn E Y)))ᴴ = turn U (X + (Y - turn E Y)) := by
  rw [turn_star,conjTranspose_add,conjTranspose_sub,turn_star,hX,hY]

/-- The transported spins are hermitian. -/
lemma spinCut_star (hS : ∀ i, (S i)ᴴ = S i) (e j : ℕ) : (spinCut V S e j)ᴴ = spinCut V S e j := by
  have h₁ : (siteHom (SymIdx 2 s) (Cfg d n) (SpinMoment.spinOn S n (j-e) j 2))ᴴ =
      siteHom (SymIdx 2 s) (Cfg d n) (SpinMoment.spinOn S n (j-e) j 2) := by
    rw [conjTranspose_siteHom,SpinMoment.spinOn,conjTranspose_sum]
    refine congrArg _ (sum_congr rfl fun x _ => ?_)
    split
    · rw [conjTranspose_loc,hS]
    · exact conjTranspose_zero
  have h₂ : (auxHom (SymIdx 2 s) (Cfg d n) (Symmetric.spin s 2))ᴴ =
      auxHom (SymIdx 2 s) (Cfg d n) (Symmetric.spin s 2) := by
    rw [conjTranspose_auxHom,Symmetric.spin_hermitian]
  exact cut_star _ _ h₂ h₁

/-- The spin transported by the row is a wave of single cuts. -/
theorem Strip.carried_wave (H : Strip V S e ε) {q : ℕ → Joint (SymIdx 2 s) d n} (hc : e ≤ c)
    (hN : c+N+e ≤ n)
    (hq : ∀ a < N, q a = siteHom (SymIdx 2 s) (Cfg d n) (SpinMoment.spinOn S n 0 (c+a) 2)) :
    carried (row V 0 n)
      (plane k N fun a => auxHom (SymIdx 2 s) (Cfg d n) (Symmetric.spin s 2) + q a)
      (plane k N q) = plane k N fun a => spinCut V S e (c+a) := by
  have hl (A : ℕ → Joint (SymIdx 2 s) d n) (U : unitary (Joint (SymIdx 2 s) d n)) :
      conjugate U (plane k N A) = plane k N fun a => conjugate U (A a) := by
    rw [conjugate,plane,plane,Finset.mul_sum,Finset.sum_mul]
    exact sum_congr rfl fun a _ => by rw [conjugate,mul_smul_comm,smul_mul_assoc]
  rw [carried,hl,plane,plane,plane,← sum_sub_distrib]
  refine sum_congr rfl fun a ha => ?_
  have ha' := mem_range.mp ha
  rw [← H.carried_cut (j:=c+a) (by omega) (by omega),carried,← smul_sub,hq a ha']

end Star

/-- The charge waves of a row in terms of the spins before a cut. -/
lemma leftWave_spin (S : Cartesian (One d)) (x : Fin n) :
    leftWave (S 2) x = SpinMoment.spinOn S (n+1) 0 (x.val+1) 2 := by
  have h := spinOn_pad (S:=S) (n:=n+1) (a:=0) (k:=x.val+1) (by omega) 2
  rw [Nat.zero_add] at h
  rw [h,leftWave]

section Size
open FiniteRow.Renewal
open Kpz.ThermalTransport.Weighted (symPair)
variable {a m w : ℕ} {J g T κ : ℝ} {W : ∀ n, Steps (Joint (SymIdx 2 s) d n)} {H₀ G : Joint (SymIdx 2 s) d n} {t : ℂ}

/-- The size of a wave of transported spins has the order of the square of the register spin. -/
theorem Sweeps.wave_size (H : Sweeps W S e (J/s)) (hJ : 0 ≤ J) (hη : Isotropic η S) (R : Cluster.Rates (law η β Θ) m) (hR : R.Scales w e s) (hq : 2*(J/s) ≤ R.q)
    (hm : e ≤ m+1) (E : EndState S Θ H₀ G t κ T g) {v : ℝ} (ha : 2*s ≤ a) (hN : a+N+s ≤ n) (hN' : N*κ*(s:ℝ)^2 ≤ 1) (hv : 0 < v)
    (hf : Summable fun c => ‖flow Θ W e m c‖) (hf' : ∑' c, ‖flow Θ W e m c‖ ≤ 1-(v*(s:ℝ)^2)⁻¹) (k : ℝ) :
    (symPair H₀ β (plane k N fun y => spinCut (W n) S e (a+y)) (plane k N fun y => spinCut (W n) S e (a+y))).re ≤
      N*(sizeCost R e (probeCost J ‖S 2‖ e) ‖S 2‖ v T g*(s:ℝ)^4) := by
  refine (Complex.re_le_norm _).trans ?_
  rw [wave_pairs fun y => spinCut_star hη.herm _ _]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => (norm_sum_le _ _).trans_eq
    (sum_congr rfl fun y _ => ?_)).trans (H.size_sum (Θ:=Θ) hJ hη.conserves R hR hq hm E ha hN hN' hv hf hf'))
  rw [norm_mul,norm_ph,one_mul]

end Size

end Kpz.ThermalTransport.FiniteRow.SpinMoment
