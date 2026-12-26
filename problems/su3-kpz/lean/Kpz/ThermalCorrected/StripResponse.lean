import Kpz.ThermalCorrected.StripTail

/-!
# Renewal equation for the response of a sweep

The first group of connected cells multiplies the response by its transfer
and moves the starting cut to its right end. Summing over the first group
gives a renewal equation for the response. Its source is exponentially small
in the distance to the measured operator, uniformly in the register spin.
-/

noncomputable section

open Finset

namespace Kpz.ThermalTransport.FiniteRow.Renewal.Cluster

variable {m N : ℕ} {E : Type*} [AddCommMonoid E]

lemma size_eq (w : Cluster m) : size w = Cell.size w.1 + Cell.total w.2 := by
  simp [size,chain,Cell.total,duration]

/-- Groups of connected cells with at most N sites. -/
def upTo (m N : ℕ) : Finset (Cluster m) :=
  (Cell.upTo m N ×ˢ Cell.strings m N).filter fun w => size w ≤ N

@[simp] lemma mem_upTo {w : Cluster m} : w ∈ upTo m N ↔ size w ≤ N := by
  rw [upTo,mem_filter,mem_product,Cell.mem_upTo,Cell.mem_strings,size_eq]
  omega

theorem sum_upTo (f : Cluster m → E) :
    ∑ w ∈ upTo m N, f w =
      ∑ x ∈ Cell.upTo m N, ∑ l ∈ Cell.strings m (N-Cell.size x), f (x,l) := by
  rw [Finset.sum_sigma']
  symm
  refine sum_nbij (fun z => (z.1,z.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hz
    rw [Cell.mem_upTo] at h₁
    rw [Cell.mem_strings] at h₂
    rw [mem_upTo,size_eq]
    dsimp only
    omega
  · rintro ⟨x,l⟩ _ ⟨x',l'⟩ _ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  · rintro ⟨x,l⟩ hw
    rw [mem_coe,mem_upTo,size_eq] at hw
    dsimp only at hw
    exact ⟨⟨x,l⟩,mem_coe.mpr (mem_sigma.mpr ⟨Cell.mem_upTo.mpr (by dsimp only; omega),
      Cell.mem_strings.mpr (by dsimp only; omega)⟩),rfl⟩

end Kpz.ThermalTransport.FiniteRow.Renewal.Cluster

namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n a b j k l e s m z : ℕ} [NeZero d] {ε : ℝ} {S : Cartesian (One d)}
  {W : Steps (Joint (SymIdx 2 s) d n)} {F : Cartesian (Joint (SymIdx 2 s) d n)}
  {η : Bond d} {β : ℝ} (Θ : Scale (Z η β))

/-- The matrix that reads off the coefficient of the register spin. -/
def reading (s : ℕ) : Mat (SymIdx 2 s) := (((s:ℂ)*(s+2)/12)⁻¹) • spin s 2

lemma reading_norm (hs : 0 < s) : ‖reading s‖ ≤ 6/s := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have h : ((s:ℂ)*(s+2)/12)⁻¹ = (((s:ℝ)*(s+2)/12)⁻¹:ℝ) := by push_cast; rfl
  rw [reading,norm_smul,h,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (Pair.norm_spin s 2) (by positivity)).trans ?_
  rw [inv_mul_eq_div,div_div_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma scalar_reading (P : Obs d n) (X : Joint (SymIdx 2 s) d n) :
    SpinMoment.scalar P s X = ntr (siteHom _ _ P * (auxHom _ _ (reading s) * X)) := by
  have h : ntr (siteHom _ _ P * (auxHom _ _ (reading s) * X)) =
      ntr (contract P (auxHom _ _ (reading s) * X)) := by
    rw [contract_eq,Kpz.ThermalVertex.trace_right]
  rw [h,contract_left,reading,Matrix.smul_mul,ntr_smul]
  rfl

lemma after_apply {A : Type*} [AddCommMonoid A] (f g : AddMonoid.End A) (x : A) :
    (f*g) x = f (g x) := rfl

/-- Left multiplication by the reading matrix. -/
def readout (s d n : ℕ) : AddMonoid.End (Joint (SymIdx 2 s) d n) :=
  AddMonoidHom.mulLeft (auxHom _ _ (reading s))

lemma readout_apply (X : Joint (SymIdx 2 s) d n) :
    readout s d n X = auxHom _ _ (reading s) * X := rfl

/-- The transfer of a group of connected cells beginning at a. -/
def passage (η : Bond d) (β : ℝ) (W : Steps (Joint (SymIdx 2 s) d n)) (e a : ℕ)
    (w : Cluster m) : ℂ :=
  SpinMoment.scalar (stringAt η β n a (w.1::w.2)) s
    (CellWord.component W e a (a+Cell.size w.1) (w.2.map Cell.size) (axis (spin s) _))

/-- The source of the renewal equation. -/
def source (W : Steps (Joint (SymIdx 2 s) d n)) (j e m : ℕ)
    (F : Cartesian (Joint (SymIdx 2 s) d n)) (a : ℕ) : ℂ :=
  ∑ x ∈ Cell.upTo m (j-e-a), Cell.prob (law η β Θ) x •
    openRight Θ W j e m F (cellAt η β n a x)
      (readout s d n * turn (row W a (a+Cell.size x))⁻¹)
      (a+Cell.size x) +
  ntr (siteHom _ _ (beyond η β Θ m n a (n-a) (j-e-a)) *
    (auxHom _ _ (reading s) * seen W j F a 2))

namespace Strip
variable (H : Strip W S e ε)
include H

/-- The expansion after the first cell. -/
lemma first_group (hc : ∀ i, η.Conserves (S i)) (hs : 0 < s) (hF : Probe S j e F)
    (hm : e ≤ m+1) (hj : j ≤ n) {x : Cell m} (h₁ : a + Cell.size x + e ≤ j) :
    ntr (siteHom _ _ (cellAt η β n a x * free η β Θ n (a+Cell.size x) (n-(a+Cell.size x))) *
        readout s d n (seen W j F a 2)) =
      ∑ l ∈ Cell.strings m (j-e-(a+Cell.size x)), weight (Cell.prob (law η β Θ)) l •
        (passage η β W e a (x,l) * answer η β Θ W j F (a+Cluster.size (x,l))) +
      openRight Θ W j e m F (cellAt η β n a x)
        (readout s d n * turn (row W a (a+Cell.size x))⁻¹) (a+Cell.size x) := by
  have h₂ := Cell.lower x
  have h := H.expand_right Θ (z:=a+Cell.size x) hc hs hF hm (by omega) (by omega) hj
    (P:=cellAt η β n a x) (Λ:=readout s d n * turn (row W a (a+Cell.size x))⁻¹)
    (cellAt_weighted η β (by omega)).right
    (fun b hb => Passes.mul (Passes.left (Misses.aux _)) (H.row_passes (by omega) hb))
  have hh := H.seen_step (F:=F) (j:=j) (a:=a) (b:=a+Cell.size x) (by omega) (by omega) 2
  rw [after_apply] at h
  rw [hh,h,closedRight]
  refine congrArg₂ (· + ·) (sum_congr rfl fun l _ => ?_) rfl
  rw [passage,scalar_reading,Cluster.size_eq,← Nat.add_assoc,mul_comm (answer _ _ _ _ _ _ _),
    CellWord.component,after_apply,after_apply,readout_apply]
  rfl

theorem renewal (hc : ∀ i, η.Conserves (S i)) (hs : 0 < s) (hF : Probe S j e F)
    (hm : e ≤ m+1) (ha : a+e ≤ j) (hj : j ≤ n) :
    answer η β Θ W j F a =
      ∑ w ∈ Cluster.upTo m (j-e-a), Cluster.mass (law η β Θ) w •
        (passage η β W e a w * answer η β Θ W j F (a+Cluster.size w)) +
      source Θ W j e m F a := by
  have h₀ := free_expose (n:=n) (a:=a) (k:=n-a) (e:=j-e-a) η β Θ m (by omega) (by omega)
  rw [answer,scalar_reading,h₀,map_add,
    Matrix.add_mul,ntr_add,map_sum,Finset.sum_mul,ntr_sum,source,← add_assoc,
    Cluster.sum_upTo,← sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_congr rfl fun x hx => ?_) rfl
  have h₁ := Cell.mem_upTo.mp hx
  have hx' := H.first_group (Θ:=Θ) (a:=a) (x:=x) hc hs hF hm hj (by omega)
  rw [readout_apply] at hx'
  rw [← Complex.coe_smul,map_smul,Matrix.smul_mul,ntr_smul,
    show n-a-Cell.size x = n-(a+Cell.size x) by omega,hx',
    show j-e-(a+Cell.size x) = j-e-a-Cell.size x by omega,mul_add,Finset.mul_sum,
    Complex.real_smul]
  refine congrArg₂ (· + ·) (sum_congr rfl fun l _ => ?_) rfl
  rw [Cluster.mass,Cluster.chain,Complex.real_smul,Complex.real_smul,← mul_assoc,
    ← Complex.ofReal_mul]
  simp only [Renewal.weight,List.map_cons,List.prod_cons]

theorem source_bound (R : Cluster.Rates (law η β Θ) m) (hε : 0 ≤ ε) (hq : 2*ε ≤ R.q)
    (hs : 0 < s) (hm : e ≤ m+1) (ha : a+e ≤ j) (hj : j ≤ n) :
    ‖source Θ W j e m F a‖ ≤ 6/s*‖F 2‖*R.excess*(1+R.stringMass*R.cellMass) *
      Real.exp (-(R.c*(j-e-a:ℕ))) := by
  have hE := R.excess_nonneg
  have hM := R.stringMass_nonneg
  have hC := R.cellMass_nonneg
  have hr := reading_norm hs
  have hE' : ‖auxHom (SymIdx 2 s) (Cfg d n) (reading s)‖ ≤ 6/s := (Pair.norm_aux _).trans hr
  have h₁ : ‖∑ x ∈ Cell.upTo m (j-e-a), Cell.prob (law η β Θ) x •
      openRight Θ W j e m F (cellAt η β n a x)
        (readout s d n * turn (row W a (a+Cell.size x))⁻¹)
        (a+Cell.size x)‖ ≤
      6/s*‖F 2‖*R.excess*(R.stringMass*R.cellMass)*Real.exp (-(R.c*(j-e-a:ℕ))) := by
    refine (norm_sum_le _ _).trans ?_
    have hx : ∀ x ∈ Cell.upTo m (j-e-a), ‖Cell.prob (law η β Θ) x •
        openRight Θ W j e m F (cellAt η β n a x)
          (readout s d n * turn (row W a (a+Cell.size x))⁻¹)
          (a+Cell.size x)‖ ≤
        6/s*‖F 2‖*R.excess*R.stringMass*Real.exp (-(R.c*(j-e-a:ℕ))) *
          (Cell.prob (law η β Θ) x * Real.exp (R.c*Cell.size x)) := by
      intro x hx
      have h₁ := Cell.mem_upTo.mp hx
      have h₂ := Cell.lower x
      have hp := (Cell.positive (law η β Θ) x).le
      have h := H.open_right R hε hq hm (z:=a+Cell.size x) (by omega) (by omega) hj (F:=F)
        ((cellAt_weighted η β (n:=n) (a:=a) (x:=x) (by omega)).widen
          (Nat.zero_le a) le_rfl) (v:=6/s) (by positivity)
        (Λ:=readout s d n * turn (row W a (a+Cell.size x))⁻¹)
        (fun Z => (norm_mul_le _ _).trans (by
          have hz := turn_norm (row W a (a+Cell.size x))⁻¹ Z
          exact mul_le_mul hE' hz.le (norm_nonneg _) (by positivity)))
      have he : Real.exp (-(R.c*(j-e-(a+Cell.size x):ℕ))) =
          Real.exp (-(R.c*(j-e-a:ℕ))) * Real.exp (R.c*Cell.size x) := by
        rw [← Real.exp_add,show j-e-(a+Cell.size x) = j-e-a-Cell.size x by omega,
          Nat.cast_sub h₁]
        congr 1
        ring
      rw [norm_smul,Real.norm_of_nonneg hp]
      refine (mul_le_mul_of_nonneg_left h hp).trans ?_
      rw [he]
      have hq' : 2*ε ≤ 1 := hq.trans R.small.le
      calc
        _ = 2*ε*(6/s*‖F 2‖*R.excess*R.stringMass*Real.exp (-(R.c*(j-e-a:ℕ))) *
          (Cell.prob (law η β Θ) x * Real.exp (R.c*Cell.size x))) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hq'
    refine (sum_le_sum hx).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (R.cell_exp.sum_le_tsum _ fun x _ =>
      mul_nonneg (Cell.positive _ x).le (Real.exp_pos _).le) (by positivity)).trans_eq ?_
    change _ * R.cellMass = _
    ring
  have h₂ : ‖ntr (siteHom _ _ (beyond η β Θ m n a (n-a) (j-e-a)) *
      (auxHom _ _ (reading s) * seen W j F a 2))‖ ≤
      6/s*‖F 2‖*R.excess*Real.exp (-(R.c*(j-e-a:ℕ))) := by
    obtain ⟨u,hu,hB⟩ := beyond_weighted (n:=n) (a:=a) (k:=n-a) (e:=j-e-a) η β Θ R
      (by omega) (by omega)
    rw [show a+(n-a) = n by omega] at hB
    have hb := hB.joint (auxHom _ _ (reading s) * seen W j F a 2)
    refine hb.trans ?_
    have hz : ‖auxHom (SymIdx 2 s) (Cfg d n) (reading s) * seen W j F a 2‖ ≤ 6/s*‖F 2‖ :=
      (norm_mul_le _ _).trans (mul_le_mul hE' (seen_norm a 2).le (norm_nonneg _) (by positivity))
    refine (mul_le_mul hu hz (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

end Strip

end Kpz.ThermalTransport.FiniteRow.SpinMoment
