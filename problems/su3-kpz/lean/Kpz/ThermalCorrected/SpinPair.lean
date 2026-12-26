import Kpz.ThermalCorrected.PairRow

/-!
# Pairs of transported spins

An operator on the first sites of a chain and a transported spin at a
later cut are paired through a string of connected cells. Summed over all
later cuts, the pairs are bounded by the sum of the responses.
-/

noncomputable section

open Finset Kpz.ThermalState.Block

namespace Kpz.ThermalTransport.FiniteRow

namespace Renewal

variable {m : ℕ} {L : Law} (R : Cluster.Rates L m)

/-- Terms for one later cut, for a string that begins at z. -/
def Cluster.Rates.stringPart (rep : ℕ → ℝ) (A B : ℝ) (e j z : ℕ) : ℝ :=
  ∑ l ∈ Cell.strings m (j-e-z), weight (Cell.prob L) l * R.q^l.length *
    (A*rep (j-(z+Cell.total l))) + B*Real.exp (-(R.c*(j-(z+e):ℕ)))

variable {rep : ℕ → ℝ} {A B T F : ℝ} {e i y z n : ℕ} {s : Finset ℕ}

lemma shifted_sum (hT : ∀ t : Finset ℕ, ∑ k ∈ t, rep k ≤ T) (z : ℕ) :
    ∑ j ∈ s, (if z ≤ j then rep (j-z) else 0) ≤ T := by
  classical
  rw [← sum_filter]
  have h : Set.InjOn (fun j => j-z) (s.filter (z ≤ ·)) := by
    intro a ha b hb hh
    have h₁ := (mem_filter.mp ha).2
    have h₂ := (mem_filter.mp hb).2
    dsimp only at hh
    omega
  rw [← sum_image (g:=fun j => j-z) (f:=rep) h]
  exact hT _

lemma exp_total (t : Finset ℕ) : ∑ k ∈ t, Real.exp (-(R.c*k)) ≤ R.tailMass := by
  refine le_trans (sum_le_sum fun k _ => ?_) (R.tail_summable.sum_le_tsum t fun k _ =>
    mul_nonneg (by positivity) (Real.exp_pos _).le)
  exact le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (Nat.cast_nonneg _))

section Sums
variable (h₀ : ∀ k, 0 ≤ rep k) (hT : ∀ t : Finset ℕ, ∑ k ∈ t, rep k ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
include h₀ hT hA hB

lemma stringPart_sum (z : ℕ) :
    ∑ j ∈ s, (if z+e ≤ j then R.stringPart rep A B e j z else 0) ≤
      A*R.stringMass*T + B*R.tailMass := by
  classical
  obtain ⟨U,hU⟩ : ∃ U, ∀ j ∈ s, j ≤ U := ⟨s.sup id,fun j hj => le_sup (f:=id) hj⟩
  have hT₀ : 0 ≤ T := by simpa using hT ∅
  have hw (l : List (Cell m)) : 0 ≤ weight (Cell.prob L) l * R.q^l.length :=
    mul_nonneg (weight_nonneg (fun i => (Cell.positive L i).le) l) (pow_nonneg R.pos.le _)
  have h₁ (j : ℕ) (hj : j ∈ s) : (if z+e ≤ j then R.stringPart rep A B e j z else 0) ≤
      ∑ l ∈ Cell.strings m U, weight (Cell.prob L) l * R.q^l.length *
        (A*(if z+Cell.total l ≤ j then rep (j-(z+Cell.total l)) else 0)) +
      B*(if z+e ≤ j then Real.exp (-(R.c*(j-(z+e):ℕ))) else 0) := by
    have hn (l : List (Cell m)) : 0 ≤ weight (Cell.prob L) l * R.q^l.length *
        (A*(if z+Cell.total l ≤ j then rep (j-(z+Cell.total l)) else 0)) := by
      refine mul_nonneg (hw l) (mul_nonneg hA ?_)
      split
      · exact h₀ _
      · exact le_rfl
    split
    · next hz =>
      rw [Cluster.Rates.stringPart]
      refine add_le_add ?_ le_rfl
      have hs : Cell.strings m (j-e-z) ⊆ Cell.strings m U := fun l hl => by
        have := hU j hj
        rw [Cell.mem_strings] at hl ⊢
        omega
      refine le_trans (le_of_eq (sum_congr rfl fun l hl => ?_))
        (sum_le_sum_of_subset_of_nonneg hs fun l _ _ => hn l)
      rw [Cell.mem_strings] at hl
      rw [ite_eq_left (by omega)]
    · rw [mul_zero,add_zero]
      exact sum_nonneg fun l _ => hn l
  refine (sum_le_sum h₁).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_comm]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left
    (shifted_sum (rep:=fun k => Real.exp (-(R.c*k))) (exp_total R) (z+e)) hB)
  have h₂ (l : List (Cell m)) (_ : l ∈ Cell.strings m U) :
      ∑ j ∈ s, weight (Cell.prob L) l * R.q^l.length *
        (A*(if z+Cell.total l ≤ j then rep (j-(z+Cell.total l)) else 0)) ≤
      weight (Cell.prob L) l * R.q^l.length * Real.exp (R.c*Cell.total l) * (A*T) := by
    rw [← mul_sum,← mul_sum]
    refine mul_le_mul ?_ (mul_le_mul_of_nonneg_left (shifted_sum hT _) hA) (mul_nonneg hA
      (sum_nonneg fun j _ => ?_)) (mul_nonneg (hw l) (Real.exp_pos _).le)
    · exact le_mul_of_one_le_right (hw l)
        (Real.one_le_exp (mul_nonneg R.tilt.le (Nat.cast_nonneg _)))
    · split
      · exact h₀ _
      · exact le_rfl
  refine (sum_le_sum h₂).trans ?_
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (R.string_sum _) (mul_nonneg hA hT₀)).trans_eq (by ring)

lemma crossing_sum (hy : y ≤ i) (hs : ∀ j ∈ s, i+e ≤ j) :
    ∑ j ∈ s, ∑ x ∈ crossing m i (j-e) y, Cell.prob L x *
        R.stringPart rep A B e j (y+Cell.size x) ≤
      R.cellMass*Real.exp (-(R.c*(i-y:ℕ)))*(A*R.stringMass*T + B*R.tailMass) := by
  classical
  obtain ⟨U,hU⟩ : ∃ U, ∀ j ∈ s, j ≤ U := ⟨s.sup id,fun j hj => le_sup (f:=id) hj⟩
  have hT₀ : 0 ≤ T := by simpa using hT ∅
  have hS := R.stringMass_nonneg
  have hM := R.tailMass_nonneg
  have hp (j z : ℕ) : 0 ≤ R.stringPart rep A B e j z :=
    add_nonneg (sum_nonneg fun l _ => mul_nonneg (mul_nonneg
      (weight_nonneg (fun i => (Cell.positive L i).le) l) (pow_nonneg R.pos.le _))
      (mul_nonneg hA (h₀ _))) (mul_nonneg hB (Real.exp_pos _).le)
  let c : Finset (Cell m) := (Cell.upTo m U).filter fun x => i < y+Cell.size x
  have h₁ (j : ℕ) (hj : j ∈ s) : ∑ x ∈ crossing m i (j-e) y, Cell.prob L x *
        R.stringPart rep A B e j (y+Cell.size x) ≤
      ∑ x ∈ c, Cell.prob L x *
        (if y+Cell.size x+e ≤ j then R.stringPart rep A B e j (y+Cell.size x) else 0) := by
    have hj₁ := hs j hj
    have hj₂ := hU j hj
    have hsub : crossing m i (j-e) y ⊆ c := fun x hx => by
      have hx' := (mem_crossing (by omega)).mp hx
      exact mem_filter.mpr ⟨Cell.mem_upTo.mpr (by omega),hx'.1⟩
    refine le_trans (le_of_eq (sum_congr rfl fun x hx => ?_))
      (sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => mul_nonneg (Cell.positive L x).le ?_)
    · have hx' := (mem_crossing (by omega)).mp hx
      rw [ite_eq_left (by omega)]
    · split
      · exact hp _ _
      · exact le_rfl
  refine (sum_le_sum h₁).trans ?_
  rw [sum_comm]
  have h₂ (x : Cell m) (_ : x ∈ c) : ∑ j ∈ s, Cell.prob L x *
        (if y+Cell.size x+e ≤ j then R.stringPart rep A B e j (y+Cell.size x) else 0) ≤
      Cell.prob L x*(A*R.stringMass*T + B*R.tailMass) := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (stringPart_sum R h₀ hT hA hB _) (Cell.positive L x).le
  refine (sum_le_sum h₂).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right (R.long_mass c fun x hx => ?_) (by positivity)
  have := (mem_filter.mp hx).2
  omega

lemma stringPart_mono {A' B' : ℝ} (hAA : A' ≤ A) (hBB : B' ≤ B) (j z : ℕ) :
    R.stringPart rep A' B' e j z ≤ R.stringPart rep A B e j z :=
  add_le_add (sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hAA (h₀ _)) (mul_nonneg (weight_nonneg
      (fun i => (Cell.positive L i).le) l) (pow_nonneg R.pos.le _)))
    (mul_le_mul_of_nonneg_right hBB (Real.exp_pos _).le)

/-- Constant for the pairs of an operator with all later cuts. -/
def Cluster.Rates.laterCost (A B T F : ℝ) : ℝ :=
  R.tailMass*(R.cellMass*(A*R.stringMass*T + B*R.tailMass) + R.excess*F*R.tailMass)

lemma later_sum (hF : 0 ≤ F) (hs : ∀ j ∈ s, i+e ≤ j) :
    ∑ j ∈ s, ∑ y ∈ range (i+1), (∑ x ∈ crossing m i (j-e) y, Cell.prob L x *
        R.stringPart rep A B e j (y+Cell.size x) +
      R.excess*F*Real.exp (-(R.c*(j-(y+e):ℕ)))) ≤ R.laterCost A B T F := by
  have hT₀ : 0 ≤ T := by simpa using hT ∅
  have hS := R.stringMass_nonneg
  have hM := R.tailMass_nonneg
  have hC := R.cellMass_nonneg
  have hE := R.excess_nonneg
  rw [sum_comm]
  have h (y : ℕ) (hy : y ∈ range (i+1)) : ∑ j ∈ s,
      (∑ x ∈ crossing m i (j-e) y, Cell.prob L x * R.stringPart rep A B e j (y+Cell.size x) +
        R.excess*F*Real.exp (-(R.c*(j-(y+e):ℕ)))) ≤
      (R.cellMass*(A*R.stringMass*T + B*R.tailMass) + R.excess*F*R.tailMass)*
        Real.exp (-(R.c*(i-y:ℕ))) := by
    have hy' := mem_range.mp hy
    rw [sum_add_distrib,← mul_sum,add_mul]
    refine add_le_add ((crossing_sum R h₀ hT hA hB (by omega) hs).trans_eq (by ring)) ?_
    rw [mul_assoc (R.excess*F)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h₁ (j : ℕ) (hj : j ∈ s) : Real.exp (-(R.c*(j-(y+e):ℕ))) =
        (if i+e ≤ j then Real.exp (-(R.c*(j-(i+e):ℕ))) else 0)*Real.exp (-(R.c*(i-y:ℕ))) := by
      have hj' := hs j hj
      rw [ite_eq_left hj',← Real.exp_add]
      congr 1
      have h₂ : ((j-(y+e):ℕ):ℝ) = ((j-(i+e):ℕ):ℝ)+((i-y:ℕ):ℝ) := by
        rw [← Nat.cast_add]
        congr 1
        omega
      rw [h₂]
      ring
    rw [sum_congr rfl h₁,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (shifted_sum (rep:=fun k => Real.exp (-(R.c*k))) (exp_total R) (i+e)) (Real.exp_pos _).le
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum,Cluster.Rates.laterCost,mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have h₃ : ∑ y ∈ range (i+1), Real.exp (-(R.c*(i-y:ℕ))) =
      ∑ y ∈ range (i+1), Real.exp (-(R.c*(y:ℕ))) :=
    sum_range_reflect (fun k => Real.exp (-(R.c*(k:ℕ)))) (i+1) ▸ sum_congr rfl fun y _ => by
      rw [show i+1-1-y = i-y by omega]
  rw [h₃]
  exact exp_total R _

end Sums

end Renewal

namespace SpinMoment

open Kpz.Yangian Kpz.Yangian.Corrected Kpz.Yangian.Corrected.Symmetric
open Kpz.Lax Kpz.LaxFamily Kpz.ThermalCurrent Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Cartesian Rotation
open Kpz.Yangian.Corrected.Window Kpz.Yangian.Corrected.CellWord
open Matrix hiding row
open scoped Kronecker Matrix.Norms.L2Operator
open Kpz.ThermalState.Block Renewal
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d n i j e s m z : ℕ} [NeZero d] {ε v w : ℝ} {S : Cartesian (One d)}
  {η : Bond d} {β : ℝ} {Θ : Scale (Block.Z η β)} {W : Steps (Joint (SymIdx 2 s) d n)}
  {F : Cartesian (Joint (SymIdx 2 s) d n)} {G : Joint (SymIdx 2 s) d n} {P : Obs d n}
  {Φ : AddMonoid.End (Joint (SymIdx 2 s) d n)} {rep : ℕ → ℝ}

namespace Strip
variable (H : Strip W S e ε) (hc : ∀ i, η.Conserves (S i)) (hs : 0 < s) (hF : Probe S j e F)
  (R : Cluster.Rates (law η β Θ) m) (hε : 0 ≤ ε) (hq : 2*ε ≤ R.q) (hm : e ≤ m+1) (hn : j ≤ n)
  (hv : 0 ≤ v) (hΦ' : ∀ Z, ‖Φ Z‖ ≤ v*‖Z‖)
  (hrep : ∀ a, a+e ≤ j → ‖answer η β Θ W j F a‖ ≤ rep (j-a))
include H hc hs hF hε hq hm hn hv hΦ' hrep

/-- The pair in a state with a cut at z. -/
lemma later_part (hz : e ≤ z) (hj : z+e ≤ j) (hG : Past z G) (hΦ : ∀ a, z ≤ a → Passes a Φ)
    (hP : Weighted 0 z w P) :
    ‖ntr (siteHom _ _ (P * free η β Θ n z (n-z)) * (G * Φ (seen W j F 0 2)))‖ ≤
      w*(‖G‖*v)*R.stringPart rep ‖axis (Symmetric.spin s) (Cfg d n)‖
        (2*ε*‖F 2‖*R.excess*R.stringMass) e j z := by
  have hw := hP.nonneg_mass
  have hΨ (a : ℕ) (ha : z ≤ a) : Passes a (after G Φ * turn (row W 0 z)⁻¹) :=
    ((Passes.left (hG.mono fun _ h => by omega)).mul (hΦ a ha)).mul
      (H.row_passes (Nat.zero_le _) ha)
  have hb (Z : Joint (SymIdx 2 s) d n) : ‖(after G Φ * turn (row W 0 z)⁻¹) Z‖ ≤ ‖G‖*v*‖Z‖ := by
    rw [after_apply]
    refine (after_norm hΦ' _).trans_eq ?_
    rw [turn_norm]
  have he : G * Φ (seen W j F 0 2) =
      (after G Φ * turn (row W 0 z)⁻¹) (turn (edge W e z) (seen W j F z 2)) := by
    rw [H.seen_step (F:=F) (j:=j) (a:=0) (b:=z) (by omega) hj 2,after_apply,after_mul]
  rw [he,H.expand_right Θ hc hs hF hm hz hj hn hP.right hΨ]
  have h₂ := H.open_right (F:=F) R hε hq hm hz hj hn hP (mul_nonneg (norm_nonneg G) hv) hb
  rw [Cluster.Rates.stringPart,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ (h₂.trans (le_of_eq ?_)))
  · rw [closedRight,mul_sum]
    refine norm_sum_le_of_le _ fun l hl => ?_
    have hl' := Cell.mem_strings.mp hl
    have hp : 0 ≤ Renewal.weight (Cell.prob (law η β Θ)) l :=
      weight_nonneg (fun i => (Cell.positive _ i).le) l
    have h₁ := H.linked_norm hε hz (cell_widths hm l) (show z+(l.map Cell.size).sum ≤ n by
      change z+Cell.total l ≤ n
      omega) (axis (Symmetric.spin s) _)
    rw [List.length_map] at h₁
    have h₃ := ((hP.mul (string_weighted (η:=η) (β:=β) (n:=n) (a:=z) (l:=l) (by omega))
      (Nat.zero_le _) (Nat.le_add_right _ _)).widen le_rfl (by omega : z+Cell.total l ≤ n)).joint
      ((after G Φ * turn (row W 0 z)⁻¹) (linked (rotate _) (cells W e z (l.map Cell.size))
        (axis (Symmetric.spin s) _)))
    rw [mul_one] at h₃
    have h₄ := hrep (z+Cell.total l) (by omega)
    rw [norm_smul,Real.norm_of_nonneg hp,norm_mul]
    have h₅ : (2*ε)^l.length ≤ R.q^l.length := pow_le_pow_left₀ (by positivity) hq _
    have h₆ : 0 ≤ rep (j-(z+Cell.total l)) := (norm_nonneg _).trans h₄
    calc
      _ ≤ Renewal.weight (Cell.prob (law η β Θ)) l * (rep (j-(z+Cell.total l)) *
          (w*(‖G‖*v*(R.q^l.length*‖axis (Symmetric.spin s) (Cfg d n)‖)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h₄ (h₃.trans (mul_le_mul_of_nonneg_left
          ((hb _).trans (mul_le_mul_of_nonneg_left (h₁.trans
            (mul_le_mul_of_nonneg_right h₅ (norm_nonneg _))) (by positivity))) hw))
          (norm_nonneg _) h₆) hp
      _ = _ := by ring
  · rw [show j-e-z = j-(z+e) by omega]
    ring

/-- One pair of an operator on the first i sites with a later cut. -/
theorem later_pair (he : e ≤ i) (hij : i+e < j) (hG : Past i G)
    (hΦ : ∀ a, i ≤ a → Passes a Φ) :
    ‖pairing Θ W j F G Φ‖ ≤ ‖G‖*v*((law η β Θ).c+(law η β Θ).K)*
      ∑ y ∈ range (i+1), (∑ x ∈ crossing m i (j-e) y, Cell.prob (law η β Θ) x *
        R.stringPart rep ‖axis (Symmetric.spin s) (Cfg d n)‖
          (2*ε*‖F 2‖*R.excess*R.stringMass) e j (y+Cell.size x) +
        R.excess*‖F 2‖*Real.exp (-(R.c*(j-(y+e):ℕ)))) := by
  classical
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hE := R.excess_nonneg
  have hM := R.stringMass_nonneg
  let q (X : Obs d n) := ntr (siteHom _ _ X * (G * Φ (seen W j F 0 2)))
  have hqa (X Y : Obs d n) : q (X+Y) = q X+q Y := by
    simp only [q,map_add,Matrix.add_mul,ntr_add]
  have hqs {ι : Type} (s : Finset ι) (f : ι → Obs d n) :
      q (∑ x ∈ s, f x) = ∑ x ∈ s, q (f x) := by
    simp only [q,map_sum,Finset.sum_mul,ntr_sum]
  have hqr (x : ℝ) (X : Obs d n) : q (x • X) = x • q X := by
    simp only [q,← Complex.coe_smul,map_smul,Matrix.smul_mul,ntr_smul,smul_eq_mul]
  have hdec := free_crossing (η:=η) (β:=β) (T:=Θ) (n:=n) (a:=0) (o:=i) (N:=j-e) m
    (Nat.zero_le _) (by omega) (by omega)
  simp only [Nat.sub_zero,Nat.Ico_zero_eq_range] at hdec
  change ‖q (free η β Θ n 0 n)‖ ≤ _
  rw [hdec,hqs,mul_sum]
  refine norm_sum_le_of_le _ fun y hy => ?_
  have hy' := mem_range.mp hy
  have hsel : Weighted 0 y (Cell.cutMass (law η β Θ) m y) (selected η β Θ m n 0 y) := by
    have h := selected_weighted (m:=m) (n:=n) (a:=0) (k:=y) η β Θ (by omega)
    rwa [Nat.zero_add] at h
  have hcut : Cell.cutMass (law η β Θ) m y ≤ (law η β Θ).c+(law η β Θ).K :=
    (Cell.cutMass_le _ m y).trans ((law η β Θ).upper y)
  have hcut₀ := hsel.nonneg_mass
  have hp (z : ℕ) : 0 ≤ R.stringPart rep ‖axis (Symmetric.spin s) (Cfg d n)‖
      (2*ε*‖F 2‖*R.excess*R.stringMass) e j z ∨ j < z+e := by
    by_cases h : z+e ≤ j
    · refine .inl (add_nonneg (sum_nonneg fun l hl => ?_) (by positivity))
      have hl' := Cell.mem_strings.mp hl
      exact mul_nonneg (mul_nonneg (weight_nonneg (fun i => (Cell.positive _ i).le) l)
        (pow_nonneg R.pos.le _)) (mul_nonneg (norm_nonneg _)
          ((norm_nonneg _).trans (hrep (z+Cell.total l) (by omega))))
    · exact .inr (by omega)
  rw [across,Matrix.mul_add,hqa,Finset.mul_sum,hqs,mul_add,mul_sum]
  refine (norm_add_le _ _).trans (add_le_add (norm_sum_le_of_le _ fun x hx => ?_) ?_)
  · have hx' := (mem_crossing (by omega)).mp hx
    have hpr := (Cell.positive (law η β Θ) x).le
    have hz := hG.mono (Q:=fun a => y+Cell.size x ≤ a.val) (fun _ h => by omega)
    have h := H.later_part (Θ:=Θ) (P:=selected η β Θ m n 0 y * cellAt η β n y x) (G:=G) (Φ:=Φ)
      hc hs hF R hε hq hm hn hv hΦ' hrep (z:=y+Cell.size x) (by omega) (by omega) hz
      (fun a ha => hΦ a (by omega))
      (hsel.mul (cellAt_weighted η β (x:=x) (by omega)) (Nat.zero_le _) (Nat.le_add_right _ _))
    rw [Matrix.mul_smul,hqr,norm_smul,Real.norm_of_nonneg hpr,← Matrix.mul_assoc]
    have h₁ := (hp (y+Cell.size x)).resolve_right (by omega)
    refine (mul_le_mul_of_nonneg_left h hpr).trans ?_
    rw [mul_one]
    calc
      _ ≤ Cell.prob (law η β Θ) x*(((law η β Θ).c+(law η β Θ).K)*(‖G‖*v)*
          R.stringPart rep ‖axis (Symmetric.spin s) (Cfg d n)‖
            (2*ε*‖F 2‖*R.excess*R.stringMass) e j (y+Cell.size x)) := by gcongr
      _ = _ := by ring
  · obtain ⟨u,hu,hB⟩ := beyond_weighted (n:=n) (a:=y) (k:=n-y) (e:=j-e-y) η β Θ R
      (by omega) (by omega)
    rw [show y+(n-y) = n by omega] at hB
    have hu₀ := hB.nonneg_mass
    refine (weighted_joint (hsel.mul hB (Nat.zero_le _) (by omega)) G _).trans ?_
    have h₁ : ‖Φ (seen W j F 0 2)‖ ≤ v*‖F 2‖ := (hΦ' _).trans_eq (by rw [seen_norm])
    rw [show j-e-y = j-(y+e) by omega] at hu
    calc
      _ ≤ ((law η β Θ).c+(law η β Θ).K)*(R.excess*Real.exp (-(R.c*(j-(y+e):ℕ))))*
          (‖G‖*(v*‖F 2‖)) := by gcongr
      _ = _ := by ring

end Strip

/-- The pairs of an operator on the first i sites with all later cuts. -/
theorem later_row
    {V : Steps (Joint (SymIdx 2 s) d n)} (H : Strip V S e ε) (hc : ∀ i, η.Conserves (S i))
    (hs : 0 < s) {D : ℕ → Cartesian (Joint (SymIdx 2 s) d n)} {t : Finset ℕ}
    (hF : ∀ j ∈ t, Probe S j e (D j)) (R : Cluster.Rates (law η β Θ) m) (hε : 0 ≤ ε)
    (hq : 2*ε ≤ R.q) (hm : e ≤ m+1) {T A : ℝ} (h₀ : ∀ k, 0 ≤ rep k)
    (hT : ∀ t : Finset ℕ, ∑ k ∈ t, rep k ≤ T) (he : e ≤ i) (ht : ∀ j ∈ t, i+e < j ∧ j ≤ n)
    (hrep : ∀ j ∈ t, ∀ a, a+e ≤ j → ‖answer η β Θ V j (D j) a‖ ≤ rep (j-a))
    (hv : 0 ≤ v) (hΦ' : ∀ Z, ‖Φ Z‖ ≤ v*‖Z‖) (hG : Past i G) (hΦ : ∀ a, i ≤ a → Passes a Φ)
    (hA : ‖axis (Symmetric.spin s) (Cfg d n)‖ ≤ A) (hD : ∀ j ∈ t, ‖D j 2‖ ≤ A) {f : ℝ} (hf₀ : 0 ≤ f)
    (hf : ∀ j ∈ t, 2*ε*‖D j 2‖ ≤ f) :
    ∑ j ∈ t, ‖pairing Θ V j (D j) G Φ‖ ≤ ‖G‖*v*((law η β Θ).c+(law η β Θ).K)*
      R.laterCost A (f*R.excess*R.stringMass) T A := by
  have hc₀ := add_nonneg (law η β Θ).cpos.le (law η β Θ).bound
  have hE := R.excess_nonneg
  have hS := R.stringMass_nonneg
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans hA
  have hB₀ : 0 ≤ f*R.excess*R.stringMass := by positivity
  refine le_trans (sum_le_sum fun j hj => ?_) (le_trans (le_of_eq (mul_sum _ _ _).symm)
    (mul_le_mul_of_nonneg_left (later_sum R (s:=t) (e:=e) (i:=i) h₀ hT hA₀ hB₀ hA₀
      fun j hj => (ht j hj).1.le) (by positivity)))
  obtain ⟨h₁,h₂⟩ := ht j hj
  refine (H.later_pair (Θ:=Θ) hc hs (hF j hj) R hε hq hm h₂ hv hΦ' (hrep j hj) he h₁ hG hΦ).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => add_le_add (sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (stringPart_mono R h₀ hT hA₀ hB₀ hA ?_ _ _)
        (Cell.positive _ x).le) ?_) (by positivity))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf j hj) hE) hS
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hD j hj) hE) (Real.exp_pos _).le

end SpinMoment

end Kpz.ThermalTransport.FiniteRow
