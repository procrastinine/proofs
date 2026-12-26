import Kpz.Hubbard.SpinPattern

/-!
# The relation of the spin Yangian on every interval of the Hubbard chain

The spins of the sites and all corrections are quadratic in the fermions, with a matrix on the positions. Hence the cubic part of the relation vanishes and only pairs of corrections
have to be tested. The pairs that cross every cut of an interval are a bond with a site of this bond, and two neighbouring bonds.
-/

noncomputable section
namespace Kpz.Hubbard
open Finset Matrix Kpz.Lax Kpz.ThermalState Kpz.Yangian.Corrected Kpz.Rows Kpz.ThermalTransport.FiniteRow.SpinMoment
open Axis Complex
open scoped Kronecker
attribute [local instance 100] LieRing.ofAssociativeRing

section Forms
variable {A : Type*} [Ring A] [Algebra ℂ A] (q x y z : Triple A)

/-- The part of the relation that is linear in the correction. -/
def linearForm : A := ⁅⁅x e,x f⁆,y h⁆+⁅⁅x e,y f⁆+⁅y e,x f⁆,x h⁆-4*((q f*y e-y f*q e)*q h)

/-- The part of the relation that is quadratic in the correction. -/
def squareForm : A := ⁅⁅y e,y f⁆,x h⁆+⁅⁅x e,y f⁆+⁅y e,x f⁆,y h⁆

theorem residual_line (c : ℂ) : Kpz.Yangian.Corrected.residual q (x+c•y) = Kpz.Yangian.Corrected.residual q x+c•linearForm q x y+(c*c)•squareForm x y+(c*c*c)•⁅⁅y e,y f⁆,y h⁆ := by
  simp only [Kpz.Yangian.Corrected.residual,linearForm,squareForm,Pi.add_apply,Pi.smul_apply,Ring.lie_def,add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,smul_smul]
  module

theorem mixed_smul (c c' : ℂ) : mixed x (c•y) (c'•z) = (c*c')•mixed x y z := by
  simp only [mixed,Pi.smul_apply,Ring.lie_def,add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,smul_add,smul_sub,smul_smul]
  module

omit [Algebra ℂ A] in
theorem mixed_symm : mixed x y z = mixed x z y := by
  simp only [mixed]
  rw [add_comm ⁅y e,z f⁆,add_right_comm]

end Forms

section Images
variable {n x : ℕ} (hx : x+2 ≤ n)

/-- The ordered pairs, the spin and the current on two sites as integer matrices. -/
def orderTable : Triple Pair
  | e => pe
  | f => pf
  | h => ph

def currentTable : Triple Pair := fun a => cur (flip a)
def leftTable : Triple Pair := fun a => left (spinTable a)
def rightTable : Triple Pair := fun a => right (spinTable a)

theorem order_twist : orderTable = twist leftTable rightTable := by
  have k (X Y : Site) : left X*right Y = X ⊗ₖ Y := by
    rw [left,right,← mul_kronecker_mul,one,Matrix.mul_one,Matrix.one_mul]
  funext a
  cases a
  · exact (congrArg₂ (·-·) (k weight raise) (k raise weight)).symm
  · exact (congrArg₂ (·-·) (k lower weight) (k weight lower)).symm
  · change 2•(raise ⊗ₖ lower-lower ⊗ₖ raise) = 2*(left raise*right lower-left lower*right raise)
    rw [k,k,two_nsmul,two_mul]

/-- The image of three integer matrices in a chain. -/
def image (T : Triple Pair) : Triple (Obs 4 n) := fun a => pairHom hx (T a)

theorem image_twist : image hx orderTable = twist (image hx leftTable) (image hx rightTable) := by
  rw [order_twist]
  funext a
  cases a <;> simp only [image,twist,map_sub,map_mul,map_ofNat]

theorem image_free : Kpz.Yangian.Corrected.residual (image hx leftTable+image hx rightTable) (image hx orderTable) = 0 := by
  have h := congrArg (pairHom hx) pair_free
  simp only [com,map_sub,map_mul,map_ofNat,map_zero,se,sf,sh,map_add] at h
  exact h

theorem image_linear : linearForm (image hx leftTable+image hx rightTable) (image hx orderTable) (image hx currentTable) = 0 := by
  have h := congrArg (pairHom hx) pair_linear
  simp only [linearPart,com,map_sub,map_mul,map_ofNat,map_zero,se,sf,sh,map_add] at h
  exact h

theorem image_square : squareForm (image hx orderTable) (image hx currentTable) = 0 := by
  have h := congrArg (pairHom hx) pair_square
  simp only [squarePart,com,map_sub,map_mul,map_zero,map_add] at h
  exact h

theorem image_cubic : ⁅⁅image hx currentTable e,image hx currentTable f⁆,image hx currentTable h⁆ = 0 := by
  have h := congrArg (pairHom hx) pair_cubic
  simp only [com,map_sub,map_mul,map_zero] at h
  exact h

theorem image_internal : ⁅image hx orderTable e,image hx currentTable f⁆+⁅image hx currentTable e,image hx orderTable f⁆ = 0 := by
  have h := congrArg (pairHom hx) pair_internal
  simp only [com,map_sub,map_mul,map_zero,map_add] at h
  exact h

theorem image_left : mixed (image hx orderTable) (image hx currentTable) (image hx leftTable) = 0 := by
  have h := congrArg (pairHom hx) pair_left
  simp only [mixedPart,com,map_sub,map_mul,map_zero,map_add] at h
  exact h

theorem image_right : mixed (image hx orderTable) (image hx currentTable) (image hx rightTable) = 0 := by
  have h := congrArg (pairHom hx) pair_right
  simp only [mixedPart,com,map_sub,map_mul,map_zero,map_add] at h
  exact h

/-- The relation on two sites with the current of the bond. -/
theorem image_bond (c : ℂ) : Kpz.Yangian.Corrected.residual (image hx leftTable+image hx rightTable) (image hx orderTable+c•image hx currentTable) = 0 := by
  rw [residual_line,image_free,image_linear,image_square,image_cubic]
  simp

theorem image_left_triple : image hx leftTable = (modes n).triple (single ⟨x,by omega⟩ ⟨x,by omega⟩ 1) := by
  funext a
  rw [triple_site,one_smul]
  exact pairHom_left hx _

theorem image_right_triple : image hx rightTable = (modes n).triple (single ⟨x+1,by omega⟩ ⟨x+1,by omega⟩ 1) := by
  funext a
  rw [triple_site,one_smul]
  exact pairHom_right hx _

theorem image_current (c : ℂ) : c•image hx currentTable = (modes n).triple (bondMatrix hx c) := funext fun a => (triple_bond hx c a).symm

end Images

section Chain
open Kpz.ThermalTransport.FiniteRow (Pattern)
open Kpz.ThermalTransport.FiniteRow.Pattern (spinAt)
variable (U κ : ℝ) (n : ℕ)

/-- The spins and the corrections of the Hubbard chain. -/
abbrev corrections : Kpz.Yangian.Corrected.Cartesian.Family (Option Unit × ℕ) (Obs 4 n) := ((spinPattern U).tagged κ).family n

/-- The matrix of a correction on the positions. -/
def coefficient : Option Unit × ℕ → Matrix (Fin n) (Fin n) ℂ
  | (none,x) => if h : x+1 ≤ n then single ⟨x,h⟩ ⟨x,h⟩ (-(2*I*κ)) else 0
  | (some _,x) => if h : x+2 ≤ n then bondMatrix h (2/U) else 0

variable {n} in
theorem chain_site {x : ℕ} (hx : x < n) : (corrections U κ n).encoded.site x = (modes n).triple (single ⟨x,hx⟩ ⟨x,hx⟩ 1) := by
  have h : spinAt spin n x = cartesian ((modes n).triple (single ⟨x,hx⟩ ⟨x,hx⟩ 1)) := by
    funext i
    rw [spinAt,dite_eq_left hx]
    refine (cartesian_map (locHom ⟨x,hx⟩) (fun a => cast (spinTable a)) i).trans (congrArg (cartesian · i) (funext fun a => ?_))
    rw [triple_site,one_smul]
    rfl
  change Cartesian.basis (spinAt spin n x) = _
  rw [h,basis_cartesian]

theorem double_cartesian {A : Type*} [Ring A] [Algebra ℂ A] (q : Triple A) : Cartesian.double (cartesian q) = (-(2*I))•q := by
  rw [Cartesian.double,Cartesian.level,basis_cartesian,← add_smul]
  congr 1
  ring

theorem chain_term (i : Option Unit × ℕ) : (corrections U κ n).encoded.term i = (modes n).triple (coefficient U κ n i) := by
  let P := (spinPattern U).tagged κ
  have h₀ : Cartesian.double (0 : Cartesian (Obs 4 n)) = 0 := Cartesian.doubleHom.map_zero
  change Cartesian.double (P.place n i) = _
  obtain ⟨c,x⟩ := i
  cases c with
  | none =>
    by_cases h : x+1 ≤ n
    · have hp : P.place n (none,x) = cartesian (fun a => (κ:ℂ)•loc ⟨x,h⟩ (cast (spinTable a))) := by
        funext i
        rw [P.place_fits (none,x) h]
        change padL 4 0 n x 1 ((κ:ℂ)•loc (0 : Fin 1) (spin i)) = _
        rw [map_smul,padL_loc h 0 (0 : Fin 1) ⟨x,h⟩ (by simp)]
        exact cartesian_map ((κ:ℂ)•locHom ⟨x,h⟩) (fun a => cast (spinTable a)) i
      rw [hp,double_cartesian,coefficient,dite_eq_left h]
      funext a
      rw [triple_site,Pi.smul_apply,smul_smul]
      congr 1
      ring
    · rw [show P.place n (none,x) = 0 from funext fun a => ite_eq_right h,h₀,coefficient,dite_eq_right h,Modes.triple_zero]
  | some c =>
    by_cases h : x+2 ≤ n
    · have hp : P.place n (some c,x) = cartesian (fun a => (I/U)•pairHom h (cur (flip a))) := by
        funext i
        rw [P.place_fits (some c,x) h]
        refine (cartesian_map (padL 4 0 n x 2) (fun a => (I/U)•base (cur (flip a))) i).trans (congrArg (cartesian · i) (funext fun a => ?_))
        exact map_smul _ _ _
      rw [hp,double_cartesian,coefficient,dite_eq_left h]
      funext a
      rw [triple_bond,Pi.smul_apply,smul_smul]
      congr 1
      linear_combination (-2/(U:ℂ))*I_mul_I
    · rw [show P.place n (some c,x) = 0 from funext fun a => ite_eq_right h,h₀,coefficient,dite_eq_right h,Modes.triple_zero]

/-- A multiple of the spin satisfies the relation on one site. -/
theorem residual_self {A : Type*} [Ring A] [Algebra ℂ A] {s : Triple A} (hs : Spin s) (c : ℂ) : Kpz.Yangian.Corrected.residual s (c•s) = 0 := by
  have h₁ : ⁅⁅(c•s) e,(c•s) f⁆,(c•s) h⁆ = 0 := by
    change ⁅⁅c•s e,c•s f⁆,c•s h⁆ = 0
    simp only [smul_commutator,comm_smul,hs.ef,hs.hh,smul_zero]
  rw [Kpz.Yangian.Corrected.residual,h₁]
  change 0-4*((s f*(c•s e)-(c•s f)*s e)*s h) = 0
  rw [mul_smul_comm,smul_mul_assoc,sub_self,zero_mul,mul_zero,sub_zero]

theorem residual_zero {A : Type*} [Ring A] (s : Triple A) : Kpz.Yangian.Corrected.residual s 0 = 0 := by
  simp [Kpz.Yangian.Corrected.residual]

section Sums
variable {A : Type*} [Ring A] (S : ℕ → Triple A) (a : ℕ)

theorem total_one : total S a (a+1) = S a := by rw [total,Nat.Ico_succ_singleton,sum_singleton]
theorem total_two : total S a (a+2) = S a+S (a+1) := by rw [total,sum_Ico_succ_top (by omega),Nat.Ico_succ_singleton,sum_singleton]
theorem total_three : total S a (a+3) = S a+S (a+1)+S (a+2) := by rw [total,sum_Ico_succ_top (by omega),← total,total_two]
theorem ordered_one : ordered S a (a+1) = 0 := by
  rw [ordered,Nat.Ico_succ_singleton,sum_singleton,total,Ico_self,sum_empty]
  funext i
  cases i <;> simp [twist]
theorem ordered_two : ordered S a (a+2) = twist (S a) (S (a+1)) := by rw [ordered,sum_Ico_succ_top (by omega),← ordered,ordered_one,zero_add,total_one]
theorem ordered_three : ordered S a (a+3) = twist (S a) (S (a+1))+twist (S a+S (a+1)) (S (a+2)) := by
  rw [ordered,sum_Ico_succ_top (by omega),← ordered,ordered_two,total_two]

end Sums

/-- The relation of the spin Yangian is valid on every interval of the Hubbard chain, with an arbitrary coefficient for each bond and for the spin of each site. -/
theorem chain_passes (c : Option Unit × ℕ → ℝ) {u : Finset (Option Unit × ℕ)} (hu : u ⊆ ((spinPattern U).tagged κ).inside n) :
    ((corrections U κ n).encoded.vary c).Passes 0 n u := by
  let C := (corrections U κ n).encoded.vary c
  let m := modes n
  have site {x : ℕ} (hx : x < n) : C.site x = m.triple (single ⟨x,hx⟩ ⟨x,hx⟩ 1) := chain_site U κ hx
  have term (i) : C.term i = m.triple ((c i:ℂ)•coefficient U κ n i) := by
    rw [Modes.triple_smul,← chain_term]
    exact (Complex.coe_smul (c i) _).symm
  have bond {x : ℕ} (hx : x+2 ≤ n) (z : Unit) : C.term (some z,x) = ((c (some z,x):ℂ)*(2/U))•image hx currentTable := by
    rw [term,Modes.triple_smul,coefficient,dite_eq_left hx,← image_current,smul_smul]
  have shift {x : ℕ} (hx : x < n) : C.term (none,x) = ((c (none,x):ℂ)*(-(2*I*κ)))•C.site x := by
    rw [term,site hx,coefficient,dite_eq_left (show x+1 ≤ n from hx),← Modes.triple_smul,smul_single,smul_single,smul_eq_mul,smul_eq_mul,mul_one]
  have pair {x : ℕ} (hx : x+2 ≤ n) : C.site x = image hx leftTable ∧ C.site (x+1) = image hx rightTable ∧ twist (C.site x) (C.site (x+1)) = image hx orderTable := by
    have h₁ := (site (by omega : x < n)).trans (image_left_triple hx).symm
    have h₂ := (site (by omega : x+1 < n)).trans (image_right_triple hx).symm
    exact ⟨h₁,h₂,by rw [h₁,h₂,image_twist]⟩
  have mix {x y : ℕ} (hx : x+2 ≤ n) (z : Unit) (hy : y = x ∨ y = x+1) : mixed (ordered C.site x (x+2)) (C.term (some z,x)) (C.term (none,y)) = 0 := by
    obtain ⟨p₁,p₂,p₃⟩ := pair hx
    rw [ordered_two,p₃,bond hx,shift (by omega : y < n),mixed_smul]
    rcases hy with rfl | rfl
    · rw [p₁,image_left,smul_zero]
    · rw [p₂,image_right,smul_zero]
  have bonds {x : ℕ} (hx : x+3 ≤ n) (z z' : Unit) : mixed (ordered C.site x (x+3)) (C.term (some z,x)) (C.term (some z',x+1)) = 0 := by
    obtain ⟨p₁,p₂,p₃⟩ := pair (by omega : x+2 ≤ n)
    obtain ⟨r₁,r₂,r₃⟩ := pair (by omega : x+1+2 ≤ n)
    have i₁ := image_internal (by omega : x+2 ≤ n)
    have i₂ := image_internal (by omega : x+1+2 ≤ n)
    rw [← p₃] at i₁
    rw [← r₃] at i₂
    have hb {A : Type} [Ring A] [Algebra ℂ A] {q y : Triple A} (c : ℂ) (hq : ⁅q e,y f⁆+⁅y e,q f⁆ = 0) : ⁅q e,(c•y) f⁆+⁅(c•y) e,q f⁆ = 0 := by
      change ⁅q e,c•y f⁆+⁅c•y e,q f⁆ = 0
      rw [comm_smul,smul_commutator,← smul_add,hq,smul_zero]
    have j₁ := hb ((c (some z,x):ℂ)*(2/U)) i₁
    have j₂ := hb ((c (some z',x+1):ℂ)*(2/U)) i₂
    rw [ordered_three,bond (by omega : x+2 ≤ n),bond (by omega : x+1+2 ≤ n)]
    rw [image_current] at j₁ j₂ ⊢
    rw [image_current]
    rw [site (by omega : x < n),site (by omega : x+1 < n)] at j₁
    rw [site (by omega : x+1 < n),site (by omega : x+1+1 < n)] at j₂
    rw [site (by omega : x < n),site (by omega : x+1 < n),site (by omega : x+2 < n)]
    exact m.mixed_bonds (p₀:=⟨x,by omega⟩) (p₁:=⟨x+1,by omega⟩) (p₂:=⟨x+2,by omega⟩) (by simp) (by simp) (by simp) _ _ _ _ j₁ j₂
  refine C.of_quadratic (Nat.zero_le n) (fun i hi => ⟨Nat.zero_le _,(Pattern.mem_inside _).mp (hu hi)⟩) (fun t _ => ?_) ?_ ?_
  · have h : ∑ i ∈ t, C.term i = m.triple (∑ i ∈ t, (c i:ℂ)•coefficient U κ n i) := by
      rw [Modes.triple_sum]
      exact sum_congr rfl fun i _ => term i
    rw [h]
    exact m.triple_cubic _
  · intro a b _ hab hbn t _ hin hcard hcov
    have cut {k : ℕ} (h₁ : a < k) (h₂ : k < b) : ∃ i ∈ t, C.lo i < k ∧ k < C.hi i := by
      obtain ⟨i,hi,hk⟩ := mem_biUnion.mp (hcov (mem_Ioo.mpr ⟨h₁,h₂⟩))
      exact ⟨i,hi,mem_Ioo.mp hk⟩
    change Kpz.Yangian.Corrected.residual (total C.site a b) (ordered C.site a b+∑ i ∈ t, C.term i) = 0
    rcases Nat.lt_or_ge 0 t.card with h | h
    · obtain ⟨⟨z,x⟩,rfl⟩ := card_eq_one.mp (le_antisymm hcard h)
      have hi := hin _ (mem_singleton_self _)
      rw [sum_singleton]
      cases z with
      | none =>
        change a ≤ x ∧ x+1 ≤ b at hi
        have hb : b = a+1 := by
          by_contra hh
          obtain ⟨i,hi',h₁,h₂⟩ := cut (k:=a+1) (by omega) (by omega)
          cases mem_singleton.mp hi'
          change x < a+1 at h₁
          change a+1 < x+1 at h₂
          omega
        obtain rfl : x = a := by omega
        subst hb
        rw [total_one,ordered_one,zero_add,shift (by omega : x < n)]
        exact residual_self (C.spin x) _
      | some z =>
        change a ≤ x ∧ x+2 ≤ b at hi
        have hx : x = a := by
          by_contra hh
          obtain ⟨i,hi',h₁,h₂⟩ := cut (k:=a+1) (by omega) (by omega)
          cases mem_singleton.mp hi'
          change x < a+1 at h₁
          omega
        subst hx
        have hb : b = x+2 := by
          by_contra hh
          obtain ⟨i,hi',h₁,h₂⟩ := cut (k:=x+2) (by omega) (by omega)
          cases mem_singleton.mp hi'
          change x+2 < x+2 at h₂
          omega
        subst hb
        obtain ⟨p₁,p₂,p₃⟩ := pair hbn
        rw [total_two,ordered_two,p₃,p₁,p₂,bond hbn]
        exact image_bond hbn _
    · obtain rfl : t = ∅ := card_eq_zero.mp (by omega)
      have hb : b ≤ a+1 := by
        by_contra hh
        obtain ⟨i,hi',_⟩ := cut (k:=a+1) (by omega) (by omega)
        exact notMem_empty i hi'
      have ho : ordered C.site a b = 0 := by
        rcases Nat.lt_or_ge a b with h' | h'
        · rw [show b = a+1 by omega,ordered_one]
        · rw [ordered,Ico_eq_empty (by omega),sum_empty]
      rw [sum_empty,ho,add_zero]
      exact residual_zero _
  · rintro a b _ hab hbn ⟨z,x⟩ _ ⟨z',y⟩ _ hne hi hj cut
    cases z with
    | none =>
      change a ≤ x ∧ x+1 ≤ b at hi
      cases z' with
      | none =>
        change a ≤ y ∧ y+1 ≤ b at hj
        exfalso
        have hxy : x ≠ y := fun hh => hne (by rw [hh])
        rcases cut (a+1) (by omega) (by omega) with h | h
        · change x < a+1 ∧ a+1 < x+1 at h
          omega
        · change y < a+1 ∧ a+1 < y+1 at h
          omega
      | some z' =>
        change a ≤ y ∧ y+2 ≤ b at hj
        have hc (k : ℕ) (h₁ : a < k) (h₂ : k < b) : k = y+1 := by
          rcases cut k h₁ h₂ with h | h
          · change x < k ∧ k < x+1 at h
            omega
          · change y < k ∧ k < y+2 at h
            omega
        have h₁ := hc (a+1) (by omega) (by omega)
        obtain rfl : y = a := by omega
        have hb : b = y+2 := by
          by_contra hh
          have := hc (y+2) (by omega) (by omega)
          omega
        subst hb
        rw [mixed_symm]
        exact mix hbn z' (by omega)
    | some z =>
      change a ≤ x ∧ x+2 ≤ b at hi
      cases z' with
      | none =>
        change a ≤ y ∧ y+1 ≤ b at hj
        have hc (k : ℕ) (h₁ : a < k) (h₂ : k < b) : k = x+1 := by
          rcases cut k h₁ h₂ with h | h
          · change x < k ∧ k < x+2 at h
            omega
          · change y < k ∧ k < y+1 at h
            omega
        have h₁ := hc (a+1) (by omega) (by omega)
        obtain rfl : x = a := by omega
        have hb : b = x+2 := by
          by_contra hh
          have := hc (x+2) (by omega) (by omega)
          omega
        subst hb
        exact mix hbn z (by omega)
      | some z' =>
        change a ≤ y ∧ y+2 ≤ b at hj
        have hxy : x ≠ y := fun hh => hne (by rw [hh])
        have hc (k : ℕ) (h₁ : a < k) (h₂ : k < b) : k = x+1 ∨ k = y+1 := by
          rcases cut k h₁ h₂ with h | h
          · change x < k ∧ k < x+2 at h
            omega
          · change y < k ∧ k < y+2 at h
            omega
        have h₁ := hc (a+1) (by omega) (by omega)
        have h₂ := hc (a+2) (by omega) (by omega)
        have hb : b = a+3 := by
          by_contra hh
          have := hc (a+3) (by omega) (by omega)
          omega
        subst hb
        rcases h₁ with h₁ | h₁
        · obtain rfl : x = a := by omega
          obtain rfl : y = x+1 := by omega
          exact bonds hbn z z'
        · obtain rfl : y = a := by omega
          obtain rfl : x = y+1 := by omega
          rw [mixed_symm]
          exact bonds hbn z' z

/-- The finite test for the corrected spin charge of the Hubbard chain. -/
theorem spin_passes : ((spinPattern U).tagged κ).Passes 2 := fun k _ _ hu _ _ c _ => ((corrections U κ k).test_iff 0 k _ c).mpr (chain_passes U κ k c hu)

end Chain
end Kpz.Hubbard
