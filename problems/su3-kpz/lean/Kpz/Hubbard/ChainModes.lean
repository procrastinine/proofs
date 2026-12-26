import Kpz.Hubbard.Quadratic
import Kpz.Hubbard.SiteTable
import Kpz.ThermalCorrected.ChainPattern

/-!
# Fermions on a chain

The annihilation operator at a site is the matrix on that site with the parities of all sites to its left. These operators satisfy the canonical anticommutation relations. In the product
of a creation operator and an annihilation operator at neighbouring sites only the parity of the left one of the two sites remains, so a hop is a matrix on the two sites.
-/

noncomputable section
namespace Kpz.Hubbard
open Finset Matrix Kpz.Lax Kpz.Yangian Kpz.ThermalState

/-- An integer matrix on a site as a complex matrix. -/
def cast : Site →+* One 4 := (Int.castRingHom ℂ).mapMatrix

theorem cast_transpose (X : Site) : cast Xᵀ = (cast X)ᴴ := by
  ext i j
  change ((X j i : ℤ):ℂ) = star ((X j i : ℤ):ℂ)
  exact (map_intCast (starRingEnd ℂ) _).symm

variable {n : ℕ}

/-- The parity at a position. It is one outside the chain. -/
def parityAt (n x : ℕ) : Obs 4 n := if h : x < n then loc ⟨x,h⟩ (cast parity) else 1

/-- The product of the parities at the positions below `x`. -/
def string (n : ℕ) : ℕ → Obs 4 n
  | 0 => 1
  | x+1 => string n x*parityAt n x

theorem parity_sq : parity*parity = 1 := by decide

theorem parityAt_sq (x : ℕ) : parityAt n x*parityAt n x = 1 := by
  unfold parityAt
  split
  · rw [loc_mul_loc,← map_mul,parity_sq,map_one,loc_one]
  · exact one_mul 1

theorem parityAt_comm {x : ℕ} {y : Fin n} (h : x ≠ y) (q : One 4) : Commute (parityAt n x) (loc y q) := by
  unfold parityAt
  split
  · exact loc_comm (fun hh => h (congrArg Fin.val hh)) _ _
  · exact Commute.one_left _

theorem string_right {x : ℕ} {y : Fin n} (h : x ≤ y) (q : One 4) : Commute (string n x) (loc y q) := by
  induction x with
  | zero => exact Commute.one_left _
  | succ x ih => exact (ih (by omega)).mul_left (parityAt_comm (by omega) q)

theorem string_parity (x y : ℕ) : Commute (string n x) (parityAt n y) := by
  induction x with
  | zero => exact Commute.one_left _
  | succ x ih =>
    refine ih.mul_left ?_
    by_cases h : x = y
    · rw [h]
      exact Commute.refl _
    · unfold parityAt
      split
      · split
        · exact loc_comm (fun hh => h (congrArg Fin.val hh)) _ _
        · exact Commute.one_right _
      · exact Commute.one_left _

theorem string_comm (x y : ℕ) : Commute (string n x) (string n y) := by
  induction y with
  | zero => exact Commute.one_right _
  | succ y ih => exact ih.mul_right (string_parity x y)

theorem string_sq (x : ℕ) : string n x*string n x = 1 := by
  induction x with
  | zero => exact one_mul 1
  | succ x ih =>
    calc _ = string n x*(parityAt n x*string n x)*parityAt n x := by simp only [string,Matrix.mul_assoc]
      _ = string n x*string n x*(parityAt n x*parityAt n x) := by rw [← (string_parity x x).eq]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [ih,parityAt_sq,Matrix.one_mul]

/-- A matrix on a site that changes the parity. -/
def Odd (X : Site) : Prop := parity*X = -(X*parity)

instance (X : Site) : Decidable (Odd X) := inferInstanceAs (Decidable (parity*X = -(X*parity)))

theorem string_left {x : ℕ} {y : Fin n} (h : y < x) {X : Site} (hX : Odd X) : string n x*loc y (cast X) = -(loc y (cast X)*string n x) := by
  induction x with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ x ih =>
    by_cases hy : y.val = x
    · have h₁ : parityAt n x = loc y (cast parity) := by
        rw [parityAt,dite_eq_left (hy ▸ y.isLt)]
        congr 1
        exact Fin.ext hy.symm
      have h₂ : parityAt n x*loc y (cast X) = -(loc y (cast X)*parityAt n x) := by
        rw [h₁,loc_mul_loc,loc_mul_loc,← map_mul,← map_mul,hX,map_neg,loc_neg]
      rw [string,Matrix.mul_assoc,h₂,Matrix.mul_neg,← Matrix.mul_assoc,(string_right hy.ge _).eq,Matrix.mul_assoc]
    · rw [string,Matrix.mul_assoc,(parityAt_comm (Ne.symm hy) _).eq,← Matrix.mul_assoc,ih (by omega),Matrix.neg_mul,Matrix.mul_assoc]

/-- An odd matrix at a site with the parities of the sites to its left. -/
def odd (x : Fin n) (X : Site) : Obs 4 n := string n x*loc x (cast X)

theorem odd_apart_lt {x y : Fin n} (h : x < y) {X Y : Site} (hX : Odd X) : odd x X*odd y Y = -(odd y Y*odd x X) := by
  have h₁ := string_left (n:=n) (x:=y) (y:=x) h hX
  have h₂ : loc x (cast X)*string n y = -(string n y*loc x (cast X)) := by rw [h₁,neg_neg]
  have h₃ : odd x X*odd y Y = -(string n x*string n y*(loc x (cast X)*loc y (cast Y))) := by
    calc _ = string n x*(loc x (cast X)*string n y)*loc y (cast Y) := by simp only [odd,Matrix.mul_assoc]
      _ = _ := by rw [h₂]; simp only [Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  have h₄ : odd y Y*odd x X = string n x*string n y*(loc x (cast X)*loc y (cast Y)) := by
    calc _ = string n y*(loc y (cast Y)*string n x)*loc x (cast X) := by simp only [odd,Matrix.mul_assoc]
      _ = string n y*string n x*(loc y (cast Y)*loc x (cast X)) := by rw [← (string_right (x:=x) (y:=y) (Fin.le_def.mp h.le) _).eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [(string_comm (n:=n) y x).eq,loc_comm h.ne' (cast Y) (cast X)]
  rw [h₃,h₄]

theorem odd_apart {x y : Fin n} (h : x ≠ y) {X Y : Site} (hX : Odd X) (hY : Odd Y) : odd x X*odd y Y = -(odd y Y*odd x X) := by
  rcases lt_or_gt_of_ne h with h | h
  · exact odd_apart_lt h hX
  · rw [odd_apart_lt h hY,neg_neg]

theorem odd_same (x : Fin n) (X Y : Site) : odd x X*odd x Y = loc x (cast (X*Y)) := by
  calc _ = string n x*(loc x (cast X)*string n x)*loc x (cast Y) := by simp only [odd,Matrix.mul_assoc]
    _ = string n x*string n x*(loc x (cast X)*loc x (cast Y)) := by rw [← (string_right (x:=x) (y:=x) le_rfl _).eq]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [string_sq,Matrix.one_mul,loc_mul_loc,map_mul]

/-- The annihilation of an electron with a given spin on one site. -/
def site : Fin 2 → Site := ![up,down]

theorem site_odd (s : Fin 2) : Odd (site s) ∧ Odd (site s)ᵀ := by revert s; decide

theorem site_lower (s t : Fin 2) : site s*site t = -(site t*site s) := by revert s t; decide
theorem site_raise (s t : Fin 2) : (site s)ᵀ*(site t)ᵀ = -((site t)ᵀ*(site s)ᵀ) := by revert s t; decide
theorem site_mixed (s t : Fin 2) : site s*(site t)ᵀ = (if s = t then 1 else 0)-(site t)ᵀ*site s := by revert s t; decide

/-- The annihilation and creation operators of a chain. -/
def modes (n : ℕ) : Modes (Fin n × Fin 2) (Obs 4 n) where
  a i := odd i.1 (site i.2)
  b i := odd i.1 (site i.2)ᵀ
  lower i j := by
    by_cases h : i.1 = j.1
    · rw [h,odd_same,odd_same,site_lower,map_neg,loc_neg]
    · exact odd_apart h (site_odd _).1 (site_odd _).1
  raise i j := by
    by_cases h : i.1 = j.1
    · rw [h,odd_same,odd_same,site_raise,map_neg,loc_neg]
    · exact odd_apart h (site_odd _).2 (site_odd _).2
  mixed i j := by
    by_cases h : i.1 = j.1
    · rw [h,odd_same,odd_same,site_mixed,map_sub,loc_sub]
      congr 1
      by_cases hs : i.2 = j.2
      · rw [ite_eq_left hs,ite_eq_left (Prod.ext h hs),map_one,loc_one]
      · rw [ite_eq_right hs,ite_eq_right (fun hh => hs (congrArg Prod.snd hh)),map_zero,loc_zero]
    · rw [ite_eq_right (fun hh => h (congrArg Prod.fst hh)),zero_sub]
      exact odd_apart h (site_odd _).1 (site_odd _).2

/-- A creation and an annihilation operator on one site. -/
theorem modes_site (x : Fin n) (s t : Fin 2) : (modes n).b (x,s)*(modes n).a (x,t) = loc x (cast ((site s)ᵀ*site t)) := odd_same x _ _

/-- A hop to the left. -/
theorem modes_left {x y : Fin n} (h : y.val = x.val+1) (s t : Fin 2) : (modes n).b (x,s)*(modes n).a (y,t) = loc x (cast ((site s)ᵀ*parity))*loc y (cast (site t)) := by
  have h₁ : string n y = string n x*loc x (cast parity) := by rw [h,string,parityAt,dite_eq_left x.isLt]
  change string n x*loc x (cast (site s)ᵀ)*(string n y*loc y (cast (site t))) = _
  rw [h₁]
  calc _ = string n x*(loc x (cast (site s)ᵀ)*string n x)*(loc x (cast parity)*loc y (cast (site t))) := by simp only [Matrix.mul_assoc]
    _ = string n x*string n x*(loc x (cast (site s)ᵀ)*loc x (cast parity)*loc y (cast (site t))) := by rw [← (string_right (x:=x) (y:=x) le_rfl _).eq]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [string_sq,Matrix.one_mul,loc_mul_loc,map_mul]

/-- A hop to the right. -/
theorem modes_right {x y : Fin n} (h : y.val = x.val+1) (s t : Fin 2) : (modes n).b (y,s)*(modes n).a (x,t) = loc x (cast (parity*site t))*loc y (cast (site s)ᵀ) := by
  have h₁ : string n y = string n x*loc x (cast parity) := by rw [h,string,parityAt,dite_eq_left x.isLt]
  have h₂ : string n x*loc y (cast (site s)ᵀ) = loc y (cast (site s)ᵀ)*string n x := (string_right (by omega) _).eq
  change string n y*loc y (cast (site s)ᵀ)*(string n x*loc x (cast (site t))) = _
  rw [h₁]
  calc _ = string n x*loc x (cast parity)*(loc y (cast (site s)ᵀ)*string n x)*loc x (cast (site t)) := by simp only [Matrix.mul_assoc]
    _ = string n x*(loc x (cast parity)*string n x)*(loc y (cast (site s)ᵀ)*loc x (cast (site t))) := by rw [← h₂]; simp only [Matrix.mul_assoc]
    _ = string n x*string n x*(loc x (cast parity)*loc x (cast (site t))*loc y (cast (site s)ᵀ)) := by
      rw [← (string_right (x:=x) (y:=x) le_rfl _).eq,loc_comm (fun hh => by rw [hh] at h; omega : y ≠ x)]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [string_sq,Matrix.one_mul,loc_mul_loc,map_mul]

end Kpz.Hubbard
