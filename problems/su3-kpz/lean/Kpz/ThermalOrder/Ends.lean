import Kpz.ThermalOrder.Pairs

/-!
# Ordered sums conserved up to their ends

An ordered sum of two charges with a local correction may change only at the two ends of each open chain. The identity for the chains that begin at two neighbouring sites gives the local form of this
conservation.
-/

noncomputable section
namespace Kpz.ThermalOrder
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.ThermalState Kpz.ThermalTransport Kpz.Rows
open Kpz.Yangian (One Two)
open scoped Matrix.Norms.L2Operator

variable {d w m n : ℕ} [NeZero d] {η : Bond d} {ι : Type} [Fintype ι] {D : ι → One d} {c : ι × ι → ℝ} {Z L R : Obs d w}

/-- The part of an ordered sum whose first site is `x`. -/
def first (D : ι → One d) (c : ι × ι → ℝ) (Z : Obs d w) (n x : ℕ) : Obs d (n+1) :=
  placeAt Z n x+∑ p, (c p:ℂ)•(spinAt (D p.1) n x*∑ y ∈ Ico (x+1) (n+1), spinAt (D p.2) n y)

/-- The ordered sum of two charges on an open chain with `n+1` sites, with a local correction at every position. -/
def ordered (D : ι → One d) (c : ι × ι → ℝ) (Z : Obs d w) (n : ℕ) : Obs d (n+1) := ∑ x ∈ Ico 0 (n+1), first D c Z n x

/-- The time derivative of the ordered sum is a sum of two fixed operators at the ends of the chain. -/
structure EndConserved (η : Bond d) (D : ι → One d) (c : ι × ι → ℝ) (Z L R : Obs d w) (m : ℕ) : Prop where
  skew : ∀ p, c p.swap = -c p
  ends : ∀ n : ℕ, m ≤ n → spinDeriv (η.HZ 0 (n+1)) (ordered D c Z n) = placeAt L n 0+placeAt R n (n+1-w)

theorem pad_place {x : ℕ} (hn : x+m = n) (X : Obs d w) {i : ℤ} (hi : 0 ≤ i) : padL d 0 (n+1) x (m+1) (placeAt X m i) = placeAt X n (x+i) := by
  unfold placeAt
  by_cases h : i+w ≤ m+1
  · rw [ite_eq_left ⟨hi,h⟩,ite_eq_left (by omega),pad_nested (by omega) (by omega),show ((x:ℤ)+i).toNat = x+i.toNat by omega]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega),map_zero]

theorem pad_spin {x : ℕ} (hn : x+m = n) (q : One d) (i : ℕ) : padL d 0 (n+1) x (m+1) (spinAt q m i) = spinAt q n (x+i:ℕ) := by
  unfold spinAt
  by_cases h : i ≤ m
  · rw [dite_eq_left (by omega),dite_eq_left (by omega)]
    exact padL_loc (by omega) 0 _ _ (by simp only; omega) q
  · rw [dite_eq_right (by omega),dite_eq_right (by omega),map_zero]

theorem pad_first {x : ℕ} (hn : x+m = n) (i : ℕ) : padL d 0 (n+1) x (m+1) (first D c Z m i) = first D c Z n (x+i) := by
  rw [first,first,map_add,pad_place hn Z (by omega),map_sum]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [map_smul,padL_mul (by omega),pad_spin hn,map_sum,sum_congr rfl fun y _ => pad_spin hn (D p.2) y,sum_Ico_add (fun y => spinAt (D p.2) n (y:ℕ)) (i+1) (m+1) x]
  congr 3
  congr 1 <;> omega

theorem pad_ordered {x : ℕ} (hn : x+m = n) : padL d 0 (n+1) x (m+1) (ordered D c Z m) = ∑ y ∈ Ico x (n+1), first D c Z n y := by
  rw [ordered,map_sum,sum_congr rfl fun y _ => pad_first hn y,sum_Ico_add (fun y => first D c Z n y) 0 (m+1) x]
  congr 2 <;> omega

theorem bonds_place (η : Bond d) (n : ℕ) : η.HZ 0 (n+1) = ∑ j ∈ Ico 0 n, placeAt η.h n j := by
  rw [Kpz.Yangian.HZ_bonds,← range_eq_Ico,← Fin.sum_univ_eq_sum_range (fun j => placeAt η.h n j) n]
  refine sum_congr rfl fun j _ => ?_
  have := Gate.bondF_eq_padL η 0 (L:=n+1) (o:=j) (by omega)
  rw [zero_add] at this
  rw [this,placeAt,ite_eq_left (by omega),Int.toNat_natCast]

theorem pad_bonds {x : ℕ} (hn : x+m = n) : padL d 0 (n+1) x (m+1) (η.HZ 0 (m+1)) = ∑ j ∈ Ico x n, placeAt η.h n j := by
  rw [bonds_place,map_sum,sum_congr rfl fun (j:ℕ) _ => (pad_place hn η.h (i:=j) (by omega)).trans (congrArg _ (Nat.cast_add x j).symm),sum_Ico_add (fun j => placeAt η.h n (j:ℕ)) 0 m x]
  congr 2 <;> omega

theorem pad_dot {o r l : ℕ} (h : o+r ≤ l) (H X : Obs d r) : padL d 0 l o r (dot H X) = dot (padL d 0 l o r H) (padL d 0 l o r X) := by
  change padL d 0 l o r (Complex.I•(H*X-X*H)) = Complex.I•(_*_-_*_)
  rw [map_smul,map_sub,padL_mul h,padL_mul h]

omit [NeZero d] in
theorem dot_bonds (s : Finset ℕ) (H : ℕ → Obs d n) (X : Obs d n) : dot (∑ j ∈ s, H j) X = ∑ j ∈ s, dot (H j) X := by
  change Complex.I•((∑ j ∈ s, H j)*X-X*∑ j ∈ s, H j) = ∑ j ∈ s, Complex.I•(H j*X-X*H j)
  rw [sum_mul,mul_sum,← sum_sub_distrib,smul_sum]

omit [NeZero d] in
theorem dot_commute {H X : Obs d n} (h : Commute H X) : dot H X = 0 := by
  change Complex.I•(H*X-X*H) = 0
  rw [h.eq,sub_self,smul_zero]

theorem place_after (X : Obs d w) (n x : ℕ) : After x (placeAt X n x) := by
  unfold placeAt
  split
  · rw [Int.toNat_natCast]
    exact pad_after X
  · exact Avoid.zero

theorem place_before (X : Obs d w) (n x : ℕ) : Before (x+w) (placeAt X n x) := by
  unfold placeAt
  split
  · rw [Int.toNat_natCast]
    exact pad_before X
  · exact Avoid.zero

theorem spin_after (q : One d) (n x : ℕ) : After x (spinAt q n x) := by
  unfold spinAt
  split
  · exact fun i hi => comm_loc_of_ne (fun e => by rw [← e] at hi; simp at hi) q
  · exact Avoid.zero

theorem spins_after (q : One d) (n x : ℕ) : After x (∑ y ∈ Ico x (n+1), spinAt q n y) :=
  Avoid.sum _ _ fun y hy => (spin_after q n y).mono fun i hi => lt_of_lt_of_le hi (mem_Ico.mp hy).1

theorem first_after (n x : ℕ) : After x (first D c Z n x) :=
  (place_after Z n x).add (Avoid.sum _ _ fun p _ => ((spin_after _ n x).mul ((spins_after _ n (x+1)).mono fun i hi => Nat.lt_succ_of_lt hi)).smul _)

theorem firsts_after (n x : ℕ) : After x (∑ y ∈ Ico x (n+1), first D c Z n y) :=
  Avoid.sum _ _ fun y hy => (first_after n y).mono fun i hi => lt_of_lt_of_le hi (mem_Ico.mp hy).1

/-- The bond before a site changes the spin at this site by the current. -/
theorem dot_bond_spin (η : Bond d) (q : One d) {x : ℕ} (hx : x+1 ≤ n) : dot (placeAt η.h n x) (spinAt q n (x+1:ℕ)) = placeAt (η.jcur2 q) n x := by
  have h₁ : spinAt q n (x+1:ℕ) = padL d 0 (n+1) x 2 (loc 1 q) := by
    rw [spinAt,dite_eq_left (by omega)]
    exact (padL_loc (by omega) 0 1 _ (by simp) q).symm
  rw [h₁,placeAt,ite_eq_left (by omega),Int.toNat_natCast,← pad_dot (by omega),placeAt,ite_eq_left (by omega),Int.toNat_natCast]
  rfl

/-- The local operator created at the left end by one more bond. -/
def leftEnd (η : Bond d) (Z L : Obs d w) : Obs d (w+2) := padL d 0 (w+2) 1 w L+dot (padL d 0 (w+2) 0 2 η.h) (padL d 0 (w+2) 1 w Z)

theorem place_leftEnd (Z L : Obs d w) {x : ℕ} (hx : x+w+1 ≤ n) : placeAt (leftEnd η Z L) n x = placeAt L n (x+1:ℕ)+dot (placeAt η.h n x) (placeAt Z n (x+1:ℕ)) := by
  simp only [placeAt]
  rw [ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega),ite_eq_left (by omega),Int.toNat_natCast,Int.toNat_natCast,leftEnd,map_add,pad_dot (by omega),pad_nested (by omega) (by omega),
    pad_nested (by omega) (by omega),pad_nested (by omega) (by omega),add_zero]

theorem spins_flow {q : One d} (hc : η.Conserves q) {x : ℕ} (hx : x ≤ n) : dot (η.HZ 0 (n+1)) (∑ y ∈ Ico (x+1) (n+1), spinAt q n y) = placeAt (η.jcur2 q) n x := by
  have h (k : ℕ) : ∀ x, x+k = n → dot (η.HZ 0 (n+1)) (∑ y ∈ Ico (x+1) (n+1), spinAt q n y) = placeAt (η.jcur2 q) n x := by
    induction k with
    | zero =>
      intro x hx
      rw [Ico_eq_empty (by omega),sum_empty,map_zero,placeAt_outside _ (by omega)]
    | succ k ih =>
      intro x hx
      rw [sum_eq_sum_Ico_succ_bot (by omega),map_add,ih (x+1) (by omega),spin_flow hc,sub_add_cancel]
      congr 1
      push_cast
      ring
  exact h (n-x) x (by omega)

namespace EndConserved

/-- The derivative of the ordered sum over the sites from `x+1` to the end. -/
theorem suffix (h : EndConserved η D c Z L R m) {x : ℕ} (hx : x+m+w+1 ≤ n) :
    dot (η.HZ 0 (n+1)) (∑ y ∈ Ico (x+1) (n+1), first D c Z n y) = placeAt (leftEnd η Z L) n x+
      ∑ p, (c p:ℂ)•(placeAt (η.jcur2 (D p.1)) n x*∑ y ∈ Ico (x+2) (n+1), spinAt (D p.2) n y)+placeAt R n (n+1-w) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show x+1 ≤ n by omega)
  have h₁ := congrArg (padL d 0 (x+1+k+1) (x+1) (k+1)) (h.ends k (by omega))
  change padL d 0 _ _ _ (dot _ _) = _ at h₁
  rw [pad_dot (by omega),pad_ordered rfl,pad_bonds rfl,map_add,pad_place rfl L le_rfl,pad_place rfl R (by omega),add_zero] at h₁
  let S := ∑ y ∈ Ico (x+1) (x+1+k+1), first D c Z (x+1+k) y
  change dot _ S = _ at h₁
  change dot _ S = _
  have h₂ : S = first D c Z (x+1+k) (x+1)+∑ y ∈ Ico (x+2) (x+1+k+1), first D c Z (x+1+k) y := sum_eq_sum_Ico_succ_bot (by omega) _
  have h₃ : dot (placeAt η.h (x+1+k) x) S = dot (placeAt η.h (x+1+k) x) (placeAt Z (x+1+k) (x+1:ℕ))+
      ∑ p, (c p:ℂ)•(placeAt (η.jcur2 (D p.1)) (x+1+k) x*∑ y ∈ Ico (x+2) (x+1+k+1), spinAt (D p.2) (x+1+k) y) := by
    rw [h₂,map_add,dot_commute (commute_separate (place_before η.h _ x) (firsts_after _ (x+2))),add_zero,first,map_add,map_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [map_smul,dot_mul,dot_bond_spin η _ (by omega),dot_commute (commute_separate (place_before η.h _ x) (spins_after _ _ (x+2))),mul_zero,add_zero]
  have h₄ : dot (∑ j ∈ Ico 0 x, placeAt η.h (x+1+k) j) S = 0 := by
    rw [dot_bonds]
    exact sum_eq_zero fun j hj => dot_commute (commute_separate ((place_before η.h _ j).mono fun i hi => by have := (mem_Ico.mp hj).2; omega) (firsts_after _ (x+1)))
  rw [bonds_place,← sum_Ico_consecutive _ (Nat.zero_le x) (show x ≤ x+1+k by omega),sum_eq_sum_Ico_succ_bot (show x < x+1+k by omega)]
  have h₅ (A B C : Obs d (x+1+k+1)) : dot (A+(B+C)) S = dot A S+(dot B S+dot C S) := by
    change Complex.I•((A+(B+C))*S-S*(A+(B+C))) = Complex.I•(A*S-S*A)+(Complex.I•(B*S-S*B)+Complex.I•(C*S-S*C))
    simp only [Matrix.add_mul,Matrix.mul_add,smul_sub,smul_add]
    abel
  rw [h₅,h₄,h₃,h₁,place_leftEnd Z L (by omega),zero_add,show ((x+1:ℕ):ℤ)+((k:ℤ)+1-w) = ((x+1+k:ℕ):ℤ)+1-w by push_cast; ring]
  abel

/-- Conservation up to the ends of all open chains implies a local conservation law. -/
theorem local_form (h : EndConserved η D c Z L R m) (hc : ∀ i, η.Conserves (D i)) : Conserved η D c Z (leftEnd η Z L) (m+w+3) := by
  refine ⟨h.skew,fun n x hx hx' => ?_⟩
  obtain ⟨x,rfl⟩ : ∃ y : ℕ, x = (y+1:ℕ) := ⟨(x-1).toNat,by omega⟩
  push_cast at hx hx'
  have h₁ := h.suffix (n:=n) (x:=x) (by omega)
  have h₂ := h.suffix (n:=n) (x:=x+1) (by omega)
  rw [sum_eq_sum_Ico_succ_bot (by omega),map_add,h₂] at h₁
  rw [first,map_add,map_sum] at h₁
  let J (i : ι) (y : ℕ) := placeAt (η.jcur2 (D i)) n y
  let T (i : ι) (y : ℕ) := ∑ z ∈ Ico y (n+1), spinAt (D i) n z
  have h₃ (p : ι × ι) : dot (η.HZ 0 (n+1)) ((c p:ℂ)•(spinAt (D p.1) n (x+1:ℕ)*∑ y ∈ Ico (x+1+1) (n+1), spinAt (D p.2) n y)) =
      (c p:ℂ)•((J p.1 x-J p.1 (x+1))*(spinAt (D p.2) n (x+2:ℕ)+T p.2 (x+3))+spinAt (D p.1) n (x+1:ℕ)*J p.2 (x+1)) := by
    rw [map_smul,dot_mul,spin_flow (hc p.1),spins_flow (hc p.2) (by omega),sum_eq_sum_Ico_succ_bot (by omega),show ((x+1:ℕ):ℤ)-1 = x by omega]
  have h₄ : ∑ p, (c p:ℂ)•(J p.1 x*T p.2 (x+2)) = ∑ p, (c p:ℂ)•(J p.1 x*(spinAt (D p.2) n (x+2:ℕ)+T p.2 (x+3))) :=
    sum_congr rfl fun p _ => by rw [show T p.2 (x+2) = _ from sum_eq_sum_Ico_succ_bot (by omega) _]
  rw [sum_congr rfl fun p _ => h₃ p] at h₁
  change _+(_+∑ p, (c p:ℂ)•(J p.1 (x+1)*T p.2 (x+3))+_) = _+∑ p, (c p:ℂ)•(J p.1 x*T p.2 (x+2))+_ at h₁
  rw [h₄] at h₁
  have h₅ : ∑ p, (c p:ℂ)•(spinAt (D p.1) n (x+1:ℕ)*J p.2 (x+1)-J p.1 (x+1)*spinAt (D p.2) n (x+2:ℕ)) =
      ∑ p, (c p:ℂ)•((J p.1 x-J p.1 (x+1))*(spinAt (D p.2) n (x+2:ℕ)+T p.2 (x+3))+spinAt (D p.1) n (x+1:ℕ)*J p.2 (x+1))+
      ∑ p, (c p:ℂ)•(J p.1 (x+1)*T p.2 (x+3))-∑ p, (c p:ℂ)•(J p.1 x*(spinAt (D p.2) n (x+2:ℕ)+T p.2 (x+3))) := by
    rw [← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [← smul_add,← smul_sub]
    congr 1
    noncomm_ring
  rw [show ((x+1:ℕ):ℤ)+1 = (x+2:ℕ) by omega,show ((x+1:ℕ):ℤ)-1 = x by omega]
  change _+∑ p, (c p:ℂ)•(spinAt (D p.1) n (x+1:ℕ)*J p.2 (x+1)-J p.1 (x+1)*spinAt (D p.2) n (x+2:ℕ)) = _
  rw [h₅]
  refine sub_eq_zero.mp (Eq.trans ?_ (sub_eq_zero.mpr h₁))
  abel

end EndConserved
end Kpz.ThermalOrder
