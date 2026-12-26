import Kpz.ThermalPressure.CutState
import Kpz.ThermalPressure.KernelCarry

/-!
# Products of rows on a common register

Several rows can act on one register through commuting subalgebras. The product of their gates is
again a gate, its sweep is the product of the sweeps, and the trains of the factors combine to a
train of the product whose end terms add up.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound
open Kpz.Rows Kpz.Rows.Finite Kpz.Setting Kpz.ThermalCurrent Kpz.ThermalState
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent.Laurent
open Kpz.ThermalDefect
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

variable {d : ℕ} {β : Type} [Fintype β] [DecidableEq β]

/-- Two matrices on the register and one site that commute when they are placed at different
sites. -/
def Apart (X Y : Term β d) : Prop :=
  ∀ (n : ℕ) (j k : Fin n), j ≠ k → Commute (thA j X) (thA k Y)

namespace Apart
variable {X Y Z : Term β d}

lemma symm (h : Apart X Y) : Apart Y X := fun n j k hj => (h n k j hj.symm).symm

lemma one : Apart X 1 := fun n j k _ => by rw [map_one]; exact Commute.one_right _

lemma zero : Apart X 0 := fun n j k _ => by rw [map_zero]; exact Commute.zero_right _

lemma mul (h : Apart X Y) (g : Apart X Z) : Apart X (Y*Z) := fun n j k hj => by
  rw [map_mul]; exact (h n j k hj).mul_right (g n j k hj)

lemma add (h : Apart X Y) (g : Apart X Z) : Apart X (Y+Z) := fun n j k hj => by
  rw [map_add]; exact (h n j k hj).add_right (g n j k hj)

lemma star (h : Apart X Y) : Apart Xᴴ Yᴴ := fun n j k hj => by
  rw [thA_conjTranspose,thA_conjTranspose]
  have := congrArg conjTranspose (h n j k hj).eq
  rw [conjTranspose_mul,conjTranspose_mul] at this
  exact this.symm

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]

/-- Matrices that act through commuting subalgebras of the register are apart. -/
lemma of_commute (f : Emb α β) (g : Emb γ β) (h : ∀ a b, Commute (f a) (g b))
    (X : Term α d) (Y : Term γ d) :
    Apart (extendStar (Fin d) f X) (extendStar (Fin d) g Y) := by
  intro n j k hj
  refine kron_induction (α := α) (β := Fin d)
    ((thA j).comp (extendStar (Fin d) f).toAlgHom) (fun A => Commute A _) (Commute.zero_left _)
    (fun x y hx hy => hx.add_left hy) (fun c x hx => hx.smul_left c) (fun M E => ?_) X
  refine kron_induction (α := γ) (β := Fin d)
    ((thA k).comp (extendStar (Fin d) g).toAlgHom) (fun A => Commute _ A) (Commute.zero_right _)
    (fun x y hx hy => hx.add_right hy) (fun c x hx => hx.smul_right c) (fun M' E' => ?_) Y
  change Commute (thA j (extendStar (Fin d) f (auxHom α (Fin d) M)) *
    thA j (extendStar (Fin d) f (siteHom α (Fin d) E)))
    (thA k (extendStar (Fin d) g (auxHom γ (Fin d) M')) *
      thA k (extendStar (Fin d) g (siteHom γ (Fin d) E')))
  rw [extendStar_aux,extendStar_aux,extendStar_site,extendStar_site,thA_aux,thA_aux,thA_site,
    thA_site]
  refine Commute.mul_left (Commute.mul_right ?_ (aux_site_comm _ _))
    (Commute.mul_right (aux_site_comm _ _).symm ?_)
  · exact (h M M').map (auxHom β (Cfg d n))
  · exact (show Commute (loc j E) (loc k E') from loc_comm hj E E').map (siteHom β (Cfg d n))

end Apart

/-- The product of two gates on the same register. -/
def times (R S : Gate β d) : Gate β d where
  R := R.R * S.R
  unit_left := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc R.Rᴴ,R.unit_left,Matrix.one_mul,
      S.unit_left]
  unit_right := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc S.R,S.unit_right,Matrix.one_mul,
      R.unit_right]

section Sweeps
variable {R S : Gate β d} {r n : ℕ}

lemma times_site (j : Fin r) : (times R S).Rg j = R.Rg j * S.Rg j := map_mul _ _ _

lemma head_commute {X : Term β d} (h : Apart R.R X) {k : ℕ} (j : Fin r) (hk : k ≤ j) :
    Commute (R.Uk (r := r) k) (thA j X) := by
  induction k with
  | zero => exact Commute.one_left _
  | succ k ih =>
    rw [R.Uk_succ (show k < r by omega)]
    exact (h r ⟨k,by omega⟩ j (fun he => by have := congrArg Fin.val he; simp at this; omega)).mul_left
      (ih (by omega))

lemma times_head (h : Apart R.R S.R) {k : ℕ} (hk : k ≤ r) :
    (times R S).Uk (r := r) k = R.Uk k * S.Uk k := by
  induction k with
  | zero => simp [Gate.Uk]
  | succ k ih =>
    rw [(times R S).Uk_succ (show k < r by omega),R.Uk_succ (show k < r by omega),
      S.Uk_succ (show k < r by omega),ih (by omega),times_site,Matrix.mul_assoc,Matrix.mul_assoc,
      ← Matrix.mul_assoc (S.Rg _),← Matrix.mul_assoc (R.Uk k)]
    have hc := (head_commute (r := r) h ⟨k,by omega⟩ (le_refl k)).eq
    rw [show S.Rg (r := r) ⟨k,by omega⟩ * R.Uk k = R.Uk k * S.Rg ⟨k,by omega⟩ from hc.symm]

lemma times_sweep (h : Apart R.R S.R) : (times R S).Ug (r := r) = R.Ug * S.Ug := by
  rw [← Gate.Uk_eq_Ug,← Gate.Uk_eq_Ug,← Gate.Uk_eq_Ug,times_head h le_rfl]

/-- An end term where the sweep starts, moved through the first gate. -/
lemma slide_first {X : Term β d} (h : Apart X S.R) :
    SemiconjBy (S.Ug (r := n+1)) (thA (endSite false n) (S.Rᴴ * X * S.R))
      (thA (endSite false n) X) := by
  let V := ((((List.finRange n).map Fin.succ).reverse).map S.Rg).prod
  have hu : S.Ug = V * S.Rg (endSite false n) := by
    rw [Gate.Ug,lI,List.finRange_succ,List.reverse_cons,List.map_append,List.prod_append]
    simp [V,endSite]
  have hc : Commute (thA (endSite false n) X) V := by
    refine Commute.list_prod_right _ _ fun z hz => ?_
    simp only [List.mem_map,List.mem_reverse] at hz
    obtain ⟨_,⟨a,_,rfl⟩,rfl⟩ := hz
    exact h _ _ _ (Fin.succ_ne_zero a).symm
  have hs : thA (endSite false n) (S.Rᴴ * X * S.R) = (S.Rg (endSite false n))ᴴ *
      thA (endSite false n) X * S.Rg (endSite false n) := by
    rw [map_mul,map_mul,Gate.Rg,thA_conjTranspose]
  rw [SemiconjBy,hu,hs,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc V,
    (S.Rg_unitary _).2,Matrix.mul_one,← hc.eq,Matrix.mul_assoc]

/-- An end term where the sweep stops, moved through the last gate. -/
lemma slide_last {Y : Term β d} (h : Apart Y R.R) :
    SemiconjBy (R.Ug (r := n+1)) (thA (endSite true n) Y)
      (thA (endSite true n) (R.R * Y * R.Rᴴ)) := by
  let V := ((((List.finRange n).map Fin.castSucc).reverse).map R.Rg).prod
  have hu : R.Ug = R.Rg (endSite true n) * V := by
    rw [Gate.Ug,lI,List.finRange_succ_last,List.reverse_append,List.map_append,List.prod_append]
    simp [V,endSite]
  have hc : Commute (thA (endSite true n) Y) V := by
    refine Commute.list_prod_right _ _ fun z hz => ?_
    simp only [List.mem_map,List.mem_reverse] at hz
    obtain ⟨_,⟨a,_,rfl⟩,rfl⟩ := hz
    exact h _ _ _ (Fin.castSucc_lt_last a).ne'
  have hs : thA (endSite true n) (R.R * Y * R.Rᴴ) = R.Rg (endSite true n) *
      thA (endSite true n) Y * (R.Rg (endSite true n))ᴴ := by
    rw [map_mul,map_mul,Gate.Rg,thA_conjTranspose]
  rw [SemiconjBy,hu,hs,Matrix.mul_assoc (R.Rg _ * _),← Matrix.mul_assoc (R.Rg _)ᴴ,
    (R.Rg_unitary _).1,Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_assoc,hc.eq]

end Sweeps

section Trains
variable [NeZero d] [Nonempty β] {η : Bond d} {R S : Gate β d}

/-- The end matrices of the product of two gates. -/
def joinedEnds (R S : Gate β d) (X Y : Bool → Term β d) (b : Bool) : Term β d :=
  if b then X true + R.R * Y true * R.Rᴴ else Y false + S.Rᴴ * X false * S.R

/-- The train of a product of gates that act through commuting subalgebras. -/
def timesTrain (T : Train η R) (W : Train η S) {X Y : Bool → Term β d}
    (hX : ∀ n b, T.C n b = thA (endSite b n) (X b)) (hY : ∀ n b, W.C n b = thA (endSite b n) (Y b))
    (h : Apart R.R S.R) (h₁ : Apart (X false) S.R) (h₂ : Apart (Y true) R.R) :
    Train η (times R S) where
  C n b := thA (endSite b n) (joinedEnds R S X Y b)
  B := T.B + W.B
  local_term n b := by
    cases b
    · have h₃ := (T.local_term n false).conjugate (U := S.Rg (endSite false n))
        (S.Rg_unitary _).1 (gate_site S _).1 (gate_site S _).2
      have h₄ := (W.local_term n false).add h₃
      rw [add_comm W.B] at h₄
      convert h₄ using 1
      change thA _ (Y false + S.Rᴴ * X false * S.R) = _
      rw [hX,hY,map_add,map_mul,map_mul,Gate.Rg,thA_conjTranspose]
    · have h₃ := (W.local_term n true).conjugate (U := (R.Rg (endSite true n))ᴴ)
        (by rw [conjTranspose_conjTranspose]; exact (R.Rg_unitary _).2) (gate_site R _).2
        (by rw [conjTranspose_conjTranspose]; exact (gate_site R _).1)
      rw [conjTranspose_conjTranspose] at h₃
      have h₄ := (T.local_term n true).add h₃
      convert h₄ using 1
      change thA _ (X true + R.R * Y true * R.Rᴴ) = _
      rw [hX,hY,map_add,map_mul,map_mul,Gate.Rg,thA_conjTranspose]
  slide n := by
    have h₃ := (W.slide n).add_right (slide_first (n := n) h₁)
    have h₄ := (T.slide n).add_right (slide_last (n := n) h₂)
    rw [hY,hY] at h₃
    rw [hX,hX] at h₄
    rw [times_sweep h]
    change SemiconjBy _ (_ + thA _ (Y false + S.Rᴴ * X false * S.R))
      (_ + thA _ (X true + R.R * Y true * R.Rᴴ))
    rw [map_add,map_add,← add_assoc,← add_assoc]
    refine SemiconjBy.mul_left (y := free η β n + thA (endSite true n) (Y true) +
      thA (endSite false n) (X false)) ?_ h₃
    convert h₄ using 1
    abel

end Trains
end Kpz.ThermalPressure.Kernel
