import Kpz.YangianCorrected.PencilCorner

/-!
# The fused intertwining equation

The exact formal symmetric-power series is an exchange with auxiliary
spin s/2 at rate 2is. Every physical endomorphism of the underlying
spin and level-one operators commutes with this exchange.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric

open Fundamental
variable {α : Type} [Fintype α] [DecidableEq α]
variable {s : ℕ} {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}

open PowerSeries Fundamental.Braid


def regSpin (α : Type) [Fintype α] [DecidableEq α] (s : ℕ) :=
  auxHom (SymIdx 2 s) α ∘ generators (symRep 2 s)

def sitSpin (s : ℕ) (q : Triple (Mat α)) :=
  siteHom (SymIdx 2 s) α ∘ q

lemma diagonal_spin (α : Type) [Fintype α] [DecidableEq α] (s : ℕ) (a : Axis) :
    (register α s).stringSpin (List.finRange s) a =
      (register α s).diagonal (T a) 0 := by
  rw [Slots.full_string_spin,Slots.diagonal,map_zero,add_zero]
  rfl

lemma diagonal_base (s : ℕ) (Y : Mat α) :
    (register α s).physical Y = (register α s).diagonal 0 Y := by
  simp [Slots.diagonal]

theorem formal_sends (hm : Solution q j M) (hs : 0 < s) :
    Sends (regSpin α s + sitSpin s q) (slope s • regSpin α s)
      (sitSpin s j + twist (regSpin α s) (sitSpin s q))
      (sitSpin s j - twist (regSpin α s) (sitSpin s q)) (formal M s) := by
  let R := register α s
  let l := List.finRange s
  have hp := projects α s
  have ht (a : Axis) : Holds (projection α s) (R.stringSpin l a) := by
    rw [diagonal_spin]
    exact hp.stable _ _
  have he (X : Triple (Mat α)) (a : Axis) :
      Holds (projection α s) (R.baseSpin X a) := by
    rw [Slots.baseSpin,Function.comp_apply,diagonal_base]
    exact hp.stable _ _
  have hr := R.string_runs hm hs (List.nodup_finRange s)
  have hh : R.stringProduct M l = R.whole M := by
    rw [Slots.stringProduct,Slots.whole,product,List.ofFn_eq_map]
  rw [hh] at hr
  have h := restrict_zero (corner α s) hr (hp.fixes hm hs) ht (he q) (he j) hp.level_zero
  have hq : reduce α s ∘ R.stringSpin l = regSpin α s := by
    funext a
    rw [Function.comp_apply,Slots.full_string_spin]
    exact spin_sum s a
  have hj (X : Triple (Mat α)) : reduce α s ∘ R.baseSpin X = sitSpin s X :=
    funext fun _ => physical_diagonal _ _
  rw [hq,hj,hj,← formal_eq] at h
  exact h

theorem formal_passive (hm : Solution q j M) (hs : 0 < s)
    {Y : Mat α} (hq : ∀ a, Commute Y (q a)) (hj : ∀ a, Commute Y (j a)) :
    Commute (C (siteHom (SymIdx 2 s) α Y)) (formal M s) := by
  let R := register α s
  have hp := projects α s
  have ht : Holds (projection α s) (R.physical Y) := by
    rw [diagonal_base]
    exact hp.stable _ _
  have h : Commute (C (R.physical Y)) (R.whole M) := by
    apply Commute.list_prod_right
    intro Z hZ
    rw [List.ofFn_eq_map] at hZ
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hZ
    apply substitute_relation
    intro n
    have hx : Commute (scalar Y) (M n) := hm.transport hm (fun a => (hq a).eq)
      (fun a => (hj a).eq) n
    have hc := hx.map (R.put i)
    rw [Slots.put,slot_scalar] at hc
    exact hc
  have h' := congrArg (compress (reduce α s)) h.eq
  rw [(corner α s).closed _ _ (hp.fixes hm hs),(corner α s).closed _ _ ht.coeff,
    compress_const,physical_diagonal,← formal_eq] at h'
  exact h'

end Kpz.Yangian.Corrected.Symmetric

