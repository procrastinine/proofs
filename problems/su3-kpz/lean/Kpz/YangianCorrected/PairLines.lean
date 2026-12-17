import Kpz.YangianCorrected.PairCentral

/-!
# The three formal exchanges on the common tensor product
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Pair
open Fundamental Fundamental.Braid Kpz.Rows.Finite
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s t : ℕ}

open Mixed PowerSeries Kpz.Profile.Cut

variable {α : Type} [Fintype α] [DecidableEq α]
variable {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}


section Maps
variable {A B : Type} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    {a b c : Triple A} {P : PowerSeries A} {u v : ℂ}

lemma move_aux (f : A →ₐ[ℂ] B)
    (h : Sends (a+b) (rate a b u v) (twist a b) (-twist a b) P) :
    Sends (f ∘ a + f ∘ b) (rate (f ∘ a) (f ∘ b) u v) (twist (f ∘ a) (f ∘ b))
      (-twist (f ∘ a) (f ∘ b)) (PowerSeries.map f.toRingHom P) := by
  have he := h.map f.toRingHom
  have hf : f ∘ rate a b u v = rate (f ∘ a) (f ∘ b) u v := by
    funext i
    simp [rate]
  have hg : f ∘ (a+b) = f ∘ a + f ∘ b := by ext; simp
  have hn : f ∘ (-twist a b) = -(f ∘ twist a b) := by ext; simp
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,hf,hg,hn,retwist] at he
  exact he

lemma move_site (f : A →ₐ[ℂ] B)
    (h : Sends (a+b) (u • a) (c+twist a b) (c-twist a b) P) :
    Sends (f ∘ a + f ∘ b) (u • (f ∘ a)) (f ∘ c+twist (f ∘ a) (f ∘ b))
      (f ∘ c-twist (f ∘ a) (f ∘ b)) (PowerSeries.map f.toRingHom P) := by
  have he : Runs a 0 b c u P := by simpa only [Runs,zero_add] using h
  have hh := map_line he f
  have hz : f ∘ (0 : Triple A) = 0 := by ext; simp
  rwa [Runs,hz,zero_add] at hh
end Maps

def oneSpin (α : Type) [Fintype α] [DecidableEq α] (s t : ℕ) :=
  firstTwo (SymIdx 2 s) (SymIdx 2 t) α ∘ symA s t

def twoSpin (α : Type) [Fintype α] [DecidableEq α] (s t : ℕ) :=
  firstTwo (SymIdx 2 s) (SymIdx 2 t) α ∘ symB s t

def site (s t : ℕ) (q : Triple (Mat α)) :=
  lastOnly (SymIdx 2 s) (SymIdx 2 t) α ∘ q

def lifted (α : Type) [Fintype α] [DecidableEq α] (s t : ℕ) :=
  PowerSeries.map (firstTwo (SymIdx 2 s) (SymIdx 2 t) α).toRingHom
    (Jet.exchangeSeries (sector s t) ((s:ℝ)-t) 1)

def direct (M : ℕ → Block (Mat α)) (s t : ℕ) :=
  PowerSeries.map (Mixed.left (SymIdx 2 s) (SymIdx 2 t) α).toRingHom (formal M s)

def indirect (M : ℕ → Block (Mat α)) (s t : ℕ) :=
  PowerSeries.map (Mixed.right (SymIdx 2 s) (SymIdx 2 t) α).toRingHom (formal M t)

lemma aux_sends (α : Type) [Fintype α] [DecidableEq α] (hs : t < s) :
    Sends (oneSpin α s t + twoSpin α s t)
      (rate (oneSpin α s t) (twoSpin α s t) (Braid.slope s) (Braid.slope t))
      (twist (oneSpin α s t) (twoSpin α s t)) (-twist (oneSpin α s t) (twoSpin α s t))
      (lifted α s t) :=
  move_aux (firstTwo _ _ α) (sector_sends hs)

lemma direct_sends (hm : Solution q j M) (hs : 0 < s) (t : ℕ) :
    Sends (oneSpin α s t+site s t q) (Braid.slope s • oneSpin α s t)
      (site s t j + twist (oneSpin α s t) (site s t q))
      (site s t j - twist (oneSpin α s t) (site s t q)) (direct M s t) := by
  have he : Mixed.left (SymIdx 2 s) (SymIdx 2 t) α ∘ regSpin α s = oneSpin α s t := by
    funext i
    rw [oneSpin,reg_eq,Function.comp_apply,regSpin,Function.comp_apply,
      Function.comp_apply,Mixed.left,extend_auxHom]
    rfl
  have hf (X : Triple (Mat α)) :
      Mixed.left (SymIdx 2 s) (SymIdx 2 t) α ∘ sitSpin s X = site s t X := by
    funext i
    rw [Function.comp_apply,sitSpin,Function.comp_apply,Mixed.left,extend_siteHom]
    rfl
  simpa only [he,hf,direct] using move_site (Mixed.left (SymIdx 2 s) (SymIdx 2 t) α) (formal_sends hm hs)

lemma indirect_sends (hm : Solution q j M) (ht : 0 < t) (s : ℕ) :
    Sends (twoSpin α s t+site s t q) (Braid.slope t • twoSpin α s t)
      (site s t j + twist (twoSpin α s t) (site s t q))
      (site s t j - twist (twoSpin α s t) (site s t q)) (indirect M s t) := by
  have he : Mixed.right (SymIdx 2 s) (SymIdx 2 t) α ∘ regSpin α t = twoSpin α s t := by
    funext i
    rw [twoSpin,site_eq,Function.comp_apply,sitSpin,Function.comp_apply,
      Function.comp_apply,regSpin,Function.comp_apply,Mixed.right,extend_auxHom]
    rfl
  have hf (X : Triple (Mat α)) :
      Mixed.right (SymIdx 2 s) (SymIdx 2 t) α ∘ sitSpin t X = site s t X := by
    funext i
    rw [Function.comp_apply,sitSpin,Function.comp_apply,Mixed.right,extend_siteHom]
    rfl
  simpa only [he,hf,indirect] using move_site (Mixed.right (SymIdx 2 s) (SymIdx 2 t) α) (formal_sends hm ht)

end Kpz.Yangian.Corrected.Symmetric.Pair

