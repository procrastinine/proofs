import Kpz.ThermalCurrent.VertexLaurentObserved
import Kpz.ThermalRegister.CurrentVariance

/-!
# A single estimate for all finite lists and rapidities

The earlier coefficients are controlled by their second moments at
each fixed total degree. Bundling all admissible lists in one family
keeps the constants uniform as the list length and the new level grow.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary

open Kpz.ThermalRegister
open Quadratic

variable {τ ε : Scale I} {B : ∀ i, Series (α i) d} {M : Exchange α β}
    {t : I} {ι : Type} [Fintype ι] [DecidableEq ι]


open ShortRoot

structure Sample where
  u : ℝ
  hu : 1 ≤ u
  l : List ℕ
  hl : ∀ s ∈ l, 1 ≤ s
  t : ℕ
  ht : 1 ≤ t
  e : ℝ
  he : 0 < e
  he' : e ≤ 1
  hm : mass l t ≤ e^2

namespace Sample

variable (T : Ladder V h)

def ratio : Scale Sample where
  value a := a.u⁻¹
  pos a := inv_pos.mpr (zero_lt_one.trans_le a.hu)
  small a := inv_le_one_of_one_le₀ a.hu

def error : Scale Sample where
  value a := a.e
  pos a := a.he
  small a := a.he'

abbrev before (a : Sample) := Carrier T a.l
abbrev after (a : Sample) := T.Carrier a.t

def older : RowsAt (before T) d := fun a => oldSeries T a.u (a.u*a.t) a.l

def source : Source V (after T) h where
  s a := a.t
  pos a := a.ht
  gate a := T.register a.t

def generatorsAt (b : Fin N) : Family (before T) := fun a => oldSpin T b a.l

variable [NeZero d] (Q : RationalSquare V)

def exchange : Exchange (before T) (after T) where
  U a := crossing T Q a.u a.l a.t
  unit := funext fun a => (crossing_unit T Q a.u a.l a.t).1
  inverse := funext fun a => (crossing_unit T Q a.u a.l a.t).2

lemma moments : Moments (old (older T)) error :=
  entry_order (r:=fun a : Sample => mass a.l a.t / a.e^2)
    (fun a => old_size T a.hu a.he a.ht a.l a.hl a.hm)
    (coefficientCost_pos h 1)
    (fun a => (div_le_one (sq_pos_of_pos a.he)).mpr a.hm)

lemma prior : Prior (older T) (exchange T Q) (source T) ratio := by
  constructor
  · exact fun a => (old_size T a.hu a.he a.ht a.l a.hl a.hm).initial
  intro a
  have he := crossing_formal T Q a.u a.l a.hl a.ht a.hu
  change Crosses _ _ (numerator (T.register a.t) (a.u⁻¹)⁻¹ a.u⁻¹)
  rw [inv_inv]
  exact he

lemma actual (a : Sample) :
    (source T).actual ratio a = (T.register a.t).gate (a.u*a.t) := by
  change (T.register a.t).gate ((a.u⁻¹)⁻¹*a.t) = _
  rw [inv_inv]

set_option maxHeartbeats 800000 in
theorem estimate (hN : 0 < N)
    {χ : ℝ} (hχ : 0 < χ) (hp : 0 < p) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : Sample, C * a.u⁻¹ ≤ χ/(4*N)/4 →
      a.u⁻¹ * (Source.generatorCost V h^2 * χ) ≤ 1 →
      ∀ X : Mat (Cfg d m), physicalLap (generators V m) X = (χ:ℂ) • X → ∀ n : ℕ,
      normalizedHS ((observe (crossing T Q a.u a.l a.t)
        (((T.register a.t).gate (a.u*a.t)).Ug (r:=m)) ^ n)
          (siteHom (Carrier T a.l) _ X)) ≤ coeffCost X *
        ((C+8*C/(χ/(4*N)*(a.u⁻¹)^2))^p * ((1-χ/(4*N)*(a.u⁻¹)^2/2)^n + a.e^p)) := by
  have hh : 0 < h := by linarith [T.pos]
  have h₀ := prior T Q
  have hp₀ := h₀.passage T.positive hh (generatorsAt T)
    (fun b a => old_herm T b a.l) (fun a b k => old_commute T b _ _ _ k)
  have hq := h₀.stable T.positive hh
  have hc : ∀ b, Commute (exchange T Q).U
      (left (after T) (generatorsAt T b) + right (before T) ((source T).spin b)) :=
    fun b => funext fun a => (crossing_commute T Q a.u a.l a.t b).eq
  obtain ⟨C,hC,hs⟩ := (source T).erase ratio T.positive hh hN (moments T)
    hp₀ hq hc hχ hp m
  refine ⟨C,hC,fun a ha hb X hx n => ?_⟩
  have he := hs a ha hb (Response.register_variance T a.t) X hx n
  rw [pack_iterate,actual] at he
  exact he

end Sample
end Kpz.ThermalCurrent.Laurent
