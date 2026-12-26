import Kpz.ThermalCorrected.FieldInterval

/-!
# Completing the field in the equilibrium estimate

For a row carrying no field charge, the change of the bond energy
comes entirely from the missing field at the last site. The same
shortening estimate as for physical end terms bounds its error.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing




open Kpz.ThermalState.Block

variable {d : ℕ} [NeZero d] {S : Cartesian (One d)} {γ : Type} [Fintype γ] [DecidableEq γ]
    {P₀ : Pattern S γ} {κ : ℝ} {ψ : One d}

def fieldEnd (hψ : P₀.Neutral ψ) : Completion S :=
  ⟨0,ψ,conjTranspose_zero,hψ.real,fun _ => Commute.zero_left _,hψ.spin⟩

omit [NeZero d] [Fintype γ] [DecidableEq γ] in
lemma _root_.Kpz.ThermalTransport.FiniteRow.Pattern.Neutral.neg (hψ : P₀.Neutral ψ) :
    P₀.Neutral (-ψ) where
  real := by rw [conjTranspose_neg,hψ.real]
  spin i := (hψ.spin i).neg_left
  term c a := by
    simpa only [sumSpin,loc_neg,sum_neg_distrib] using (hψ.term c a).neg_left

variable {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] (R : Registers Ω ι)

def fieldEnds (hψ : P₀.Neutral ψ) {r : ℕ} (h : (P₀.tagged κ).Passes r) (hw : ∀ c, (P₀.tagged κ).width c ≤ r) {L e p : ℕ} {b u : ℝ}
    (hR : ∀ i, Ready L ((P₀.tagged κ).size L) b p (R.size i)) (hu : |u| ≤ 1/2) (ha : |u| ≤ b/2) (hs : ∀ i, 4 ≤ R.size i) (hp : 0 < p) (he : 0 < e) (hl : 2*p*r+1 ≤ e)
    (hL : 2*e+1 ≤ L) (n : ℕ) :
    RegisterEnds (patternRows R h hw hR hu ha hs hp he (by omega) hL) (fieldBond hψ.real) n (fun i => (2*(n+1 : ℕ)+1)*trainPrice P₀ κ (fieldBond hψ.real) (fieldEnd hψ) L p e/(R.size i : ℝ)^p) (fieldEnd hψ).size := by
  let P := patternRows R h hw hR hu ha hs hp he (by omega) hL
  let B (x : ℕ) := if 0 < x then siteOp n (x-1) ψ else 0
  have hB (x : ℕ) : (B x)ᴴ = B x := by
    dsimp only [B]
    split
    · exact siteOp_star _ _ hψ.real
    · exact conjTranspose_zero
  have hB' (x : ℕ) : ∀ y ∉ between (n+1) (x-e) x, (siteMU y).Comm (B x) := by
    intro y hy
    dsimp only [B]
    split
    · exact siteOp_outside ψ (by rw [mem_between] at hy; omega)
    · exact fun _ _ => by simp
  have hcost (i : ι) := div_nonneg (registerCost_parts (P:=P₀.tagged κ) L p e).1 (Nat.cast_nonneg (R.size i : ℕ) (α:=ℝ))
  have hshort (i : ι) {x : ℕ} (hx : e ≤ x) (hn : x ≤ n+1) :=
    pattern_short (η:=fieldBond hψ.real) (f:=fieldEnd hψ) h hw (hR i) hu ha hp hl hL hx hn
  refine {
    enter := fun _ => 0
    leave := fun i x => siteHom _ _ (B x) - turnBy (rowMatrix (P.steps i (n+1)) (x-e) x) (siteHom _ _ (B x))
    first := 0
    last := B
    enter_herm := fun _ => conjTranspose_zero
    leave_herm := fun i x => by rw [conjTranspose_sub,← turnBy_star,conjTranspose_siteHom,hB]
    enter_sites := fun _ => OnSites.zero
    leave_sites := fun i x => ?_
    first_sites := fun _ _ _ _ => by simp
    last_sites := hB'
    first_herm := conjTranspose_zero
    last_herm := hB
    first_norm := by rw [norm_zero]; exact (fieldEnd hψ).size_nonneg
    last_norm := fun x => ?_
    enter_near := fun i => by simpa [turnBy] using hcost i
    leave_near := fun i x => ?_
    first_short := fun hn i => ?_
    last_short := fun i x hx hn => ?_
    train := fun i x hx hn => ?_ }
  · have h₀ := RegisterEnds.site_sites (α:=SymIdx 2 (R.size i)) (hB' x)
    exact h₀.sub (turn_sites ((P.near i (n+1)).toRowSystem.sites (Nat.sub_le x e)) h₀)
  · dsimp only [B]
    split
    · exact (siteOp_norm _ _ _).trans (le_add_of_nonneg_left (norm_nonneg _))
    · exact norm_zero.trans_le (fieldEnd hψ).size_nonneg
  · change ‖_ - (siteHom _ _ (B x) - turnBy (rowMatrix (P.steps i (n+1)) (x-e) x) (siteHom _ _ (B x)))‖ ≤ _
    rw [sub_self,norm_zero]
    exact hcost i
  · simp only [map_zero,turnBy,zero_mul,mul_zero,sub_zero,norm_zero]
    exact (norm_nonneg _).trans (hshort i hn le_rfl).1
  · dsimp only [B]
    rw [ite_eq_left (he.trans_le hx)]
    exact (hshort i hx hn).2
  · dsimp only [B]
    have hx' := he.trans_le hx
    rw [ite_eq_left hx',add_zero,field_row hψ.real hx' hn (rowMatrix_unit 0 x).1
      ((P.near i (n+1)).toRowSystem.sites (Nat.zero_le x))
      ((hψ.tagged κ).row h hw (hR i) hu (n+1) 0 x e)]
    rw [← add_sub_assoc,sub_sub_sub_cancel_left,norm_sub_rev]
    exact (hshort i hx hn).2

theorem RegisterEnds.incoming_zero {e n : ℕ} {c μ : ℝ} {P : RegisterRows R d e c} {η : Bond d}
    {τ : ι → ℝ} (E : RegisterEnds P η n τ μ) (hz : ∀ i, E.enter i = 0) (L : List ι) :
    E.incoming L = 0 := by
  induction L with
  | nil => rfl
  | cons i L ih => simp [RegisterEnds.incoming,hz,ih,turnBy]

end Kpz.ThermalCorrected
