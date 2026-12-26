import Kpz.ThermalCorrected.FormStep
import Kpz.ThermalCorrected.ListOutside
import Kpz.ThermalCorrected.RegisterDrift

/-!
# More registers at a cut

A list of registers is extended by a block. The first part of the block is not used. The second part turns the operators on the registers, and the matrix that restores
the order of the registers moves it to its place. The observable at a cut keeps its form, and the operators on the registers change by an explicit formula.
-/

noncomputable section
open Matrix hiding scalar
open Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
open Fundamental Symmetric
attribute [local instance 100] LieRing.ofAssociativeRing

section Turned
variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]

/-- The four operators as a matrix. The second index of a current is the first index of the matrix. -/
def across (O : Fin 2 → Fin 2 → Mat Ω) : Block (Mat Ω) := Matrix.of fun l i => O i l

/-- The two orders of the entries of the rotation give almost the same operators. -/
theorem unwound_turned {K δ : ℝ} (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hK : 0 ≤ K) (G : Rotor Ω K δ) {O : Fin 2 → Fin 2 → Mat Ω} (hO : ∀ i l a b, Commute (O i l) (G.at' 0 a b)ᴴ)
    {μ : ℝ} (hμ : ∀ i l, normalizedHS (O i l) ≤ μ) (i' k : Fin 2) : normalizedHS (unwound K G O i' k-turned (G.at' 0) (across O) k i') ≤ 4*(μ*(16*(K*δ))) := by
  have hμ₀ : 0 ≤ μ := (normalizedHS_nonneg _).trans (hμ 0 0)
  have e : unwound K G O i' k-turned (G.at' 0) (across O) k i' = ∑ i, ∑ l, O i l*⁅G.at' 0 i i',(G.at' 0 l k)ᴴ⁆ := by
    rw [unwound,turned_apply,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    change _-(G.at' 0 l k)ᴴ*O i l*G.at' 0 i i' = _
    rw [← (hO i l l k).eq,Rotor.wheel',Ring.lie_def,Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
  have hc (i l : Fin 2) : ‖⁅G.at' 0 i i',(G.at' 0 l k)ᴴ⁆‖ ≤ 16*(K*δ) := by
    have k₁ : ⁅G.at' 0,scalar (G.at' 0 l k)ᴴ⁆ i i' = ⁅G.at' 0 i i',(G.at' 0 l k)ᴴ⁆ := by
      rw [Ring.lie_def,Matrix.sub_apply,mul_scalar,scalar_left,Ring.lie_def]
    rw [← k₁]
    exact (block_le _ i i').trans (rotor_adjoint hδ hδ₁ hK G l k).2
  rw [e]
  refine (hs_sum _ fun i => hs_sum _ fun l => ?_).trans (sum_four fun _ _ => le_rfl)
  exact (Scatter.hs_mul_right _ _).trans (mul_le_mul (hμ i l) (hc i l) (norm_nonneg _) hμ₀)

theorem turned_bounds {g Z : Block (Mat Ω)} (hg : ∀ i j, ‖g i j‖ ≤ 1) {N μ : ℝ} (hN : ∀ l i, ‖Z l i‖ ≤ N) (hμ : ∀ l i, normalizedHS (Z l i) ≤ μ) (j k : Fin 2) :
    ‖turned g Z j k‖ ≤ 4*N ∧ normalizedHS (turned g Z j k) ≤ 4*μ := by
  have hg' (i j : Fin 2) : ‖(g i j)ᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact hg i j
  have hN₀ : 0 ≤ N := (norm_nonneg _).trans (hN 0 0)
  rw [turned_apply]
  constructor
  · refine (norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun l _ => ?_).trans (sum_four fun _ _ => le_rfl)
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hg i k)).trans ((norm_mul_le _ _).trans ?_))
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg' l j)).trans (hN l i)
  · refine (hs_sum _ fun i => hs_sum _ fun l => ?_).trans (sum_four fun _ _ => le_rfl)
    refine (Scatter.hs_mul_right _ _).trans ((mul_le_of_le_one_right (normalizedHS_nonneg _) (hg i k)).trans ((Scatter.hs_mul_left _ _).trans ?_))
    exact (mul_le_of_le_one_left (normalizedHS_nonneg _) (hg' l j)).trans (hμ l i)

end Turned

section Step
variable {d m : ℕ} [NeZero d] {S₁ J₁ : Triple (Mat (Cfg d m))} {S₂ J₂ : Triple (Mat (Cfg d 1))} {J₀ : Triple (Mat (Cfg d m × Cfg d 1))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (h : ℕ) (C : ℝ)
  {η ξ : Bond d} {S : Cartesian (One d)} (β : ℝ)

/-- The rows of an empty list. -/
theorem short_nil {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {R : Registers Ω ι} {e : ℕ} {c : ℝ} (P : RegisterRows R d e c) (h n k : ℕ) : rowMatrix (P.short h n []) 0 k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RegisterRows.short_step h [] (Nat.zero_le k),ih]
    change (1 : Joint Ω d (n+1))*(1 : Joint Ω d (n+1))ᴴ*1 = 1
    rw [conjTranspose_one,Matrix.mul_one,Matrix.mul_one]

variable (hη : FlowPair η ξ S) (hS : Spins S S₁ S₂)
include hη hS

/-- The form of an observable at a cut after the insertion of registers. The list of new registers may be empty. -/
theorem list_insert (hC : 0 ≤ C) {e : ℕ} (hw : 2*((h+2)*e)+1 ≤ m) : ∃ A₀ : ℝ, 1 ≤ A₀ ∧
    ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {γ : ℝ} (P : RegisterRows R d e γ) {z : ℝ} {n : ℕ} {A T : List ι} (hAT : (A++T).Nodup),
      (A ≠ [] → RowField W₁ W₂ W 64 h C (R.rotor z A (List.nodup_append.mp hAT).1) (P.short h n A) ((h+2)*e)) →
      (T ≠ [] → RowField W₁ W₂ W 64 h C (R.rotor z T (List.nodup_append.mp hAT).2.1) (P.short h n T) ((h+2)*e)) →
      ∀ {c r ρ g : ℕ} {N μ a u P₀ κ : ℝ} {O : Fin 2 → Fin 2 → Mat Ω} {E Y : Joint Ω d (n+1)},
        CutForm 64 h η ξ S β (R.rotor z A (List.nodup_append.mp hAT).1) (P.short h n A) c r ρ g N μ a u P₀ O E Y →
        R.weight z A^h ≤ κ → (∀ i l, O i l ∈ R.commutant T) → R.Free T Y → r+m+2 ≤ ρ → ρ+(h+2)*e+m ≤ c → c+2+ρ+g+(h+2)*e ≤ n+1 →
        let O' : Fin 2 → Fin 2 → Mat Ω := fun i l => turned ((R.rotor z T (List.nodup_append.mp hAT).2.1).at' 0) (across O) l i
        ∃ E', turnBy (rowMatrix (P.short h n A) 0 (c-ρ)*rowMatrix (P.short h n T) 0 (c-ρ)) (turnBy (rowMatrix (P.short h n T) 0 (n+1))ᴴ Y) =
            carried O' (cutFlow η ξ S β Ω n c r)+E' ∧ E' ∈ box Ω d (n+1) (c-(ρ+(g+2*((h+2)*e)))) (c+2+(ρ+(g+2*((h+2)*e)))) ∧
          normalizedHS E' ≤ u+A₀^(ρ+g+(h+2)*e+1)*(a+(R.weight z T+κ)*μ) ∧ ‖E'‖ ≤ P₀+A₀*N := by
  obtain ⟨A₀,hA₀,H⟩ := form_insert W₁ W₂ W 64 h C β hη hS hC (by norm_num) hw
  obtain ⟨A₂,hA₂,h₂⟩ := field_commute W₁ W₂ W 64 h C hC (by norm_num)
  let w := (h+2)*e
  let q := 5000*(1+w*A₂)
  have hq₀ : 0 ≤ (w:ℝ)*A₂ := by positivity
  have hq : 1 ≤ q := by simp only [q]; linarith
  refine ⟨q*A₀,one_le_mul_of_one_le_of_one_le hq hA₀,fun {Ω ι} _ _ _ {R γ} P {z n A T} hAT FA FT {c r ρ g N μ a u P₀ κ O E Y} Z hκ hO hY hρ hc hn => ?_⟩
  obtain ⟨hA,hT,hAT'⟩ := List.nodup_append.mp hAT
  intro O'
  have hN : 0 ≤ N := (norm_nonneg _).trans (Z.entry 0 0)
  have hμ : 0 ≤ μ := (normalizedHS_nonneg _).trans (Z.size 0 0)
  have hAw := R.weight_nonneg z A
  have ha : 0 ≤ a := (wobble_nonneg 64 h hAw _ _).trans (Z.drift 0 0)
  have hκ₀ : 0 ≤ κ := (pow_nonneg hAw h).trans hκ
  have hsA : RowSystem (P.short h n A) w := (P.listRow (n+1) hA).system w
  have hδ : 0 ≤ R.weight z T := R.weight_nonneg z T
  by_cases hT₀ : T = []
  · subst hT₀
    have e₁ : O' = O := by
      funext i l
      change ((((R.rotor z [] hT).at' 0)ᴴ*across O*(R.rotor z [] hT).at' 0 : Block (Mat Ω))) l i = O i l
      rw [R.rotor_nil,conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
      rfl
    refine ⟨E,?_,box_mono (by omega) (by omega) Z.inside,Z.rest.trans (le_add_of_nonneg_right (by positivity)),Z.bound.trans (le_add_of_nonneg_right (by positivity))⟩
    rw [short_nil,short_nil,conjTranspose_one,Matrix.mul_one,turn_one,e₁]
    exact Z.form
  · have FT := FT hT₀
    have hδ₁ : R.weight z T ≤ 1 := FT.small
    let G := R.rotor z A hA
    let G' := R.rotor z T hT
    have hTA (i : ι) (hi : i ∈ T) : i ∉ A := fun hh => hAT' i hh i hi rfl
    have hAT₁ (i : ι) (hi : i ∈ A) : i ∉ T := fun hh => hAT' i hi i hh rfl
    have hE : R.Free T E := by
      have k₁ : E = turnBy (rowMatrix (P.short h n A) 0 (c-ρ)) Y-carried O (cutFlow η ξ S β Ω n c r) := by rw [Z.form]; abel
      rw [k₁]
      refine ((P.short_free h hA hTA (Nat.zero_le _)).turn hY).sub (Registers.Free.sum _ fun i _ => Registers.Free.sum _ fun l _ => ?_)
      exact (Registers.Free.aux (hO i l)).mul (Registers.Free.site _)
    have hν (i l : Fin 2) : normalizedHS (unwound 64 G' O i l-O' i l) ≤ 4*(μ*(16*(64*R.weight z T))) :=
      unwound_turned hδ hδ₁ (by norm_num) G' (fun i l a b => (R.rotor_both hT (hO i l) a b).2) Z.size i l
    have hb (i l : Fin 2) := turned_bounds (g:=G'.at' 0) (Z:=across O) (fun i j => G'.entry_norm i j) (fun l i => Z.entry i l) (fun l i => Z.size i l) l i
    have hdr (i l : Fin 2) : wobble 64 h G (O' i l) ≤ 4*a+4*κ*μ := by
      have k₁ : Rotor.drift (O' i l) (G.at' 0) ≤ 4*a := by
        refine drift_outer (fun i j => G'.entry_norm i j) (fun x y k l => ?_) (fun l i => ?_) l i
        · have k₁ : G'.at' 0 k l ∈ R.commutant A := R.rotor_commutant hT hAT₁ k l
          exact ⟨(R.rotor_both hA k₁ x y).1.symm,(R.rotor_both hA (R.commutant_star k₁) x y).1.symm⟩
        · exact (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hAw _) (normalizedHS_nonneg _))).trans (Z.drift i l)
      have k₂ : R.weight z A^h*normalizedHS (O' i l) ≤ κ*(4*μ) := mul_le_mul hκ (hb i l).2 (normalizedHS_nonneg _) hκ₀
      rw [wobble]
      linarith
    have c₁ : Commute (rowMatrix (P.short h n A) 0 (c-ρ-w)) (passage (P.short h n T) (c-ρ) (n+1)) :=
      P.passage_apart h hT (P.short_free h hA hTA (Nat.zero_le _)) (hsA.sites (Nat.zero_le _)) (by omega) (.inr (by omega))
    have c₂ : Commute (passage (P.short h n A) (c-ρ-w) (c-ρ)) (passage (P.short h n T) (c+2+ρ+g+w) (n+1)) :=
      P.passage_apart h hT (P.passage_free h hA hTA _ _) (hsA.passage_sites (by omega)) (by omega) (.inr (by omega))
    have c₃ : ∀ x y i l, Commute (passage (P.short h n T) x y) (auxHom Ω (Cfg d (n+1)) (O i l)) := by
      intro x y i l
      have k₁ (x : ℕ) := P.short_apart (n:=n) h T (Registers.Free.aux (hO i l)) (OnSites.aux (S:=∅) (O i l)) (Nat.zero_le x) (disjoint_empty_right _)
      exact ((k₁ y).mul_right (commute_adjoint (rowMatrix_unit 0 x).2 (k₁ x))).symm
    have c₄ : Commute (passage (P.short h n T) (c+2+ρ+g+w) (n+1)) E := (P.passage_apart h hT hE Z.inside (by omega) (.inr (by omega))).symm
    have hcom (F : Mat Ω) {v : ℝ} (hF : wobble 64 h G F ≤ v) : normalizedHS ⁅passage (P.short h n A) (c-ρ-w) (c-ρ),auxHom Ω (Cfg d (n+1)) F⁆ ≤ w*A₂*v := by
      by_cases hA₀ : A = []
      · have e₁ : passage (P.short h n A) (c-ρ-w) (c-ρ) = 1 := by rw [passage,hA₀,short_nil,short_nil,conjTranspose_one,Matrix.mul_one]
        rw [e₁,Ring.lie_def,Matrix.one_mul,Matrix.mul_one,sub_self,Size.hs.zero]
        exact mul_nonneg hq₀ ((wobble_nonneg 64 h hAw G F).trans hF)
      · have k₁ := (h₂ (FA hA₀) (by omega) (show m ≤ c-ρ-w by omega) (show c-ρ-w ≤ c-ρ by omega) (by omega)).2.1 F
        rw [show c-ρ-(c-ρ-w) = w by omega,← mul_assoc] at k₁
        exact k₁.trans (mul_le_mul_of_nonneg_left hF hq₀)
    obtain ⟨E',h₁,h₂,h₃,h₄⟩ := H hAw hsA FT Z hρ hc hn c₁ c₂ c₃ c₄ hν (fun i l => hcom _ (Z.drift i l)) (fun i l => hcom _ (hdr i l)) fun i l => (hb i l).1
    refine ⟨E',h₁,h₂,h₃.trans (add_le_add le_rfl ?_),h₄.trans (add_le_add le_rfl ?_)⟩
    · have k₁ : q*A₀^(ρ+g+w+1) ≤ (q*A₀)^(ρ+g+w+1) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hq (by omega)) (by positivity)
      have k₂ : 0 ≤ R.weight z T*μ := by positivity
      have k₃ : 0 ≤ κ*μ := by positivity
      have k₄ : w*A₂*a+w*A₂*(4*a+4*κ*μ)+R.weight z T*μ+4*(μ*(16*(64*R.weight z T))) ≤ q*(a+(R.weight z T+κ)*μ) := by
        have y₁ : 0 ≤ (w:ℝ)*A₂*a := by positivity
        have y₂ : 0 ≤ (w:ℝ)*A₂*(κ*μ) := by positivity
        have y₃ : 0 ≤ (w:ℝ)*A₂*(R.weight z T*μ) := by positivity
        have e₁ : q*(a+(R.weight z T+κ)*μ) = 5000*a+5000*(R.weight z T*μ)+5000*(κ*μ)+5000*(w*A₂*a)+5000*(w*A₂*(R.weight z T*μ))+5000*(w*A₂*(κ*μ)) := by
          simp only [q]
          ring
        rw [e₁]
        linarith
      calc A₀^(ρ+g+w+1)*(w*A₂*a+w*A₂*(4*a+4*κ*μ)+R.weight z T*μ+4*(μ*(16*(64*R.weight z T)))) ≤ A₀^(ρ+g+w+1)*(q*(a+(R.weight z T+κ)*μ)) :=
            mul_le_mul_of_nonneg_left k₄ (by positivity)
        _ = q*A₀^(ρ+g+w+1)*(a+(R.weight z T+κ)*μ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right k₁ (by positivity)
    · have k₁ : 5*(A₀*N) ≤ q*(A₀*N) := mul_le_mul_of_nonneg_right (by simp only [q]; linarith) (by positivity)
      calc A₀*(N+4*N) = 5*(A₀*N) := by ring
        _ ≤ _ := k₁
        _ = _ := by ring

omit [NeZero d] hη hS in
/-- The operators on the registers after the insertion and the change of the order. -/
def _root_.Kpz.ThermalCorrected.Registers.next {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (R : Registers Ω ι) (X : Network HalfSpin.rows) (z : ℝ) (A T : List ι) (hT : T.Nodup)
    (O : Fin 2 → Fin 2 → Mat Ω) (i l : Fin 2) : Mat Ω := (R.sort X A T)ᴴ*turned ((R.rotor z T hT).at' 0) (across O) l i*R.sort X A T

/-- The form of an observable at a cut after one term of an average over the registers of a block. -/
theorem list_step (hC : 0 ≤ C) {e : ℕ} (hw : 2*((h+2)*e)+1 ≤ m) : ∃ A₀ : ℝ, 1 ≤ A₀ ∧
    ∀ {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] {R : Registers Ω ι} {γ : ℝ} (P : RegisterRows R d e γ) {z : ℝ} {X : Network HalfSpin.rows}, X.u = z⁻¹ →
      ∀ {n : ℕ} {H T A : List ι} (hD : (H++(T++A)).Nodup) (hA : A.Nodup) (hT : T.Nodup),
      (A ≠ [] → RowField W₁ W₂ W 64 h C (R.rotor z A hA) (P.short h n A) ((h+2)*e)) → (T ≠ [] → RowField W₁ W₂ W 64 h C (R.rotor z T hT) (P.short h n T) ((h+2)*e)) →
      R.weight z T ≤ 1 → P.load T ≤ 1 → ∀ {c r ρ g : ℕ} {N μ a u P₀ κ ε : ℝ} {O : Fin 2 → Fin 2 → Mat Ω} {E Y : Joint Ω d (n+1)},
        CutForm 64 h η ξ S β (R.rotor z A hA) (P.short h n A) c r ρ g N μ a u P₀ O E Y → R.weight z A^h ≤ κ → R.weight z (H++(T++A))^h ≤ κ →
        (∀ L : List ι, (∀ i ∈ L, i ∉ A) → (∀ i l, O i l ∈ R.commutant L) ∧ R.Free L Y) →
        ‖rowMatrix (P.short h n (H++(T++A))) 0 (c-ρ)*auxHom Ω (Cfg d (n+1)) (R.sort X A T)ᴴ-
          auxHom Ω (Cfg d (n+1)) (R.sort X A T)ᴴ*(rowMatrix (P.short h n H) 0 (c-ρ)*(rowMatrix (P.short h n A) 0 (c-ρ)*rowMatrix (P.short h n T) 0 (c-ρ)))‖ ≤ ε →
        r+m+2 ≤ ρ → ρ+(h+2)*e+m ≤ c → c+2+ρ+g+(h+2)*e ≤ n+1 →
        ∃ E' Y', CutForm 64 h η ξ S β (R.rotor z (H++(T++A)) hD) (P.short h n (H++(T++A))) c r ρ (g+3*((h+2)*e)) (4*N) (4*μ) (4*a+(5120*R.weight z T+4*κ)*μ)
            (u+A₀^(ρ+g+(h+2)*e+1)*(a+(R.weight z T+κ)*μ)) (P₀+A₀*N) (R.next X z A T hT O) E' Y' ∧
          (∀ L : List ι, (∀ i ∈ L, i ∉ H++(T++A)) → (∀ i l, R.next X z A T hT O i l ∈ R.commutant L) ∧ R.Free L Y') ∧
          ‖Y'-turnBy (auxHom Ω (Cfg d (n+1)) (R.sort X A T)ᴴ) (turnBy (P.list (n+1) T 0 (n+1) : Joint Ω d (n+1))ᴴ Y)‖ ≤ (2*ε+4*(n+1 : ℕ)*P.load T^(h+1))*‖Y‖ := by
  obtain ⟨A₀,hA₀,K⟩ := list_insert W₁ W₂ W h C β hη hS hC hw
  refine ⟨A₀,hA₀,fun {Ω ι} _ _ _ {R γ} P {z X} hX {n H T A} hD hA hT FA FT hwT hlT {c r ρ g N μ a u P₀ κ ε O E Y} Z hκ hκ' hfree hr hρ hc hn => ?_⟩
  obtain ⟨hH,hTA',hHTA⟩ := List.nodup_append.mp hD
  have hAT : (A++T).Nodup := List.perm_append_comm.nodup_iff.mp hTA'
  have hAT' := (List.nodup_append.mp hAT).2.2
  have hTA (i : ι) (hi : i ∈ T) : i ∉ A := fun hh => hAT' i hh i hi rfl
  have hHA (i : ι) (hi : i ∈ H) : i ∉ A := fun hh => hHTA i hi i (List.mem_append_right _ hh) rfl
  have hHT (i : ι) (hi : i ∈ H) : i ∉ T := fun hh => hHTA i hi i (List.mem_append_left _ hh) rfl
  have hN : 0 ≤ N := (norm_nonneg _).trans (Z.entry 0 0)
  let w := (h+2)*e
  let G' := R.rotor z T hT
  let s := R.sort X A T
  have hs : sᴴ*s = 1 := R.sort_unit X hTA
  have hs' : s*sᴴ = 1 := mul_eq_one_comm.mp hs
  have hv : sᴴᴴ*sᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact hs'
  let O' : Fin 2 → Fin 2 → Mat Ω := fun i l => turned (G'.at' 0) (across O) l i
  obtain ⟨E₁,h₁,h₂,h₃,h₄⟩ := K P hAT FA FT Z hκ (hfree T hTA).1 (hfree T hTA).2 hρ hc hn
  have hturned {L : List ι} (hLA : ∀ i ∈ L, i ∉ A) (hLT : ∀ i ∈ L, i ∉ T) (i l : Fin 2) : O' i l ∈ R.commutant L := by
    intro x hx F
    change Commute _ (turned (G'.at' 0) (across O) l i)
    rw [turned_apply]
    refine Commute.sum_right _ _ _ fun i' _ => Commute.sum_right _ _ _ fun l' _ => ?_
    have k₁ := R.rotor_commutant (z:=z) hT hLT
    exact R.commutant_mul (R.commutant_mul (R.commutant_star (k₁ l' l)) ((hfree L hLA).1 i' l')) (k₁ i' i) x hx F
  have hrow (T : Steps (Joint Ω d (n+1))) (x : ℕ) : (rowMatrix T 0 x : Joint Ω d (n+1))*(rowMatrix T 0 x)ᴴ = 1 ∧ (rowMatrix T 0 x)ᴴ*(rowMatrix T 0 x : Joint Ω d (n+1)) = 1 :=
    rowMatrix_unit 0 x
  let Y₁ := turnBy (rowMatrix (P.short h n T) 0 (n+1))ᴴ Y
  have hY₁ {L : List ι} (hLA : ∀ i ∈ L, i ∉ A) (hLT : ∀ i ∈ L, i ∉ T) : R.Free L Y₁ := (P.short_free h hT hLT (Nat.zero_le _)).star.turn (hfree L hLA).2
  have hE₁ {L : List ι} (hLA : ∀ i ∈ L, i ∉ A) (hLT : ∀ i ∈ L, i ∉ T) : R.Free L E₁ := by
    have k₁ : E₁ = turnBy (rowMatrix (P.short h n A) 0 (c-ρ)*rowMatrix (P.short h n T) 0 (c-ρ)) Y₁-carried O' (cutFlow η ξ S β Ω n c r) := by rw [h₁]; abel
    rw [k₁]
    refine (((P.short_free h hA hLA (Nat.zero_le _)).mul (P.short_free h hT hLT (Nat.zero_le _))).turn (hY₁ hLA hLT)).sub (Registers.Free.sum _ fun i _ => Registers.Free.sum _ fun l _ => ?_)
    exact (Registers.Free.aux (hturned hLA hLT i l)).mul (Registers.Free.site _)
  have hb (i l : Fin 2) := turned_bounds (g:=G'.at' 0) (Z:=across O) (fun i j => G'.entry_norm i j) (fun l i => Z.entry i l) (fun l i => Z.size i l) l i
  have hnext (i l : Fin 2) : turnBy sᴴ (O' i l) = R.next X z A T hT O i l := by rw [turnBy,conjTranspose_conjTranspose]; rfl
  have hM : (rowMatrix (P.short h n A) 0 (c-ρ)*rowMatrix (P.short h n T) 0 (c-ρ))ᴴ*(rowMatrix (P.short h n A) 0 (c-ρ)*rowMatrix (P.short h n T) 0 (c-ρ)) = 1 := by
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc _ (rowMatrix (P.short h n A) 0 (c-ρ)),(hrow _ _).2,Matrix.one_mul,(hrow _ _).2]
  have ha : ∀ i l, wobble 64 h (R.rotor z (H++(T++A)) hD) (turnBy sᴴ (O' i l)) ≤ 4*a+(5120*R.weight z T+4*κ)*μ := by
    intro i l
    have k₁ : Rotor.drift (turnBy sᴴ (O' i l)) ((R.rotor z (H++(T++A)) hD).at' 0) ≤ 4*a+80*(64*R.weight z T)*μ := by
      rw [turnBy,conjTranspose_conjTranspose]
      refine (R.drift_reorder hX hD (hturned hHA hHT i l)).trans (R.drift_insert hAT hwT (fun l i => (hfree T hTA).1 i l) (fun l i => ?_) (fun l i => Z.size i l) l i)
      exact (le_add_of_nonneg_right (mul_nonneg (pow_nonneg (R.weight_nonneg z A) _) (normalizedHS_nonneg _))).trans (Z.drift i l)
    have k₂ : R.weight z (H++(T++A))^h*normalizedHS (turnBy sᴴ (O' i l)) ≤ κ*(4*μ) := by
      rw [hs_turn hv]
      exact mul_le_mul hκ' (hb i l).2 (normalizedHS_nonneg _) ((pow_nonneg (R.weight_nonneg z A) h).trans hκ)
    rw [wobble]
    linarith
  have d₁ : Commute (rowMatrix (P.short h n H) 0 (c-(ρ+(g+2*w)))) E₁ :=
    (P.short_apart h H (hE₁ hHA hHT) h₂ (Nat.zero_le _) (RegisterRows.between_apart (.inl le_rfl))).symm
  have d₂ (i l : Fin 2) : Commute (rowMatrix (P.short h n H) 0 (c-ρ)) (auxHom Ω (Cfg d (n+1)) (O' i l)) :=
    (P.short_apart (n:=n) h H (Registers.Free.aux (hturned hHA hHT i l)) (OnSites.aux (S:=∅) (O' i l)) (Nat.zero_le _) (disjoint_empty_right _)).symm
  obtain ⟨E₂,Y₂,h₅,h₆,h₇⟩ := form_reorder (R.rotor z (H++(T++A)) hD) ((P.listRow (n+1) hH).system w) hM h₁ h₂ (by omega) (by omega) (by omega) d₁ d₂ hv hr
    (fun i l => (hb i l).1) (fun i l => (hb i l).2) ha h₃ h₄
  have hform : (fun i l => turnBy sᴴ (O' i l)) = R.next X z A T hT O := by funext i l; exact hnext i l
  rw [hform] at h₅
  refine ⟨E₂,Y₂,?_,fun L hL => ?_,?_⟩
  · rwa [show g+3*w = g+2*w+w by ring]
  · have hLA (i : ι) (hi : i ∈ L) : i ∉ A := fun hh => hL i hi (List.mem_append_right _ (List.mem_append_right _ hh))
    have hLT (i : ι) (hi : i ∈ L) : i ∉ T := fun hh => hL i hi (List.mem_append_right _ (List.mem_append_left _ hh))
    have hLH (i : ι) (hi : i ∈ L) : i ∉ H := fun hh => hL i hi (List.mem_append_left _ hh)
    have k₁ : s ∈ R.commutant L := R.sort_commutant hLA hLT
    have k₂ (i l : Fin 2) : R.next X z A T hT O i l ∈ R.commutant L := R.commutant_mul (R.commutant_mul (R.commutant_star k₁) (hturned hLA hLT i l)) k₁
    refine ⟨k₂,?_⟩
    have k₃ : Y₂ = turnBy (rowMatrix (P.short h n (H++(T++A))) 0 (c-ρ))ᴴ (carried (R.next X z A T hT O) (cutFlow η ξ S β Ω n c r)+E₂) := by
      rw [← h₅.form,turnBy_remove (hrow _ _).2]
    rw [k₃,h₇]
    refine (P.short_free h hD hL (Nat.zero_le _)).star.turn ((Registers.Free.sum _ fun i _ => Registers.Free.sum _ fun l _ => ?_).add ?_)
    · exact (Registers.Free.aux (k₂ i l)).mul (Registers.Free.site _)
    · exact (Registers.Free.aux (R.commutant_star k₁)).turn ((P.passage_free h hH hLH _ _).turn (hE₁ hLA hLT))
  · have hu : (auxHom Ω (Cfg d (n+1)) sᴴ)ᴴ*auxHom Ω (Cfg d (n+1)) sᴴ = 1 := by
      rw [conjTranspose_auxHom,← map_mul,hv,map_one]
    have hl := RegisterEnds.short_near (P:=P) (n:=n) hT h hlT
    have k₁ : ‖Y₁‖ = ‖Y‖ := turnBy_norm_eq (by rw [conjTranspose_conjTranspose]; exact (hrow _ _).1) Y
    have hLu := RegisterEnds.list_unit (P:=P) (n:=n) T 0 (n+1)
    have k₂ : ‖turnBy (auxHom Ω (Cfg d (n+1)) sᴴ) Y₁-turnBy (auxHom Ω (Cfg d (n+1)) sᴴ) (turnBy (P.list (n+1) T 0 (n+1) : Joint Ω d (n+1))ᴴ Y)‖ ≤
        2*(2*(n+1 : ℕ)*P.load T^(h+1))*‖Y‖ := by
      rw [← turnBy_sub,turnBy_norm_eq hu]
      refine (turn_change (by rw [conjTranspose_conjTranspose]; exact (hrow _ _).1) (by rw [conjTranspose_conjTranspose]; exact hLu.1)).trans ?_
      rw [← conjTranspose_sub,l2_opNorm_conjTranspose]
      gcongr
    rw [k₁] at h₆
    calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (turnBy (auxHom Ω (Cfg d (n+1)) sᴴ) Y₁) _
      _ ≤ _ := add_le_add h₆ k₂
      _ = _ := by ring

end Step
end Kpz.ThermalCorrected
