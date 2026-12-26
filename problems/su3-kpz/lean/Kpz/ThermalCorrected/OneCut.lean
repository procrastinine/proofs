import Kpz.ThermalCorrected.Carried
import Kpz.ThermalCorrected.WaveExchange

/-!
# One cut of a chain

An observable that is a sum of averaged currents with operators on the registers is almost orthogonal to the past and to the future of its cut. The remainders are
bounded by the size of the commutators of these operators with the entries of the rotor.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

variable {d : ℕ} [NeZero d]

theorem sideBox_mul {α : Type} [Fintype α] [DecidableEq α] {n c : ℕ} {b : Bool} {X Y : Joint α d (n+1)} (hX : X ∈ sideBox α d n b c) (hY : Y ∈ sideBox α d n b c) :
    X*Y ∈ sideBox α d n b c := by
  cases b
  · exact OnSites.mul (S:=between (n+1) c (n+1)) hX hY
  · exact OnSites.mul (S:=between (n+1) 0 c) hX hY

theorem sideBox_star {α : Type} [Fintype α] [DecidableEq α] {n c : ℕ} {b : Bool} {X : Joint α d (n+1)} (hX : X ∈ sideBox α d n b c) : Xᴴ ∈ sideBox α d n b c := by
  cases b
  · exact OnSites.star (S:=between (n+1) c (n+1)) hX
  · exact OnSites.star (S:=between (n+1) 0 c) hX

/-- A sum of averaged currents, in the coordinates of a row on the same side, is almost orthogonal to the operators on this side of the cut. -/
theorem main_orthogonal {η ξ : Bond d} {S : Cartesian (One d)} (hη : FlowPair η ξ S) (β B : ℝ) (m : ℕ) {q : ℝ} (hq : 2 ≤ q) : ∃ C : ℝ, 0 < C ∧
    ∀ {n c R x w : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {T : Steps (Joint α d (n+1))}, RowSystem T w → ∀ {b : Bool} {E V : Joint α d (n+1)} {τ N : ℝ},
      EndEnergy η T b m B τ E V → m+2*R+2 ≤ c → c+2*R+4+m ≤ n+1 → x ≤ n+1 → (if b then x+(R+1) ≤ c else c+2+R+1+w ≤ x) →
      ∀ O : Fin 2 → Fin 2 → Mat α, (∀ i l, ‖O i l‖ ≤ N) → ∀ F, InSide T b (c+1) F →
        ‖gibbs E β (Fᴴ*turnBy (rowMatrix T 0 x)ᴴ (carried O (cutFlow η ξ S β α n c R)))‖ ≤ C*N*((1/q)^R+τ)*‖F‖ := by
  obtain ⟨C₁,hC₁,h₁⟩ := hη.orthogonal β B m hq
  obtain ⟨C₂,hC₂,h₂⟩ := flow_bounds η ξ S β
  refine ⟨4*C₁+8*|β| *(4*C₂),by positivity,fun {n c R x w α} _ _ _ {T} hT {b E V τ N} hE hc hn hx hside O hO F hF => ?_⟩
  let P : Joint α d (n+1) := rowMatrix T 0 x
  let A := carried O (cutFlow η ξ S β α n c R)
  let W := sideRow T b
  let K := cutEnergy η α V
  have hN : 0 ≤ N := (norm_nonneg _).trans (hO 0 0)
  have hτ : 0 ≤ τ := (norm_nonneg _).trans hE.near
  have hW := sideRow_unit T b
  have hP : P*Pᴴ = 1 ∧ Pᴴ*P = 1 := rowMatrix_unit 0 x
  have hP' : Pᴴ*Pᴴᴴ = 1 ∧ Pᴴᴴ*Pᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact ⟨hP.2,hP.1⟩
  have hK : Kᴴ = K := cutEnergy_herm η hE.term
  have hc' : c+2 ≤ n+1 := by omega
  let U := W*Pᴴ
  have hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1 := by
    constructor
    · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc Pᴴ,hP.2,Matrix.one_mul,hW.1]
    · rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc Wᴴ,hW.2,Matrix.one_mul,hP.1]
  have hUs : ∃ a e : ℕ, U ∈ box α d (n+1) a e ∧ (e ≤ c-(R+1) ∨ c+2+R+1 ≤ a) ∧ U ∈ sideBox α d n b (c+1) := by
    cases b
    · have k₁ : U ∈ box α d (n+1) (x-w) (n+1) := hT.passage_sites hx
      simp only [Bool.false_eq_true,ite_false] at hside
      exact ⟨x-w,n+1,k₁,.inr (by omega),box_mono (by omega) le_rfl k₁⟩
    · have k₁ : U ∈ box α d (n+1) 0 x := by
        change 1*Pᴴ ∈ _
        rw [Matrix.one_mul]
        exact OnSites.star (hT.sites (Nat.zero_le x))
      simp only [ite_true] at hside
      exact ⟨0,x,k₁,.inl (by omega),box_mono le_rfl (by omega) k₁⟩
  obtain ⟨a,e,hU₁,hae,hU₂⟩ := hUs
  have hA : ‖A‖ ≤ 4*(N*C₂) := carried_norm hO fun i l => (h₂ hc' i l).1
  have hturn : turnBy W (turnBy Pᴴ A) = ∑ i, ∑ l, turnBy U (auxHom α (Cfg d (n+1)) (O i l))*cutFlow η ξ S β α n c R i l := by
    rw [turnBy_comp]
    exact carried_side hc' hU₁ hae hU O
  have hF' : turnBy W F ∈ sideBox α d n b (c+1) := inSide_iff.mp hF
  have hmain : ‖gibbs K β (turnBy W (Fᴴ*turnBy Pᴴ A))‖ ≤ 4*(C₁*(1/q)^R*(‖F‖*N)) := by
    rw [turnBy_mul hW.2,turnBy_star,hturn,Matrix.mul_sum]
    have k₁ (i l : Fin 2) : ‖gibbs K β ((turnBy W F)ᴴ*(turnBy U (auxHom α (Cfg d (n+1)) (O i l))*cutFlow η ξ S β α n c R i l))‖ ≤ C₁*(1/q)^R*(‖F‖*N) := by
      have k₂ : turnBy U (auxHom α (Cfg d (n+1)) (O i l)) ∈ sideBox α d n b (c+1) := by
        cases b
        · exact turn_box hU₂ (OnSites.aux _)
        · exact turn_box hU₂ (OnSites.aux _)
      rw [← Matrix.mul_assoc]
      refine (h₁ hE.term hE.sites hE.norm (sideBox_mul (sideBox_star hF') k₂) hc hn i l).trans ?_
      have hq' : (0:ℝ) ≤ (1/q)^R := by positivity
      refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (by positivity)
      rw [l2_opNorm_conjTranspose,turnBy_norm_eq hW.2,turnBy_norm_eq hU.2]
      exact mul_le_mul_of_nonneg_left ((aux_norm_le _).trans (hO i l)) (norm_nonneg _)
    have k₃ (f : Fin 2 → Joint α d (n+1)) : gibbs K β (∑ i, f i) = ∑ i, gibbs K β (f i) := by simp only [Fin.sum_univ_two,gibbs_add]
    rw [k₃]
    refine (norm_sum_le_of_le _ fun i _ => ?_).trans (sum_four fun _ _ => le_rfl)
    rw [Matrix.mul_sum,k₃]
    exact norm_sum_le_of_le _ fun l _ => k₁ i l
  have htr := gibbs_transport hE.herm hK hW.2 hW.1 hE.near (β:=β) (Fᴴ*turnBy Pᴴ A)
  have hX : ‖Fᴴ*turnBy Pᴴ A‖ ≤ ‖F‖*(4*(N*C₂)) := by
    refine (norm_mul_le _ _).trans ?_
    rw [l2_opNorm_conjTranspose,turnBy_norm_eq hP'.2]
    exact mul_le_mul_of_nonneg_left hA (norm_nonneg _)
  have k₄ := norm_le_norm_sub_add (gibbs E β (Fᴴ*turnBy Pᴴ A)) (gibbs K β (turnBy W (Fᴴ*turnBy Pᴴ A)))
  have k₅ : 8*(|β| *τ)*‖Fᴴ*turnBy Pᴴ A‖ ≤ 8*(|β| *τ)*(‖F‖*(4*(N*C₂))) := mul_le_mul_of_nonneg_left hX (by positivity)
  refine (k₄.trans (add_le_add (htr.trans k₅) hmain)).trans ?_
  have hF₀ := norm_nonneg F
  have hq' : (0:ℝ) ≤ (1/q)^R := by positivity
  have z₁ : 0 ≤ C₁*N*τ*‖F‖ := by positivity
  have z₂ : 0 ≤ |β| *C₂*N*(1/q)^R*‖F‖ := by positivity
  nlinarith

/-- The constants of long rows and of averages, as one power. -/
theorem price_power {b : ℝ} (hb : 0 ≤ b) {R ρ : ℕ} (hR : R ≤ ρ) : ((2*ρ+2 : ℕ):ℝ)*((2*R+3 : ℕ)+1)*Real.exp (2*(((2*R+3 : ℕ):ℝ)*b)) ≤ (8*Real.exp (6*b))^(ρ+1) := by
  have h₁ : ((2*ρ+2 : ℕ):ℝ) ≤ 2^(ρ+1) := by
    have : 2*ρ+2 ≤ 2^(ρ+1) := by
      have := Nat.lt_two_pow_self (n:=ρ)
      rw [pow_succ]
      omega
    exact_mod_cast this
  have h₂ : ((2*R+3 : ℕ):ℝ)+1 ≤ 4^(ρ+1) := by
    have h : 2*R+3+1 ≤ 4^(ρ+1) := by
      have k₁ := Nat.lt_two_pow_self (n:=ρ+1)
      have k₂ : (4:ℕ)^(ρ+1) = 2^(ρ+1)*2^(ρ+1) := by rw [← mul_pow]; norm_num
      have k₃ : 2 ≤ 2^(ρ+1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n:=ρ); omega
      rw [k₂]
      nlinarith
    exact_mod_cast h
  have h₃ : Real.exp (2*(((2*R+3 : ℕ):ℝ)*b)) ≤ (Real.exp (6*b))^(ρ+1) := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have k₁ : ((2*R+3 : ℕ):ℝ) ≤ 3*(ρ+1 : ℕ) := by exact_mod_cast (by omega : 2*R+3 ≤ 3*(ρ+1))
    nlinarith
  rw [show (8*Real.exp (6*b)) = 2*4*Real.exp (6*b) by ring,mul_pow,mul_pow]
  gcongr

theorem hs_turn {ι : Type} [Fintype ι] [DecidableEq ι] {U : Mat ι} (h : Uᴴ*U = 1) (X : Mat ι) : normalizedHS (turnBy U X) = normalizedHS X := by
  have h₁ := normalizedHS_conj (U:=Uᴴ) (by rwa [conjTranspose_conjTranspose]) X
  rwa [conjTranspose_conjTranspose] at h₁

section Window
variable {m : ℕ} {S₁ J₁ : Triple (Mat (Cfg d m))} {S₂ J₂ : Triple (Mat (Cfg d 1))} {J₀ : Triple (Mat (Cfg d m × Cfg d 1))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (K : ℝ) (h : ℕ) (C : ℝ)
  (η ξ : Bond d) (S : Cartesian (One d)) (β : ℝ)

/-- An observable at a cut that is a sum of averaged currents with operators on the registers, up to a remainder near the cut. -/
structure CutForm {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} (G : Rotor α K δ) (T : Steps (Joint α d (n+1))) (c R ρ g : ℕ) (N μ a e P : ℝ)
    (O : Fin 2 → Fin 2 → Mat α) (E Y : Joint α d (n+1)) : Prop where
  form : turnBy (rowMatrix T 0 (c-ρ)) Y = carried O (cutFlow η ξ S β α n c R)+E
  inside : E ∈ box α d (n+1) (c-(ρ+g)) (c+2+(ρ+g))
  entry : ∀ i l, ‖O i l‖ ≤ N
  size : ∀ i l, normalizedHS (O i l) ≤ μ
  drift : ∀ i l, wobble K h G (O i l) ≤ a
  rest : normalizedHS E ≤ e
  bound : ‖E‖ ≤ P

variable {η ξ S} (hη : FlowPair η ξ S) (hS : Spins S S₁ S₂)
include hη hS

/-- The remainders on both sides of a cut. -/
theorem remainders (hC : 0 ≤ C) (hK : 0 ≤ K) {w : ℕ} (hw : 2*w+1 ≤ m) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} {G : Rotor α K δ} {T : Steps (Joint α d (n+1))}, RowField W₁ W₂ W K h C G T w →
      ∀ {c R ρ g : ℕ} {N μ a e P : ℝ} {O : Fin 2 → Fin 2 → Mat α} {E Y : Joint α d (n+1)}, CutForm K h η ξ S β G T c R ρ g N μ a e P O E Y →
        R+m+2 ≤ ρ → ρ+m ≤ c → c+2+ρ ≤ n+1 → ∀ b : Bool, ∃ (O' : Fin 2 → Fin 2 → Mat α) (Q : Joint α d (n+1)),
          Y-Q = turnBy (rowMatrix T 0 (if b then c-ρ else c+2+ρ))ᴴ (carried O' (cutFlow η ξ S β α n c R)) ∧ (∀ i l, ‖O' i l‖ ≤ 4*N) ∧
          normalizedHS Q ≤ e+A^(ρ+1)*(a+δ*μ) ∧ ‖Q‖ ≤ A*N+P ∧
          turnBy (rowMatrix T 0 (c+1)) Q ∈ box α d (n+1) (c-(ρ+g+w)) (c+2+(ρ+g+w)) := by
  obtain ⟨A₁,hA₁,h₁⟩ := mean_turn β W₁ W₂ W K h C hη.thermal hη.physical hS hC hK hw
  obtain ⟨A₂,hA₂,h₂⟩ := field_commute W₁ W₂ W K h C hC hK
  obtain ⟨B,hB,h₃⟩ := flow_bounds η ξ S β
  let b₀ := |β| * ‖η.h‖
  have hb₀ : 0 ≤ b₀ := by positivity
  let D := 8*Real.exp (6*b₀)
  have hD : 1 ≤ D := by
    have := Real.one_le_exp (by positivity : 0 ≤ 6*b₀)
    simp only [D]
    linarith
  let A := (1+4*(A₂*B)+4*A₁)*D+20*B
  have hA : 1 ≤ A ∧ (1+4*(A₂*B)+4*A₁)*D ≤ A ∧ 20*B ≤ A := by
    have k₀ : 0 ≤ 4*(A₂*B)+4*A₁ := by positivity
    have k₁ : 1 ≤ (1+4*(A₂*B)+4*A₁)*D := one_le_mul_of_one_le_of_one_le (by linarith) hD
    simp only [A]
    refine ⟨?_,?_,?_⟩ <;> linarith
  refine ⟨A,hA.1,fun {n α} _ _ _ {δ G T} F {c R ρ g N μ a e P O E Y} Z hρ hc hn b => ?_⟩
  have hT := F.rows
  have hδ := F.pos
  have hN : 0 ≤ N := (norm_nonneg _).trans (Z.entry 0 0)
  have hμ : 0 ≤ μ := (normalizedHS_nonneg _).trans (Z.size 0 0)
  have ha : 0 ≤ a := (wobble_nonneg K h hδ.le G _).trans (Z.drift 0 0)
  let J := cutFlow η ξ S β α n c R
  have hJ := h₃ (n:=n) (c:=c) (R:=R) (α:=α) (by omega)
  let y := c-ρ
  let z := c+2+ρ
  have hrow (x : ℕ) : (rowMatrix T 0 x : Joint α d (n+1))*(rowMatrix T 0 x)ᴴ = 1 ∧ (rowMatrix T 0 x)ᴴ*(rowMatrix T 0 x : Joint α d (n+1)) = 1 := rowMatrix_unit 0 x
  have hback (x : ℕ) (X : Joint α d (n+1)) : turnBy (rowMatrix T 0 x)ᴴ (turnBy (rowMatrix T 0 x) X) = X := turnBy_remove (hrow x).2 X
  have hback' (x : ℕ) (X : Joint α d (n+1)) : turnBy (rowMatrix T 0 x) (turnBy (rowMatrix T 0 x)ᴴ X) = X := turnBy_restore (hrow x).1 X
  have hpass (x x' : ℕ) (X : Joint α d (n+1)) : turnBy (rowMatrix T 0 x') (turnBy (rowMatrix T 0 x)ᴴ X) = turnBy (passage T x x') X := turnBy_comp _ _ _
  have hD₀ : 0 ≤ D := by linarith
  have hone : 0 ≤ A^(ρ+1)*(a+δ*μ) := by have := hA.1; positivity
  have hcar : carried O J ∈ box α d (n+1) (c-(ρ+g)) (c+2+(ρ+g)) := carried_box O fun i l => box_mono (by omega) (by omega) (hJ i l).2
  have hYn : ‖Y‖ ≤ 4*(N*B)+P := by
    rw [← turnBy_norm_eq (hrow y).2 Y,Z.form]
    exact (norm_add_le _ _).trans (add_le_add (carried_norm Z.entry fun i l => (hJ i l).1) Z.bound)
  have hq : passage T y (c+1) ∈ box α d (n+1) (c-(ρ+g+w)) (c+2+(ρ+g+w)) := box_mono (by omega) (by omega) (hT.passage_sites (show y ≤ c+1 by omega))
  cases b
  · let q := passage T y z
    have hqu : q*qᴴ = 1 ∧ qᴴ*q = 1 := passage_unit y z
    let O' : Fin 2 → Fin 2 → Mat α := fun i' k => ∑ i, ∑ l, O i l*G.wheel i l i' k
    have hO' (i l : Fin 2) : ‖O' i l‖ ≤ 4*N := by
      refine (norm_sum_le_of_le _ fun i' _ => norm_sum_le_of_le _ fun k _ => ?_).trans (sum_four (f:=fun _ _ => N) fun _ _ => le_rfl)
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (G.wheel_norm i' k i l)).trans (Z.entry i' k))
    have hcar' : carried O' J ∈ box α d (n+1) (c-(ρ+g)) (c+2+(ρ+g)) := carried_box O' fun i l => box_mono (by omega) (by omega) (hJ i l).2
    let Q := Y-turnBy (rowMatrix T 0 z)ᴴ (carried O' J)
    have hYq (x : ℕ) : turnBy (rowMatrix T 0 x) Y = turnBy (passage T y x) (carried O J+E) := by rw [← Z.form,← hpass,hback]
    refine ⟨O',Q,sub_sub_cancel _ _,hO',?_,?_,?_⟩
    · have k₁ : turnBy (rowMatrix T 0 z) Q = turnBy q (carried O J)-carried O' J+turnBy q E := by
        simp only [Q]
        rw [turnBy_sub,hback',hYq,turnBy_add]
        abel
      have hlen : z-y = 2*ρ+2 := by simp only [z,y]; omega
      have hcard : ((around n c R).card : ℝ) ≤ ((2*R+3 : ℕ):ℝ) := by exact_mod_cast around_card n c R
      let p₀ : ℝ := D^(ρ+1)
      have hprice := price_power hb₀ (show R ≤ ρ by omega)
      have hexp : 1 ≤ Real.exp (2*(((2*R+3 : ℕ):ℝ)*b₀)) := Real.one_le_exp (by positivity)
      have hp₁ : ((2*ρ+2 : ℕ):ℝ) ≤ p₀ := by
        refine le_trans ?_ hprice
        have e₁ : (1:ℝ) ≤ ((2*R+3 : ℕ):ℝ)+1 := by linarith [(Nat.cast_nonneg (2*R+3) : (0:ℝ) ≤ ((2*R+3 : ℕ):ℝ))]
        calc ((2*ρ+2 : ℕ):ℝ) = ((2*ρ+2 : ℕ):ℝ)*1*1 := by ring
          _ ≤ _ := by gcongr
      have ha' (i l : Fin 2) : normalizedHS ⁅q,auxHom α (Cfg d (n+1)) (O i l)⁆ ≤ p₀*(A₂*a) := by
        refine ((h₂ F (by omega) (show m ≤ y by omega) (show y ≤ z by omega) hn).2.1 (O i l)).trans ?_
        rw [hlen]
        exact mul_le_mul hp₁ (mul_le_mul_of_nonneg_left (Z.drift i l) hA₂) (mul_nonneg hA₂ (wobble_nonneg K h hδ.le G _)) (by positivity)
      have he' (i l : Fin 2) : ‖turnBy q (J i l)-∑ i', ∑ k, auxHom α (Cfg d (n+1)) (G.wheel i l i' k)*J i' k‖ ≤ p₀*(A₁*δ) := by
        have k₁ := (h₁ F (a:=y) (b:=z) (c:=c) (by omega) (by omega) (by omega) hn (around n c R) (fun x hx => by
          have := mem_bondsNear.mp hx
          omega) i l).1
        refine k₁.trans ?_
        rw [hlen]
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hprice) (by positivity)
        have e₁ : 2*|β| *((around n c R).card*‖η.h‖) ≤ 2*(((2*R+3 : ℕ):ℝ)*b₀) := by
          calc _ = 2*((around n c R).card*b₀) := by simp only [b₀]; ring
            _ ≤ _ := by gcongr
        calc _ = ((2*ρ+2 : ℕ):ℝ)*((around n c R).card+1)*Real.exp (2*|β| *((around n c R).card*‖η.h‖)) := by ring
          _ ≤ _ := by gcongr
      have k₂ := carried_turn hqu G.wheel Z.size (fun i l => (hJ i l).1) ha' he'
      rw [← hs_turn (hrow z).2 Q,k₁]
      refine (normalizedHS_add_le _ _).trans ?_
      rw [hs_turn hqu.2 E,add_comm e]
      refine add_le_add (k₂.trans ?_) Z.rest
      have hp₀ : 0 ≤ p₀ := by positivity
      let v := 1+4*(A₂*B)+4*A₁
      have hv : 1 ≤ v := by
        have : 0 ≤ 4*(A₂*B)+4*A₁ := by positivity
        simp only [v]
        linarith
      have k₃ : v*p₀ ≤ A^(ρ+1) := by
        calc v*p₀ ≤ v^(ρ+1)*D^(ρ+1) := mul_le_mul_of_nonneg_right (le_self_pow₀ hv (by omega)) hp₀
          _ = (v*D)^(ρ+1) := (mul_pow _ _ _).symm
          _ ≤ _ := pow_le_pow_left₀ (by positivity) hA.2.1 _
      calc _ = p₀*(4*(A₂*B)*a+4*A₁*(δ*μ)) := by ring
        _ ≤ p₀*(v*(a+δ*μ)) := by
          refine mul_le_mul_of_nonneg_left ?_ hp₀
          have e₁ : 0 ≤ A₂*B := by positivity
          have e₂ : 0 ≤ δ*μ := by positivity
          simp only [v]
          nlinarith [mul_nonneg e₁ e₂,mul_nonneg hA₁ ha]
        _ = v*p₀*(a+δ*μ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right k₃ (by positivity)
    · refine (norm_sub_le _ _).trans ?_
      have k₁ : ‖turnBy (rowMatrix T 0 z)ᴴ (carried O' J)‖ ≤ 4*(4*N*B) := by
        rw [turnBy_norm_eq (by rw [conjTranspose_conjTranspose]; exact (hrow z).1)]
        exact carried_norm hO' fun i l => (hJ i l).1
      have k₂ : 20*B*N ≤ A*N := mul_le_mul_of_nonneg_right hA.2.2 hN
      linarith
    · simp only [Q]
      rw [turnBy_sub,hYq,hpass]
      refine Submodule.sub_mem _ (turn_box hq (Submodule.add_mem _ (box_mono (by omega) (by omega) hcar) (box_mono (by omega) (by omega) Z.inside))) ?_
      have k₁ : passage T z (c+1) = (passage T (c+1) z)ᴴ := by rw [passage,passage,conjTranspose_mul,conjTranspose_conjTranspose]
      refine turn_box ?_ (box_mono (by omega) (by omega) hcar')
      rw [k₁]
      exact box_mono (by omega) (by omega) (OnSites.star (hT.passage_sites (show c+1 ≤ z by omega)))
  · refine ⟨O,turnBy (rowMatrix T 0 y)ᴴ E,?_,fun i l => (Z.entry i l).trans (by linarith),?_,?_,?_⟩
    · have k₁ : Y = turnBy (rowMatrix T 0 y)ᴴ (carried O J+E) := by rw [← Z.form,hback]
      conv_lhs => rw [k₁]
      rw [turnBy_add,add_sub_cancel_right]
      rfl
    · rw [hs_turn (by rw [conjTranspose_conjTranspose]; exact (hrow y).1)]
      exact Z.rest.trans (by linarith)
    · rw [turnBy_norm_eq (by rw [conjTranspose_conjTranspose]; exact (hrow y).1)]
      have : 0 ≤ A*N := by have := hA.1; positivity
      linarith [Z.bound]
    · rw [hpass]
      exact turn_box hq (box_mono (by omega) (by omega) Z.inside)

end Window

end Kpz.ThermalCorrected
