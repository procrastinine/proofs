import Kpz.ThermalCorrected.OneCut
import Kpz.ThermalCorrected.ListSystem

/-!
# One more row at a cut

An observable at a cut is a sum of averaged currents with operators on the registers, up to a remainder. The conjugation with a further row, which belongs to other
registers, turns these operators with the rotation of the new row. The remainder grows by the commutators with both rotations.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

section Algebra
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem lie_adjoint {U : Mat ι} (hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1) (F : Mat ι) : ⁅Uᴴ,F⁆ = -(Uᴴ*⁅U,F⁆*Uᴴ) := by
  have e : Uᴴ*⁅U,F⁆*Uᴴ = (Uᴴ*U)*F*Uᴴ-Uᴴ*F*(U*Uᴴ) := by rw [Ring.lie_def]; noncomm_ring
  rw [e,hU.1,hU.2,Ring.lie_def]
  noncomm_ring

/-- The inverse of a unitary matrix has the same commutators. -/
theorem lie_adjoint_size [Nonempty ι] {U : Mat ι} (hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1) (F : Mat ι) : normalizedHS ⁅Uᴴ,F⁆ ≤ normalizedHS ⁅U,F⁆ := by
  have h₁ : ‖Uᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact Rotor.norm_of_unit hU.2
  rw [lie_adjoint hU,Size.hs.neg]
  exact (Scatter.hs_mul_right _ _).trans ((mul_le_of_le_one_right (normalizedHS_nonneg _) h₁).trans
    ((Scatter.hs_mul_left _ _).trans (mul_le_of_le_one_left (normalizedHS_nonneg _) h₁)))

end Algebra

section Carried
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

omit [Nonempty α] in
theorem carried_sub (O O' : Fin 2 → Fin 2 → Mat α) (J : Fin 2 → Fin 2 → Joint α d n) : carried O J-carried O' J = carried (fun i l => O i l-O' i l) J := by
  simp only [carried,map_sub,Matrix.sub_mul,sum_sub_distrib]

/-- A unitary matrix that commutes with the four operators changes the sum by the commutators with the operators on the registers. -/
theorem carried_fixed {U : Joint α d n} (hU : U*Uᴴ = 1 ∧ Uᴴ*U = 1) {O : Fin 2 → Fin 2 → Mat α} {J : Fin 2 → Fin 2 → Joint α d n} {a B : ℝ}
    (hc : ∀ i l, Commute U (J i l)) (hJ : ∀ i l, ‖J i l‖ ≤ B) (ha : ∀ i l, normalizedHS ⁅U,auxHom α (Cfg d n) (O i l)⁆ ≤ a) :
    normalizedHS (turnBy U (carried O J)-carried O J) ≤ 4*(a*B) := by
  have ha₀ : 0 ≤ a := (normalizedHS_nonneg _).trans (ha 0 0)
  have h₁ : ‖Uᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact Rotor.norm_of_unit hU.2
  have h₂ (F X : Joint α d n) (h : Commute U X) : turnBy U (F*X)-F*X = ⁅U,F⁆*X*Uᴴ := by
    have k₁ : F*U*X*Uᴴ = F*X := by rw [Matrix.mul_assoc F,h.eq,← Matrix.mul_assoc,Matrix.mul_assoc _ U,hU.1,Matrix.mul_one]
    rw [Ring.lie_def,Matrix.sub_mul,Matrix.sub_mul,k₁,turnBy,← Matrix.mul_assoc U]
  rw [carried,turnBy_sum,← sum_sub_distrib]
  refine (hs_sum _ fun i => ?_).trans (sum_four fun _ _ => le_rfl)
  rw [turnBy_sum,← sum_sub_distrib]
  refine hs_sum _ fun l => ?_
  rw [h₂ _ _ (hc i l)]
  refine (Scatter.hs_mul_right _ _).trans ((mul_le_of_le_one_right (normalizedHS_nonneg _) h₁).trans ?_)
  exact (Scatter.hs_mul_right _ _).trans (mul_le_mul (ha i l) (hJ i l) (norm_nonneg _) ha₀)

end Carried

section Insert
variable {d m : ℕ} [NeZero d] {S₁ J₁ : Triple (Mat (Cfg d m))} {S₂ J₂ : Triple (Mat (Cfg d 1))} {J₀ : Triple (Mat (Cfg d m × Cfg d 1))}
  (W₁ : StringAtlas S₁ J₁) (W₂ : StringAtlas S₂ J₂) (W : StringAtlas (Spin.pairSpin S₁ S₂) J₀) (K : ℝ) (h : ℕ) (C : ℝ)
  {η ξ : Bond d} {S : Cartesian (One d)} (β : ℝ)

/-- The operators on the registers after the conjugation with the inverse of a new row. -/
def unwound {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} (G : Rotor α K δ) (O : Fin 2 → Fin 2 → Mat α) (i' k : Fin 2) : Mat α := ∑ i, ∑ l, O i l*G.wheel' i l i' k

/-- The constants of an insertion, as one power. -/
theorem insert_price {b A₁ B : ℝ} (hb : 0 ≤ b) (hA₁ : 0 ≤ A₁) (hB : 0 < B) : ∃ A : ℝ, 1 ≤ A ∧ 8*B ≤ A ∧ ∀ {R ρ t : ℕ}, R ≤ ρ → t ≤ 2*ρ+2 →
    ∀ {a a' v ν : ℝ}, 0 ≤ a → 0 ≤ a' → 0 ≤ v → 0 ≤ ν →
      4*(a*B)+4*(Real.exp (2*(((2*R+3 : ℕ):ℝ)*b))*((2*R+3 : ℕ)+1)*t*(A₁*v))+4*(ν*B)+4*(a'*B) ≤ A^(ρ+1)*(a+a'+v+ν) := by
  let D := 8*Real.exp (6*b)
  have hD : 1 ≤ D := by
    have := Real.one_le_exp (by positivity : 0 ≤ 6*b)
    simp only [D]
    linarith
  let c := 1+4*A₁+8*B
  have hc : 1 ≤ c := by
    have : 0 ≤ 4*A₁+8*B := by positivity
    simp only [c]
    linarith
  refine ⟨c*D,one_le_mul_of_one_le_of_one_le hc hD,?_,fun {R ρ t} hR ht {a a' v ν} ha ha' hv hν => ?_⟩
  · have h₁ : 8*B ≤ c := by
      simp only [c]
      linarith
    exact h₁.trans (le_mul_of_one_le_right (by linarith) hD)
  · let p := D^(ρ+1)
    have hp := price_power hb hR
    have h₃ : Real.exp (2*(((2*R+3 : ℕ):ℝ)*b))*((2*R+3 : ℕ)+1)*t ≤ p := by
      refine le_trans ?_ hp
      have k₁ : (t:ℝ) ≤ ((2*ρ+2 : ℕ):ℝ) := by exact_mod_cast ht
      calc _ = (t:ℝ)*(((2*R+3 : ℕ):ℝ)+1)*Real.exp (2*(((2*R+3 : ℕ):ℝ)*b)) := by ring
        _ ≤ _ := by gcongr
    have h₄ : 1 ≤ p := one_le_pow₀ hD
    have h₅ : c*p ≤ (c*D)^(ρ+1) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hc (by omega)) (by positivity)
    have hup {x : ℝ} (hx : 0 ≤ x) : 4*(x*B) ≤ 4*(p*(x*B)) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h₄) (by norm_num)
    have e₃ : 4*(Real.exp (2*(((2*R+3 : ℕ):ℝ)*b))*((2*R+3 : ℕ)+1)*t*(A₁*v)) ≤ 4*(p*(A₁*v)) := by gcongr
    have e₅ : 4*(p*(a*B))+4*(p*(A₁*v))+4*(p*(ν*B))+4*(p*(a'*B)) ≤ c*p*(a+a'+v+ν) := by
      have k₁ : 4*B*a+4*A₁*v+4*B*ν+4*B*a' ≤ c*(a+a'+v+ν) := by
        have z₂ : 4*A₁ ≤ c := by simp only [c]; linarith
        have z₃ : 4*B ≤ c := by simp only [c]; linarith
        have y₁ := mul_le_mul_of_nonneg_right z₃ ha
        have y₂ := mul_le_mul_of_nonneg_right z₃ ha'
        have y₃ := mul_le_mul_of_nonneg_right z₂ hv
        have y₄ := mul_le_mul_of_nonneg_right z₃ hν
        linarith
      calc _ = p*(4*B*a+4*A₁*v+4*B*ν+4*B*a') := by ring
        _ ≤ p*(c*(a+a'+v+ν)) := mul_le_mul_of_nonneg_left k₁ (by linarith)
        _ = _ := by ring
    have e₆ : c*p*(a+a'+v+ν) ≤ (c*D)^(ρ+1)*(a+a'+v+ν) := mul_le_mul_of_nonneg_right h₅ (by positivity)
    linarith [hup ha,hup ha',hup hν]

omit [NeZero d] in
/-- The conjugation with the old row and with the inverse of the new row acts only near the cut. -/
theorem insert_algebra {ι : Type} [Fintype ι] [DecidableEq ι] {P₀ p Z₁ Z₂ q Q X Y : Mat ι} (hP₀ : P₀*P₀ᴴ = 1) (hq : q*(Z₂*Z₁*q)ᴴ = (Z₂*Z₁)ᴴ)
    (h₁ : Commute P₀ (Z₂*Z₁)ᴴ) (h₂ : Commute p Z₂) (h₃ : Commute Z₂ X) (hZ : Z₂ᴴ*Z₂ = 1) (hY : Y = turnBy (p*P₀)ᴴ X) (hQ : Q = Z₂*Z₁*q) :
    turnBy (p*P₀*q) (turnBy Qᴴ Y) = turnBy (p*Z₁ᴴ*pᴴ) X := by
  have h₂' : pᴴ*Z₂ᴴ = Z₂ᴴ*pᴴ := by rw [← conjTranspose_mul,← conjTranspose_mul,h₂.eq]
  have e : p*P₀*q*(Qᴴ*(p*P₀)ᴴ) = p*Z₁ᴴ*pᴴ*Z₂ᴴ := by
    calc _ = p*(P₀*(q*Qᴴ)*P₀ᴴ)*pᴴ := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = p*((Z₂*Z₁)ᴴ*(P₀*P₀ᴴ))*pᴴ := by rw [hQ,hq,h₁.eq]; simp only [Matrix.mul_assoc]
      _ = p*Z₁ᴴ*(Z₂ᴴ*pᴴ) := by rw [hP₀,Matrix.mul_one,conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [← h₂']; simp only [Matrix.mul_assoc]
  rw [hY,turnBy_comp,turnBy_comp,Matrix.mul_assoc,e,← turnBy_comp]
  congr 1
  have h₃' : Z₂ᴴ*X = X*Z₂ᴴ := by
    calc _ = Z₂ᴴ*(X*Z₂)*Z₂ᴴ := by rw [Matrix.mul_assoc,Matrix.mul_assoc,mul_eq_one_comm.mp hZ,Matrix.mul_one]
      _ = Z₂ᴴ*Z₂*X*Z₂ᴴ := by rw [← h₃.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hZ,Matrix.one_mul]
  rw [turnBy,conjTranspose_conjTranspose,h₃',Matrix.mul_assoc,hZ,Matrix.mul_one]

omit [NeZero d] in
/-- The remainder after the conjugation, in five parts. -/
theorem insert_split {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {p Z : Mat ι} (hp : p*pᴴ = 1 ∧ pᴴ*p = 1) (hZ : Z*Zᴴ = 1 ∧ Zᴴ*Z = 1) (X X₁ X' E : Mat ι) :
    (p*Zᴴ*pᴴ)ᴴ*(p*Zᴴ*pᴴ) = 1 ∧ normalizedHS (turnBy (p*Zᴴ*pᴴ) (X+E)-X') ≤
      normalizedHS (turnBy pᴴ X-X)+normalizedHS (turnBy Zᴴ X-X₁)+normalizedHS (X₁-X')+normalizedHS (turnBy p X'-X')+normalizedHS E := by
  have h₁ : (p*Zᴴ)ᴴ*(p*Zᴴ) = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc pᴴ,hp.2,Matrix.one_mul,hZ.1]
  have h₂ : (p*Zᴴ*pᴴ)ᴴ*(p*Zᴴ*pᴴ) = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,← Matrix.mul_assoc (p*Zᴴ)ᴴ,h₁,Matrix.one_mul,hp.1]
  refine ⟨h₂,?_⟩
  have e : turnBy (p*Zᴴ*pᴴ) (X+E)-X' = turnBy (p*Zᴴ) (turnBy pᴴ X-X)+turnBy p (turnBy Zᴴ X-X₁)+turnBy p (X₁-X')+(turnBy p X'-X')+turnBy (p*Zᴴ*pᴴ) E := by
    simp only [turnBy_sub,turnBy_add,turnBy_comp]
    abel
  rw [e,← hs_turn h₁ (turnBy pᴴ X-X),← hs_turn hp.2 (turnBy Zᴴ X-X₁),← hs_turn hp.2 (X₁-X'),← hs_turn h₂ E]
  exact (normalizedHS_add_le _ _).trans (add_le_add_left ((normalizedHS_add_le _ _).trans (add_le_add_left ((normalizedHS_add_le _ _).trans (add_le_add_left
    (normalizedHS_add_le _ _) _)) _)) _)

variable (hη : FlowPair η ξ S) (hS : Spins S S₁ S₂)
include hη hS

/-- The form of an observable at a cut after the conjugation with the inverse of a new row. -/
theorem form_insert (hC : 0 ≤ C) (hK : 0 ≤ K) {w : ℕ} (hw : 2*w+1 ≤ m) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ δ' : ℝ} {G : Rotor α K δ} {G' : Rotor α K δ'} {T T' : Steps (Joint α d (n+1))},
      0 ≤ δ → RowSystem T w → RowField W₁ W₂ W K h C G' T' w →
      ∀ {c R ρ g : ℕ} {N N' μ a b b' e P ν : ℝ} {O O' : Fin 2 → Fin 2 → Mat α} {E Y : Joint α d (n+1)}, CutForm K h η ξ S β G T c R ρ g N μ a e P O E Y →
        R+m+2 ≤ ρ → ρ+w+m ≤ c → c+2+ρ+g+w ≤ n+1 →
        Commute (rowMatrix T 0 (c-ρ-w)) (passage T' (c-ρ) (n+1)) → Commute (passage T (c-ρ-w) (c-ρ)) (passage T' (c+2+ρ+g+w) (n+1)) →
        (∀ x y i l, Commute (passage T' x y) (auxHom α (Cfg d (n+1)) (O i l))) → Commute (passage T' (c+2+ρ+g+w) (n+1)) E →
        (∀ i l, normalizedHS (unwound K G' O i l-O' i l) ≤ ν) →
        (∀ i l, normalizedHS ⁅passage T (c-ρ-w) (c-ρ),auxHom α (Cfg d (n+1)) (O i l)⁆ ≤ b) → (∀ i l, normalizedHS ⁅passage T (c-ρ-w) (c-ρ),auxHom α (Cfg d (n+1)) (O' i l)⁆ ≤ b') →
        (∀ i l, ‖O' i l‖ ≤ N') →
        ∃ E', turnBy (rowMatrix T 0 (c-ρ)*rowMatrix T' 0 (c-ρ)) (turnBy (rowMatrix T' 0 (n+1))ᴴ Y) = carried O' (cutFlow η ξ S β α n c R)+E' ∧
          E' ∈ box α d (n+1) (c-(ρ+(g+2*w))) (c+2+(ρ+(g+2*w))) ∧ normalizedHS E' ≤ e+A^(ρ+g+w+1)*(b+b'+δ'*μ+ν) ∧ ‖E'‖ ≤ P+A*(N+N') := by
  obtain ⟨A₁,hA₁,h₁⟩ := mean_turn β W₁ W₂ W K h C hη.thermal hη.physical hS hC hK hw
  obtain ⟨B,hB,h₃⟩ := flow_bounds η ξ S β
  let b₀ := |β| * ‖η.h‖
  have hb₀ : 0 ≤ b₀ := by positivity
  obtain ⟨A,hA,hAB,hprice⟩ := insert_price hb₀ hA₁ hB
  refine ⟨A,hA,fun {n α} _ _ _ {δ δ' G G' T T'} hδ hTs F' {c R ρ g N N' μ a b b' e P ν O O' E Y} Z hρ hc hn hP hp hO hE hν hbO hbO' hN' => ?_⟩
  have hδ' := F'.pos
  have hN : 0 ≤ N := (norm_nonneg _).trans (Z.entry 0 0)
  have hN₁ : 0 ≤ N' := (norm_nonneg _).trans (hN' 0 0)
  have hμ : 0 ≤ μ := (normalizedHS_nonneg _).trans (Z.size 0 0)
  have hb₁ : 0 ≤ b := (normalizedHS_nonneg _).trans (hbO 0 0)
  have hb₂ : 0 ≤ b' := (normalizedHS_nonneg _).trans (hbO' 0 0)
  have hν₀ : 0 ≤ ν := (normalizedHS_nonneg _).trans (hν 0 0)
  let J := cutFlow η ξ S β α n c R
  have hJ := h₃ (n:=n) (c:=c) (R:=R) (α:=α) (by omega)
  let y := c-ρ
  let z := c+2+ρ+g+w
  let p := passage T (y-w) y
  let P₀ : Joint α d (n+1) := rowMatrix T 0 (y-w)
  let Z₁ := passage T' y z
  let Z₂ := passage T' z (n+1)
  have hpu : p*pᴴ = 1 ∧ pᴴ*p = 1 := passage_unit _ _
  have hZ₁ : Z₁*Z₁ᴴ = 1 ∧ Z₁ᴴ*Z₁ = 1 := passage_unit _ _
  have hZ₂ : Z₂*Z₂ᴴ = 1 ∧ Z₂ᴴ*Z₂ = 1 := passage_unit _ _
  have hpu' : pᴴ*pᴴᴴ = 1 ∧ pᴴᴴ*pᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact ⟨hpu.2,hpu.1⟩
  have hZ₁' : Z₁ᴴ*Z₁ᴴᴴ = 1 ∧ Z₁ᴴᴴ*Z₁ᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact ⟨hZ₁.2,hZ₁.1⟩
  have hrow (x : ℕ) : (rowMatrix T 0 x : Joint α d (n+1))*(rowMatrix T 0 x)ᴴ = 1 ∧ (rowMatrix T 0 x)ᴴ*(rowMatrix T 0 x : Joint α d (n+1)) = 1 := rowMatrix_unit 0 x
  have hrow' (x : ℕ) : (rowMatrix T' 0 x : Joint α d (n+1))*(rowMatrix T' 0 x)ᴴ = 1 ∧ (rowMatrix T' 0 x)ᴴ*(rowMatrix T' 0 x : Joint α d (n+1)) = 1 := rowMatrix_unit 0 x
  have hcomp : Z₂*Z₁ = passage T' y (n+1) := passage_comp _ _ _
  have hpP : p*P₀ = rowMatrix T 0 y := passage_row _ _
  have hQ : rowMatrix T' 0 (n+1) = Z₂*Z₁*rowMatrix T' 0 y := by rw [hcomp]; exact (passage_row _ _).symm
  have hZJ (i l : Fin 2) : Commute Z₂ (J i l) := flow_commute (by omega) (F'.rows.passage_sites (show z ≤ n+1 by omega)) (.inr (by omega)) i l
  have hZC : Commute Z₂ (carried O J) := Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun l _ => (hO _ _ i l).mul_right (hZJ i l)
  have hpJ (i l : Fin 2) : Commute p (J i l) := flow_commute (by omega) (hTs.passage_sites (show y-w ≤ y by omega)) (.inl (by omega)) i l
  have hY : Y = turnBy (p*P₀)ᴴ (carried O J+E) := by rw [hpP,← Z.form,turnBy_remove (hrow y).2]
  let q := p*Z₁ᴴ*pᴴ
  have hqu : qᴴ*q = 1 := (insert_split hpu hZ₁ 0 0 0 0).1
  have hmain : turnBy (rowMatrix T 0 y*rowMatrix T' 0 y) (turnBy (rowMatrix T' 0 (n+1))ᴴ Y) = turnBy q (carried O J+E) := by
    rw [← hpP]
    refine insert_algebra (Z₂:=Z₂) (hrow _).1 ?_ ?_ hp (hZC.add_right hE) hZ₂.2 hY hQ
    · rw [conjTranspose_mul,← Matrix.mul_assoc,(hrow' y).1,Matrix.one_mul]
    · have k₁ : P₀*(passage T' y (n+1)) = passage T' y (n+1)*P₀ := hP.eq
      have hv : passage T' y (n+1)*(passage T' y (n+1))ᴴ = 1 ∧ (passage T' y (n+1))ᴴ*passage T' y (n+1) = 1 := passage_unit _ _
      rw [hcomp]
      calc P₀*(passage T' y (n+1))ᴴ = (passage T' y (n+1))ᴴ*(passage T' y (n+1)*P₀)*(passage T' y (n+1))ᴴ := by
            rw [← Matrix.mul_assoc,hv.2,Matrix.one_mul]
        _ = (passage T' y (n+1))ᴴ*P₀*(passage T' y (n+1)*(passage T' y (n+1))ᴴ) := by rw [← k₁]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [hv.1,Matrix.mul_one]
  have hpb : p ∈ box α d (n+1) (c-(ρ+(g+2*w))) (c+2+(ρ+(g+2*w))) := box_mono (by omega) (by omega) (hTs.passage_sites (show y-w ≤ y by omega))
  have hZb : Z₁ ∈ box α d (n+1) (c-(ρ+(g+2*w))) (c+2+(ρ+(g+2*w))) := box_mono (by omega) (by omega) (F'.rows.passage_sites (show y ≤ z by omega))
  have hqb : q ∈ box α d (n+1) (c-(ρ+(g+2*w))) (c+2+(ρ+(g+2*w))) := OnSites.mul (OnSites.mul hpb (OnSites.star hZb)) (OnSites.star hpb)
  have hcar (O : Fin 2 → Fin 2 → Mat α) : carried O J ∈ box α d (n+1) (c-(ρ+(g+2*w))) (c+2+(ρ+(g+2*w))) := carried_box O fun i l => box_mono (by omega) (by omega) (hJ i l).2
  refine ⟨turnBy q (carried O J+E)-carried O' J,hmain.trans (add_sub_cancel _ _).symm,?_,?_,?_⟩
  · exact Submodule.sub_mem _ (turn_box hqb (Submodule.add_mem _ (hcar O) (box_mono (by omega) (by omega) Z.inside))) (hcar O')
  · let O₁ := unwound K G' O
    have b₁ : normalizedHS (turnBy pᴴ (carried O J)-carried O J) ≤ 4*(b*B) := by
      refine carried_fixed hpu' (fun i l => ?_) (fun i l => (hJ i l).1) fun i l => (lie_adjoint_size hpu _).trans (hbO i l)
      · have k₁ := (hpJ i l).eq
        calc pᴴ*J i l = pᴴ*(J i l*p)*pᴴ := by rw [Matrix.mul_assoc,Matrix.mul_assoc,hpu.1,Matrix.mul_one]
          _ = pᴴ*p*J i l*pᴴ := by rw [← k₁]; simp only [Matrix.mul_assoc]
          _ = _ := by rw [hpu.2,Matrix.one_mul]
    have b₄ : normalizedHS (turnBy p (carried O' J)-carried O' J) ≤ 4*(b'*B) :=
      carried_fixed hpu hpJ (fun i l => (hJ i l).1) hbO'
    have b₃ : normalizedHS (carried O₁ J-carried O' J) ≤ 4*(ν*B) := by
      rw [carried_sub]
      exact carried_size hν fun i l => (hJ i l).1
    have hcard : ((around n c R).card : ℝ) ≤ ((2*R+3 : ℕ):ℝ) := by exact_mod_cast around_card n c R
    have b₂ : normalizedHS (turnBy Z₁ᴴ (carried O J)-carried O₁ J) ≤ 4*(Real.exp (2*(((2*R+3 : ℕ):ℝ)*b₀))*((2*R+3 : ℕ)+1)*(z-y : ℕ)*(A₁*(δ'*μ))) := by
      have k₀ (i l : Fin 2) : normalizedHS ⁅Z₁ᴴ,auxHom α (Cfg d (n+1)) (O i l)⁆ ≤ 0 := by
        refine (lie_adjoint_size hZ₁ _).trans ?_
        rw [Ring.lie_def,(hO y z i l).eq,sub_self,Size.hs.zero]
      have k₁ (i l : Fin 2) : ‖turnBy Z₁ᴴ (J i l)-∑ i', ∑ k, auxHom α (Cfg d (n+1)) (G'.wheel' i l i' k)*J i' k‖ ≤
          Real.exp (2*(((2*R+3 : ℕ):ℝ)*b₀))*((2*R+3 : ℕ)+1)*(z-y : ℕ)*(A₁*δ') := by
        have k₂ := (h₁ F' (a:=y) (b:=z) (c:=c) (by omega) (by omega) (by omega) (by omega) (around n c R) (fun x hx => by
          have := mem_bondsNear.mp hx
          omega) i l).2
        have k₃ : ∑ i', ∑ k, auxHom α (Cfg d (n+1)) (G'.wheel' i l i' k)*J i' k =
            ∑ i', ∑ k, siteHom α _ (Rotor.pauli (meanFlow η ξ S β (around n c R) c) i' k)*auxHom α (Cfg d (n+1)) (G'.wheel' i l i' k) := by
          refine sum_congr rfl fun i' _ => sum_congr rfl fun k _ => ?_
          exact ((OnSites.aux (S:=∅) (G'.wheel' i l i' k)).commute_physical fun j hj => absurd hj (notMem_empty j)).eq
        rw [k₃]
        refine k₂.trans ?_
        have e₂ : 2*|β| *((around n c R).card*‖η.h‖) ≤ 2*(((2*R+3 : ℕ):ℝ)*b₀) := by
          calc _ = 2*((around n c R).card*b₀) := by simp only [b₀]; ring
            _ ≤ _ := by gcongr
        gcongr
      refine (carried_turn hZ₁' G'.wheel' Z.size (fun i l => (hJ i l).1) k₀ k₁).trans_eq (by ring)
    have hsum := (insert_split hpu hZ₁ (carried O J) (carried O₁ J) (carried O' J) E).2.trans
      (add_le_add (add_le_add (add_le_add (add_le_add b₁ b₂) b₃) b₄) Z.rest)
    have hfin := hprice (R:=R) (ρ:=ρ+g+w) (t:=z-y) (by omega) (by omega) hb₁ hb₂ (mul_nonneg hδ'.le hμ) hν₀
    linarith
  · refine (norm_sub_le _ _).trans ?_
    rw [turnBy_norm_eq hqu]
    have k₁ : ‖carried O J‖ ≤ 4*(N*B) := carried_norm Z.entry fun i l => (hJ i l).1
    have k₂ : ‖carried O' J‖ ≤ 4*(N'*B) := carried_norm hN' fun i l => (hJ i l).1
    have k₃ := (norm_add_le (carried O J) E).trans (add_le_add k₁ Z.bound)
    have k₄ : 8*B*(N+N') ≤ A*(N+N') := mul_le_mul_of_nonneg_right hAB (by positivity)
    nlinarith [mul_nonneg hN hB.le,mul_nonneg hN₁ hB.le]

end Insert

section Reorder
variable {d m : ℕ} [NeZero d] {S₁ J₁ : Triple (Mat (Cfg d m))} {S₂ J₂ : Triple (Mat (Cfg d 1))} {J₀ : Triple (Mat (Cfg d m × Cfg d 1))}
  {K : ℝ} {h : ℕ} {η ξ : Bond d} {S : Cartesian (One d)} {β : ℝ}

/-- An operator on the registers that turns the matrices of a sum of currents. -/
theorem carried_register {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {V : Mat α} (hV : Vᴴ*V = 1) (O : Fin 2 → Fin 2 → Mat α) (c R : ℕ) :
    turnBy (auxHom α (Cfg d (n+1)) V) (carried O (cutFlow η ξ S β α n c R)) = carried (fun i l => turnBy V (O i l)) (cutFlow η ξ S β α n c R) := by
  have hs : (auxHom α (Cfg d (n+1)) V)ᴴ = auxHom α (Cfg d (n+1)) Vᴴ := conjTranspose_auxHom V
  have hu : (auxHom α (Cfg d (n+1)) V)ᴴ*auxHom α (Cfg d (n+1)) V = 1 := by rw [hs,← map_mul,hV,map_one]
  have hc (i l : Fin 2) : Commute (auxHom α (Cfg d (n+1)) V) (cutFlow η ξ S β α n c R i l) := (aux_site_comm V _)
  rw [carried,turnBy_sum,carried]
  refine sum_congr rfl fun i _ => ?_
  rw [turnBy_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [turnBy_mul hu,turn_fixed (mul_eq_one_comm.mp hu) (hc i l)]
  congr 1
  rw [turnBy,turnBy,hs,map_mul,map_mul]

/-- The change of the order of the rows. The new order is given up to a small error, and further rows on unused registers are added. -/
theorem form_reorder {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} (G : Rotor α K δ) {T T₁ : Steps (Joint α d (n+1))} {w : ℕ} (hT₁ : RowSystem T₁ w)
    {c R ρ g : ℕ} {N μ a e P ε : ℝ} {O : Fin 2 → Fin 2 → Mat α} {E M Y : Joint α d (n+1)} (hM : Mᴴ*M = 1) (hY : turnBy M Y = carried O (cutFlow η ξ S β α n c R)+E)
    (hE : E ∈ box α d (n+1) (c-(ρ+g)) (c+2+(ρ+g))) (hR : R+1 ≤ ρ) (hρ : ρ ≤ c) (hc : c+2 ≤ n+1)
    (h₁ : Commute (rowMatrix T₁ 0 (c-(ρ+g))) E) (h₂ : ∀ i l, Commute (rowMatrix T₁ 0 (c-ρ)) (auxHom α (Cfg d (n+1)) (O i l)))
    {V : Mat α} (hV : Vᴴ*V = 1) (hr : ‖rowMatrix T 0 (c-ρ)*auxHom α (Cfg d (n+1)) V-auxHom α (Cfg d (n+1)) V*(rowMatrix T₁ 0 (c-ρ)*M)‖ ≤ ε)
    (hN : ∀ i l, ‖O i l‖ ≤ N) (hμ : ∀ i l, normalizedHS (O i l) ≤ μ) (ha : ∀ i l, wobble K h G (turnBy V (O i l)) ≤ a) (he : normalizedHS E ≤ e) (hP : ‖E‖ ≤ P) :
    ∃ E' Y', CutForm K h η ξ S β G T c R ρ (g+w) N μ a e P (fun i l => turnBy V (O i l)) E' Y' ∧ ‖Y'-turnBy (auxHom α (Cfg d (n+1)) V) Y‖ ≤ 2*ε*‖Y‖ ∧
      E' = turnBy (auxHom α (Cfg d (n+1)) V) (turnBy (passage T₁ (c-(ρ+g)) (c-ρ)) E) := by
  let J := cutFlow η ξ S β α n c R
  let v : Joint α d (n+1) := auxHom α (Cfg d (n+1)) V
  let q := passage T₁ (c-(ρ+g)) (c-ρ)
  let y := c-ρ
  have hs : vᴴ = auxHom α (Cfg d (n+1)) Vᴴ := conjTranspose_auxHom V
  have hv : vᴴ*v = 1 := by rw [hs,← map_mul,hV,map_one]
  have hrow (T : Steps (Joint α d (n+1))) (x : ℕ) : (rowMatrix T 0 x : Joint α d (n+1))*(rowMatrix T 0 x)ᴴ = 1 ∧ (rowMatrix T 0 x)ᴴ*(rowMatrix T 0 x : Joint α d (n+1)) = 1 :=
    rowMatrix_unit 0 x
  have hq : q*qᴴ = 1 ∧ qᴴ*q = 1 := passage_unit _ _
  have k₁ : turnBy (rowMatrix T₁ 0 y) (carried O J) = carried O J := by
    refine turn_fixed (hrow T₁ y).1 (Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun l _ => (h₂ i l).mul_right ?_)
    exact flow_commute hc (hT₁.sites (Nat.zero_le y)) (.inl (by omega)) i l
  have k₂ : turnBy (rowMatrix T₁ 0 y) E = turnBy q E := by
    have e₁ : rowMatrix T₁ 0 y = q*rowMatrix T₁ 0 (c-(ρ+g)) := (passage_row _ _).symm
    rw [e₁,← turnBy_comp,turn_fixed (hrow T₁ _).1 h₁]
  let E' := turnBy v (turnBy q E)
  let O' : Fin 2 → Fin 2 → Mat α := fun i l => turnBy V (O i l)
  let Y' := turnBy (rowMatrix T 0 y)ᴴ (carried O' J+E')
  have k₃ : turnBy v (turnBy (rowMatrix T₁ 0 y) (turnBy M Y)) = carried O' J+E' := by
    rw [hY,turnBy_add,k₁,k₂,turnBy_add,carried_register hV]
  have hY' : Y' = turnBy ((rowMatrix T 0 y)ᴴ*(v*(rowMatrix T₁ 0 y*M))) Y := by
    simp only [Y',← k₃,turnBy_comp]
  have hMu : (v*(rowMatrix T₁ 0 y*M))ᴴ*(v*(rowMatrix T₁ 0 y*M)) = 1 := by
    calc _ = Mᴴ*((rowMatrix T₁ 0 y)ᴴ*(vᴴ*v)*rowMatrix T₁ 0 y)*M := by simp only [conjTranspose_mul,Matrix.mul_assoc]
      _ = 1 := by rw [hv,Matrix.mul_one,(hrow T₁ y).2,Matrix.mul_one,hM]
  refine ⟨E',Y',⟨?_,?_,fun i l => ?_,fun i l => ?_,ha,?_,?_⟩,?_,rfl⟩
  · exact turnBy_restore (hrow T y).1 _
  · refine turn_register V (turn_box (box_mono (by omega) (by omega) (hT₁.passage_sites (show c-(ρ+g) ≤ c-ρ by omega))) (box_mono (by omega) (by omega) hE))
  · rw [turnBy_norm_eq hV]; exact hN i l
  · rw [hs_turn hV]; exact hμ i l
  · rw [hs_turn hv,hs_turn hq.2]; exact he
  · rw [turnBy_norm_eq hv,turnBy_norm_eq hq.2]; exact hP
  · rw [hY']
    have k₄ : ((rowMatrix T 0 y)ᴴ*(v*(rowMatrix T₁ 0 y*M)))ᴴ*((rowMatrix T 0 y)ᴴ*(v*(rowMatrix T₁ 0 y*M))) = 1 := by
      calc _ = (v*(rowMatrix T₁ 0 y*M))ᴴ*(rowMatrix T 0 y*(rowMatrix T 0 y)ᴴ)*(v*(rowMatrix T₁ 0 y*M)) := by
            rw [conjTranspose_mul,conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [(hrow T y).1,Matrix.mul_one,hMu]
    refine (turn_change k₄ hv).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (norm_nonneg _))
    have k₅ : (rowMatrix T 0 y)ᴴ*(v*(rowMatrix T₁ 0 y*M))-v = -((rowMatrix T 0 y)ᴴ*(rowMatrix T 0 y*v-v*(rowMatrix T₁ 0 y*M))) := by
      rw [Matrix.mul_sub,← Matrix.mul_assoc _ (rowMatrix T 0 y),(hrow T y).2,Matrix.one_mul]
      abel
    have k₆ : ‖(rowMatrix T 0 y)ᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact norm_isometry (hrow T y).2
    rw [k₅,norm_neg]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) k₆).trans hr)

end Reorder

section Average
variable {d : ℕ} [NeZero d] {K : ℝ} {h : ℕ} {η ξ : Bond d} {S : Cartesian (One d)} {β : ℝ}

theorem CutForm.mono {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} {G : Rotor α K δ} {T : Steps (Joint α d (n+1))} {c R ρ g g' : ℕ}
    {N N' μ μ' a a' e e' P P' : ℝ} {O : Fin 2 → Fin 2 → Mat α} {E Y : Joint α d (n+1)} (H : CutForm K h η ξ S β G T c R ρ g N μ a e P O E Y) (hg : g ≤ g') (hN : N ≤ N') (hμ : μ ≤ μ')
    (ha : a ≤ a') (he : e ≤ e') (hP : P ≤ P') : CutForm K h η ξ S β G T c R ρ g' N' μ' a' e' P' O E Y :=
  ⟨H.form,box_mono (by omega) (by omega) H.inside,fun i l => (H.entry i l).trans hN,fun i l => (H.size i l).trans hμ,fun i l => (H.drift i l).trans ha,H.rest.trans he,H.bound.trans hP⟩

/-- An average of observables of the same form has this form. -/
theorem CutForm.average {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {δ : ℝ} (hδ : 0 ≤ δ) {G : Rotor α K δ} {T : Steps (Joint α d (n+1))} {c R ρ g : ℕ}
    {N μ a e P : ℝ} {ι : Type} [Fintype ι] {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j) (hp' : ∑ j, p j = 1) {O : ι → Fin 2 → Fin 2 → Mat α} {E Y : ι → Joint α d (n+1)}
    (H : ∀ j, CutForm K h η ξ S β G T c R ρ g N μ a e P (O j) (E j) (Y j)) :
    CutForm K h η ξ S β G T c R ρ g N μ a e P (fun i l => ∑ j, (p j:ℂ)•O j i l) (∑ j, (p j:ℂ)•E j) (∑ j, (p j:ℂ)•Y j) := by
  have h₀ {f : ι → ℝ} {c : ℝ} (hf : ∀ i, f i ≤ c) : ∑ i, p i*f i ≤ c := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hp i)).trans_eq ?_
    rw [← sum_mul,hp',one_mul]
  have hpn (i : ι) : ‖(p i:ℂ)‖ = p i := by rw [Complex.norm_real,Real.norm_of_nonneg (hp i)]
  have h₁ {σ : Type} [Fintype σ] [DecidableEq σ] (F : ι → Mat σ) {r : ℝ} (hF : ∀ i, ‖F i‖ ≤ r) : ‖∑ i, (p i:ℂ)•F i‖ ≤ r :=
    (norm_sum_le_of_le _ fun i _ => by rw [norm_smul,hpn]).trans (h₀ hF)
  have h₂ {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] (F : ι → Mat σ) {r : ℝ} (hF : ∀ i, normalizedHS (F i) ≤ r) : normalizedHS (∑ i, (p i:ℂ)•F i) ≤ r :=
    (hs_sum _ fun i => (by rw [Scatter.hs_smul,hpn] : normalizedHS ((p i:ℂ)•F i) ≤ p i*normalizedHS (F i))).trans (h₀ hF)
  refine ⟨?_,Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (H j).inside,fun i l => h₁ _ fun j => (H j).entry i l,fun i l => h₂ _ fun j => (H j).size i l,fun i l => ?_,
    h₂ _ fun j => (H j).rest,h₁ _ fun j => (H j).bound⟩
  · have k₁ (U : Joint α d (n+1)) (X : Joint α d (n+1)) (z : ℂ) : turnBy U (z•X) = z•turnBy U X := by simp only [turnBy,Matrix.mul_smul,Matrix.smul_mul]
    have k₂ : carried (fun i l => ∑ j, (p j:ℂ)•O j i l) (cutFlow η ξ S β α n c R) = ∑ j, (p j:ℂ)•carried (O j) (cutFlow η ξ S β α n c R) := by
      simp only [carried,map_sum,map_smul,Finset.sum_mul,Finset.smul_sum,Matrix.smul_mul]
      exact (sum_congr rfl fun i _ => sum_comm).trans sum_comm
    rw [turnBy_sum,k₂,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [k₁,(H j).form,smul_add]
  · have k₁ : wobble K h G (∑ j, (p j:ℂ)•O j i l) ≤ ∑ j, p j*wobble K h G (O j i l) := by
      have he (F : Mat α) (a b : Fin 2) : ⁅G.at' 0,Fundamental.scalar F⁆ a b = ⁅G.at' 0 a b,F⁆ := by
        rw [Ring.lie_def,Matrix.sub_apply,Fundamental.mul_scalar,Fundamental.scalar_mul,Ring.lie_def]
      have e₀ : ⁅G.at' 0,Fundamental.scalar (∑ j, (p j:ℂ)•O j i l)⁆ = ∑ j, (p j:ℂ)•⁅G.at' 0,Fundamental.scalar (O j i l)⁆ := by
        ext a b : 1
        rw [he,Matrix.sum_apply,Ring.lie_def,Finset.mul_sum,Finset.sum_mul,← sum_sub_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [Matrix.smul_apply,he,Ring.lie_def,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
      have e₁ : Fundamental.flatten ⁅G.at' 0,Fundamental.scalar (∑ j, (p j:ℂ)•O j i l)⁆ = ∑ j, (p j:ℂ)•Fundamental.flatten ⁅G.at' 0,Fundamental.scalar (O j i l)⁆ := by
        rw [e₀,map_sum]
        exact sum_congr rfl fun j _ => map_smul _ _ _
      have b₁ : Rotor.drift (∑ j, (p j:ℂ)•O j i l) (G.at' 0) ≤ ∑ j, p j*Rotor.drift (O j i l) (G.at' 0) := by
        rw [Rotor.drift,e₁]
        exact hs_sum _ fun j => (by rw [Scatter.hs_smul,hpn]; rfl)
      have b₂ : normalizedHS (∑ j, (p j:ℂ)•O j i l) ≤ ∑ j, p j*normalizedHS (O j i l) := hs_sum _ fun j => (by rw [Scatter.hs_smul,hpn])
      calc _ ≤ ∑ j, p j*Rotor.drift (O j i l) (G.at' 0)+δ^h*∑ j, p j*normalizedHS (O j i l) := add_le_add b₁ (mul_le_mul_of_nonneg_left b₂ (pow_nonneg hδ _))
        _ = _ := by
          rw [mul_sum,← sum_add_distrib]
          refine sum_congr rfl fun j _ => ?_
          rw [wobble]
          ring
    exact k₁.trans (h₀ fun j => (H j).drift i l)

end Average
end Kpz.ThermalCorrected
