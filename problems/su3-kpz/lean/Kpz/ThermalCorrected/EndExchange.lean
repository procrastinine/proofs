import Kpz.ThermalCorrected.ListWords
import Kpz.YangianCorrected.RescaledRow

/-!
# The order of the terms at the ends

The energy of a list of registers contains a small term at the first sites, which depends on the order of the list. The matrix that restores the order of the registers also
takes the term of one order to the term of another. For the proof every row is replaced by a row with a slightly rescaled correction at the first site. These rows have the same
exchange relations, and the relation for the end terms is the part of first order in the rescaling.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.Yangian.Corrected Kpz.ThermalVertex Kpz.ThermalCurrent Kpz.ThermalCurrent.Laurent
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Profile Kpz.ThermalTransport.FiniteRow
open Kpz.Yangian.Corrected.Window (Steps)
open scoped Matrix.Norms.L2Operator Kronecker
namespace Kpz.ThermalCorrected
attribute [local instance 100] LieRing.ofAssociativeRing

section Marks
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- A relation between two pairs of rows gives a relation between their terms of first order. -/
theorem first_order_relation {S P P' Q Q' X Y : Mat σ} {z : ℂ} {δ e : ℝ} (hS : ‖S‖ ≤ 1) (hQ : Qᴴ*Q = 1) (h₁ : ‖S*P'-Q'*S‖ ≤ δ) (h₂ : ‖S*P-Q*S‖ ≤ δ)
    (h₃ : ‖P'-P*(1+z•X)‖ ≤ e) (h₄ : ‖Q'-Q*(1+z•Y)‖ ≤ e) (hX : ‖1+z•X‖ ≤ 2) : ‖z‖*‖S*X-Y*S‖ ≤ 2*e+3*δ := by
  have e₁ : Q*(z•(S*X-Y*S)) = -((S*P-Q*S)*(1+z•X))-S*(P'-P*(1+z•X))+(S*P'-Q'*S)+(Q'-Q*(1+z•Y))*S := by
    rw [smul_sub,← Matrix.mul_smul,← Matrix.smul_mul]
    generalize z•X = X'
    generalize z•Y = Y'
    noncomm_ring
  have e₂ : z•(S*X-Y*S) = Qᴴ*(Q*(z•(S*X-Y*S))) := by rw [← Matrix.mul_assoc,hQ,Matrix.one_mul]
  have hQ' : ‖Qᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact norm_isometry hQ
  rw [← norm_smul,e₂]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hQ').trans ?_)
  rw [e₁]
  have b₁ : ‖(S*P-Q*S)*(1+z•X)‖ ≤ δ*2 := (norm_mul_le _ _).trans (mul_le_mul h₂ hX (norm_nonneg _) ((norm_nonneg _).trans h₂))
  have b₂ : ‖S*(P'-P*(1+z•X))‖ ≤ e := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hS).trans h₃)
  have b₃ : ‖(Q'-Q*(1+z•Y))*S‖ ≤ e := (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hS).trans h₄)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_neg _).le le_rfl)) h₁)) b₃).trans ?_)
  linarith

/-- A relation between two unitary rows gives a relation between the changes of an operator that commutes with the matrix of the relation. -/
theorem turned_relation {S V V' A : Mat σ} {δ : ℝ} (hV : Vᴴ*V = 1) (hV' : V'ᴴ*V' = 1) (hA : Commute S A) (h : ‖S*V-V'*S‖ ≤ δ) : ‖S*(A-turnBy Vᴴ A)-(A-turnBy V'ᴴ A)*S‖ ≤ 2*‖A‖*δ := by
  have hV₁ : V*Vᴴ = 1 := mul_eq_one_comm.mp hV
  have n₁ : ‖Vᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact norm_isometry hV
  have n₂ : ‖V'ᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact norm_isometry hV'
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h
  have e₁ : S*(A-turnBy Vᴴ A)-(A-turnBy V'ᴴ A)*S = V'ᴴ*((S*V-V'*S)*turnBy Vᴴ A)-V'ᴴ*(A*(S*V-V'*S)) := by
    rw [turnBy,turnBy,conjTranspose_conjTranspose,conjTranspose_conjTranspose]
    have k₁ : V'ᴴ*((S*V-V'*S)*(Vᴴ*A*V)) = V'ᴴ*(S*A*V)-S*(Vᴴ*A*V) := by
      calc _ = V'ᴴ*(S*(V*Vᴴ)*A*V)-(V'ᴴ*V')*(S*(Vᴴ*A*V)) := by noncomm_ring
        _ = _ := by rw [hV₁,hV',Matrix.mul_one,Matrix.one_mul]
    have k₂ : V'ᴴ*(A*(S*V-V'*S)) = V'ᴴ*(A*S*V)-V'ᴴ*A*V'*S := by noncomm_ring
    rw [k₁,k₂,hA.eq,Matrix.mul_sub,Matrix.sub_mul,hA.eq]
    abel
  rw [e₁]
  have b₁ : ‖V'ᴴ*((S*V-V'*S)*turnBy Vᴴ A)‖ ≤ δ*‖A‖ := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) n₂).trans ((norm_mul_le _ _).trans
    (mul_le_mul h (turnBy_norm_eq (by rw [conjTranspose_conjTranspose]; exact hV₁) A).le (norm_nonneg _) hδ)))
  have b₂ : ‖V'ᴴ*(A*(S*V-V'*S))‖ ≤ ‖A‖*δ := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) n₂).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))))
  refine (norm_sub_le _ _).trans ((add_le_add b₁ b₂).trans (le_of_eq ?_))
  ring

/-- A relation that holds up to errors for two pairs of operators. -/
theorem relation_near {S X Y X' Y' : Mat σ} {δ a : ℝ} (hS : ‖S‖ ≤ 1) (h : ‖S*X'-Y'*S‖ ≤ δ) (hX : ‖X-X'‖ ≤ a) (hY : ‖Y-Y'‖ ≤ a) : ‖S*X-Y*S‖ ≤ δ+2*a := by
  have e₁ : S*X-Y*S = (S*X'-Y'*S)+S*(X-X')-(Y-Y')*S := by noncomm_ring
  rw [e₁]
  have b₁ : ‖S*(X-X')‖ ≤ a := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hS).trans hX)
  have b₂ : ‖(Y-Y')*S‖ ≤ a := (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hS).trans hY)
  linarith [norm_sub_le (S*X'-Y'*S+S*(X-X')) ((Y-Y')*S),norm_add_le (S*X'-Y'*S) (S*(X-X'))]

end Marks

section Products
variable {d n : ℕ} {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {R : Registers Ω ι} {x x' E : ι → Joint Ω d n}

/-- The sum of the terms of some rows, each of them moved by the rows after it. -/
def markSum (x E : ι → Joint Ω d n) : List ι → Joint Ω d n
  | [] => 0
  | i :: L => markSum x E L+turnBy (rowProduct x L)ᴴ (E i)

theorem markSum_norm (hx : ∀ i, (x i)ᴴ*x i = 1) {B : ℝ} {L : List ι} (hE : ∀ i ∈ L, ‖E i‖ ≤ B) : ‖markSum x E L‖ ≤ L.length*B := by
  induction L with
  | nil => simp [markSum]
  | cons i L ih =>
    have hu : (rowProduct x L)ᴴ*rowProduct x L = 1 := IsUnitary.prod L _ fun i _ => hx i
    have h₁ : ‖turnBy (rowProduct x L)ᴴ (E i)‖ ≤ B := by
      rw [turnBy_norm_eq (by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hu)]
      exact hE i List.mem_cons_self
    rw [markSum,List.length_cons]
    push_cast
    linarith [norm_add_le (markSum x E L) (turnBy (rowProduct x L)ᴴ (E i)),ih fun j hj => hE j (List.mem_cons_of_mem i hj)]

/-- The product of rows with small terms to first order. -/
theorem mark_expansion (hx : ∀ i, (x i)ᴴ*x i = 1) (hx' : ∀ i, (x' i)ᴴ*x' i = 1) {z : ℂ} {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 ≤ ρ) {L : List ι} (hE : ∀ i ∈ L, ‖E i‖ ≤ B)
    (h : ∀ i ∈ L, ‖x' i-x i*(1+z•E i)‖ ≤ ρ) (hz : L.length*(‖z‖*B) ≤ 1) :
    ‖rowProduct x' L-rowProduct x L*(1+z•markSum x E L)‖ ≤ L.length*(2*ρ)+(L.length*(‖z‖*B))^2 := by
  induction L with
  | nil => simp [markSum,rowProduct]
  | cons i L ih =>
    have hb : 0 ≤ ‖z‖*B := by positivity
    rw [List.length_cons] at hz ⊢
    push_cast at hz ⊢
    have hz' : L.length*(‖z‖*B) ≤ 1 := by linarith
    have h₀ := ih (fun j hj => hE j (List.mem_cons_of_mem i hj)) (fun j hj => h j (List.mem_cons_of_mem i hj)) hz'
    let p := rowProduct x L
    let p' := rowProduct x' L
    let X := markSum x E L
    have hu : pᴴ*p = 1 := IsUnitary.prod L _ fun i _ => hx i
    have hu' : p*pᴴ = 1 := mul_eq_one_comm.mp hu
    have hX : ‖z•X‖ ≤ L.length*(‖z‖*B) := by
      rw [norm_smul]
      calc _ ≤ ‖z‖*(L.length*B) := mul_le_mul_of_nonneg_left (markSum_norm hx fun j hj => hE j (List.mem_cons_of_mem i hj)) (norm_nonneg z)
        _ = _ := by ring
    have hEi : ‖z•E i‖ ≤ ‖z‖*B := by rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hE i List.mem_cons_self) (norm_nonneg z)
    have e₁ : rowProduct x' (i::L)-rowProduct x (i::L)*(1+z•markSum x E (i::L)) = x' i*(p'-p*(1+z•X))+(x' i-x i*(1+z•E i))*(p*(1+z•X))+x i*((z•E i)*(p*(z•X))) := by
      have k₁ : rowProduct x' (i::L) = x' i*p' := by rw [rowProduct,List.map_cons,List.prod_cons]; rfl
      have k₂ : rowProduct x (i::L) = x i*p := by rw [rowProduct,List.map_cons,List.prod_cons]; rfl
      have k₃ : p*(z•markSum x E (i::L)) = p*(z•X)+(z•E i)*p := by
        rw [markSum,smul_add,Matrix.mul_add]
        congr 1
        rw [turnBy,conjTranspose_conjTranspose,Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,hu',Matrix.one_mul,Matrix.smul_mul]
      have k₄ : x i*p*(1+z•markSum x E (i::L)) = x i*(p+p*(z•X)+(z•E i)*p) := by
        rw [Matrix.mul_assoc,Matrix.mul_add,Matrix.mul_one,k₃,← add_assoc]
      rw [k₁,k₂,k₄]
      generalize z•E i = E'
      generalize z•X = X'
      noncomm_ring
    have n₁ : ‖x' i‖ ≤ 1 := norm_isometry (hx' i)
    have n₂ : ‖x i‖ ≤ 1 := norm_isometry (hx i)
    have n₃ : ‖p‖ ≤ 1 := norm_isometry hu
    have n₄ : ‖1+z•X‖ ≤ 2 := by
      have := norm_isometry (U:=(1 : Joint Ω d n)) (by simp)
      linarith [norm_add_le (1 : Joint Ω d n) (z•X)]
    have b₁ : ‖x' i*(p'-p*(1+z•X))‖ ≤ L.length*(2*ρ)+(L.length*(‖z‖*B))^2 := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) n₁).trans h₀)
    have b₂ : ‖(x' i-x i*(1+z•E i))*(p*(1+z•X))‖ ≤ ρ*2 := (norm_mul_le _ _).trans (mul_le_mul (h i List.mem_cons_self)
      ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) n₃).trans n₄)) (norm_nonneg _) hρ)
    have b₃ : ‖x i*((z•E i)*(p*(z•X)))‖ ≤ (‖z‖*B)*(L.length*(‖z‖*B)) := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) n₂).trans
      ((norm_mul_le _ _).trans (mul_le_mul hEi ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) n₃).trans hX)) (norm_nonneg _) hb)))
    rw [e₁]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b₁ b₂)) b₃).trans ?_)
    have : 0 ≤ (L.length:ℝ)*(‖z‖*B)^2 := by positivity
    nlinarith [sq_nonneg (‖z‖*B)]

variable [NeZero d] {V : Network HalfSpin.rows}

/-- The matrix of a word takes the product of all rows to the product in the order of the word. -/
theorem Separate.arrange (H : Separate R x) (hc : ∀ i (F : Mat Ω), F ∈ R.commutant [i] → Commute (x i) (auxHom Ω (Cfg d n) F)) {ε : ℝ} (hε : 0 ≤ ε) {L : List (List ι)} (hL : L.flatten.Nodup)
    (h : L.Pairwise fun T T' => ∀ i ∈ T, ∀ j ∈ T', Exchanged (V.link (R.slot i) (R.slot j)) (x j) (x i) ε) (w : Word L) :
    ‖auxHom Ω (Cfg d n) (R.arrange V L w)*rowProduct x L.flatten-rowProduct x (Word.rest L w++Word.moved L w)*auxHom Ω (Cfg d n) (R.arrange V L w)‖ ≤ (L.flatten.length:ℝ)^2*ε := by
  have hu (L : List ι) : ‖rowProduct x L‖ ≤ 1 := norm_isometry (H.product_unit L)
  induction L with
  | nil =>
    change ‖auxHom Ω (Cfg d n) 1*rowProduct x []-rowProduct x []*auxHom Ω (Cfg d n) 1‖ ≤ _
    rw [map_one,Matrix.one_mul,Matrix.mul_one,sub_self,norm_zero]
    positivity
  | cons T L ih =>
    obtain ⟨j,w⟩ := w
    have h' : (T++L.flatten).Nodup := hL
    obtain ⟨hT,hA,hTA⟩ := List.nodup_append.mp h'
    obtain ⟨p₁,p₂⟩ := List.pairwise_cons.mp h
    let T₀ := T.take (T.length-j)
    let T₁ := T.drop (T.length-j)
    let A := L.flatten
    have hT₁ (i : ι) (hi : i ∈ T₁) : i ∉ A := fun hh => hTA i (List.mem_of_mem_drop hi) i hh rfl
    let S := auxHom Ω (Cfg d n) (R.sort V A T₁)
    let S' := auxHom Ω (Cfg d n) (R.arrange V L w)
    have e₀ : T = T₀++T₁ := (List.take_append_drop _ _).symm
    have hlen : T.length = T₀.length+T₁.length := by rw [← List.length_append,← e₀]
    have k₁ : ‖rowProduct x A*rowProduct x T₁*S-S*(rowProduct x T₁*rowProduct x A)‖ ≤ T₁.length*(A.length*ε) := H.exchange hc hA (hT.sublist (List.drop_sublist _ _)) hT₁ fun i hi j hj => by
      obtain ⟨T',h₁,h₂⟩ := List.mem_flatten.mp hj
      exact p₁ T' h₁ i (List.mem_of_mem_drop hi) j h₂
    have k₂ := ih hA p₂ w
    have hw₀ (i : ι) (hi : i ∈ T₀) : i ∉ A := fun hh => hTA i (List.mem_of_mem_take hi) i hh rfl
    have hT₀₁ (i : ι) (hi : i ∈ T₀) : i ∉ T₁ := fun hh => (List.nodup_append.mp (e₀ ▸ hT)).2.2 i hi i hh rfl
    have c₁ : Commute (rowProduct x T₀) S := H.outside fun i hi => hc i _ (R.sort_commutant (D:=[i]) (fun y hy => by cases List.mem_singleton.mp hy; exact hw₀ i hi)
      (fun y hy => by cases List.mem_singleton.mp hy; exact hT₀₁ i hi))
    have c₂ : Commute (rowProduct x T₀) S' := H.outside fun i hi => hc i _ (R.arrange_commutant V w (D:=[i]) fun y hy => by cases List.mem_singleton.mp hy; exact hw₀ i hi)
    have c₃ : Commute (rowProduct x T₁) S' := H.outside fun i hi => hc i _ (R.arrange_commutant V w (D:=[i]) fun y hy => by cases List.mem_singleton.mp hy; exact hT₁ i hi)
    have e₁ : auxHom Ω (Cfg d n) (R.arrange V (T::L) (j,w)) = S'*S := by
      change auxHom Ω (Cfg d n) (R.arrange V L w*R.sort V L.flatten (T.drop (T.length-j))) = _
      rw [map_mul]
    have e₂ : rowProduct x (T::L).flatten = rowProduct x T₀*(rowProduct x T₁*rowProduct x A) := by
      rw [List.flatten_cons]
      conv_lhs => rw [e₀]
      rw [List.append_assoc,rowProduct_append,rowProduct_append]
    have e₃ : rowProduct x (Word.rest (T::L) (j,w)++Word.moved (T::L) (j,w)) = rowProduct x T₀*rowProduct x (Word.rest L w++Word.moved L w)*rowProduct x T₁ := by
      change rowProduct x ((T₀++Word.rest L w)++(Word.moved L w++T₁)) = _
      rw [rowProduct_append,rowProduct_append,rowProduct_append,rowProduct_append]
      simp only [Matrix.mul_assoc]
    rw [e₁,e₂,e₃]
    let a := rowProduct x T₀
    let b := rowProduct x T₁
    let c := rowProduct x A
    let g := rowProduct x (Word.rest L w++Word.moved L w)
    have e₄ : S'*S*(a*(b*c))-a*g*b*(S'*S) = -(S'*a*(c*b*S-S*(b*c)))+a*(S'*c-g*S')*(b*S) := by
      have q₁ : S'*S*(a*(b*c)) = S'*a*(S*(b*c)) := by
        calc _ = S'*(S*a)*(b*c) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [← c₁.eq]; simp only [Matrix.mul_assoc]; rfl
      have q₂ : a*g*b*(S'*S) = a*(g*S')*(b*S) := by
        calc _ = a*g*(b*S')*S := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [c₃.eq]; simp only [Matrix.mul_assoc]; rfl
      have q₃ : S'*a*(c*b*S) = a*(S'*c)*(b*S) := by
        calc _ = (S'*a)*(c*b*S) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [← c₂.eq]; simp only [Matrix.mul_assoc]; rfl
      rw [q₁,q₂,Matrix.mul_sub,q₃,Matrix.mul_sub,Matrix.sub_mul]
      abel
    have n₁ : ‖S'‖ ≤ 1 := (aux_norm_le _).trans (norm_isometry (R.arrange_unit V hA w))
    have n₂ : ‖S‖ ≤ 1 := (aux_norm_le _).trans (norm_isometry (R.sort_unit V hT₁))
    have b₁ : ‖S'*a*(c*b*S-S*(b*c))‖ ≤ T₁.length*(A.length*ε) := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((norm_mul_le _ _).trans (mul_le_one₀ n₁ (norm_nonneg _) (hu _)))).trans k₁)
    have b₂ : ‖a*(S'*c-g*S')*(b*S)‖ ≤ (A.length:ℝ)^2*ε := (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ((norm_mul_le _ _).trans (mul_le_one₀ (hu _) (norm_nonneg _) n₂))).trans ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (hu _)).trans k₂)))
    change ‖S'*S*(a*(b*c))-a*g*b*(S'*S)‖ ≤ _
    rw [e₄]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_neg _).le.trans b₁) b₂).trans ?_)
    have e₅ : (((T::L).flatten.length : ℕ):ℝ) = T₀.length+T₁.length+A.length := by
      rw [List.flatten_cons,List.length_append,hlen]
      push_cast
      rfl
    rw [e₅]
    have : (T₁.length:ℝ)*A.length+(A.length:ℝ)^2 ≤ ((T₀.length:ℝ)+T₁.length+A.length)^2 := by
      have : (0:ℝ) ≤ T₀.length := Nat.cast_nonneg _
      have : (0:ℝ) ≤ T₁.length := Nat.cast_nonneg _
      have : (0:ℝ) ≤ A.length := Nat.cast_nonneg _
      nlinarith [mul_nonneg ‹(0:ℝ) ≤ T₁.length› ‹(0:ℝ) ≤ A.length›,mul_nonneg ‹(0:ℝ) ≤ T₀.length› ‹(0:ℝ) ≤ A.length›,mul_nonneg ‹(0:ℝ) ≤ T₀.length› ‹(0:ℝ) ≤ T₁.length›,
        sq_nonneg (T₀.length:ℝ),sq_nonneg (T₁.length:ℝ)]
    calc _ = ((T₁.length:ℝ)*A.length+(A.length:ℝ)^2)*ε := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hε

/-- The matrix of a word takes the term of all rows to the term in the order of the word. -/
theorem word_marks (H : Separate R x) (H' : Separate R x') (hc : ∀ i (F : Mat Ω), F ∈ R.commutant [i] → Commute (x i) (auxHom Ω (Cfg d n) F))
    (hc' : ∀ i (F : Mat Ω), F ∈ R.commutant [i] → Commute (x' i) (auxHom Ω (Cfg d n) F)) {ε B ρ t : ℝ} {z : ℂ} (hε : 0 ≤ ε) (hB : 0 ≤ B) (hρ : 0 ≤ ρ) (hz : ‖z‖ = t) (ht : 0 < t)
    {L : List (List ι)} (hL : L.flatten.Nodup) (h : L.Pairwise fun T T' => ∀ i ∈ T, ∀ j ∈ T', Exchanged (V.link (R.slot i) (R.slot j)) (x j) (x i) ε)
    (h' : L.Pairwise fun T T' => ∀ i ∈ T, ∀ j ∈ T', Exchanged (V.link (R.slot i) (R.slot j)) (x' j) (x' i) ε) (hE : ∀ i ∈ L.flatten, ‖E i‖ ≤ B)
    (hx : ∀ i ∈ L.flatten, ‖x' i-x i*(1+z•E i)‖ ≤ ρ) (w : Word L) {N : ℝ} (hN : N = L.flatten.length) :
    ‖auxHom Ω (Cfg d n) (R.arrange V L w)*markSum x E L.flatten-markSum x E (Word.rest L w++Word.moved L w)*auxHom Ω (Cfg d n) (R.arrange V L w)‖ ≤
      (4*N*ρ+2*N^2*B^2*t^2+3*N^2*ε)/t := by
  let S := auxHom Ω (Cfg d n) (R.arrange V L w)
  let L' := Word.rest L w++Word.moved L w
  have hp := Word.perm L w
  have hlen : ((L'.length : ℕ):ℝ) = N := by rw [hN,hp.length_eq]
  have hN₀ : 0 ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  have hE' (i : ι) (hi : i ∈ L') : ‖E i‖ ≤ B := hE i (hp.mem_iff.mp hi)
  have hx' (i : ι) (hi : i ∈ L') : ‖x' i-x i*(1+z•E i)‖ ≤ ρ := hx i (hp.mem_iff.mp hi)
  have hS : ‖S‖ ≤ 1 := (aux_norm_le _).trans (norm_isometry (R.arrange_unit V hL w))
  have hX : ‖markSum x E L.flatten‖ ≤ N*B := by rw [hN]; exact markSum_norm H.unit hE
  have hY : ‖markSum x E L'‖ ≤ N*B := by rw [← hlen]; exact markSum_norm H.unit hE'
  rw [le_div_iff₀ ht]
  by_cases hs : N*(t*B) ≤ 1
  · have k₁ := H'.arrange hc' hε hL h' w
    have k₂ := H.arrange hc hε hL h w
    have k₃ := mark_expansion H.unit H'.unit hB hρ hE hx (by rw [hz,← hN]; exact hs)
    have k₄ := mark_expansion H.unit H'.unit hB hρ hE' hx' (by rw [hz,hlen]; exact hs)
    rw [← hN] at k₁ k₂ k₃
    rw [hlen] at k₄
    have n₄ : ‖1+z•markSum x E L.flatten‖ ≤ 2 := by
      have a₁ := norm_isometry (U:=(1 : Joint Ω d n)) (by simp)
      have a₂ : ‖z•markSum x E L.flatten‖ ≤ 1 := by
        rw [norm_smul,hz]
        refine (mul_le_mul_of_nonneg_left hX ht.le).trans (le_trans (le_of_eq ?_) hs)
        ring
      linarith [norm_add_le (1 : Joint Ω d n) (z•markSum x E L.flatten)]
    have k₅ := first_order_relation hS (H.product_unit L') k₁ k₂ k₃ k₄ n₄
    rw [hz] at k₅
    rw [mul_comm]
    refine k₅.trans (le_of_eq ?_)
    ring
  · push Not at hs
    have k₁ : ‖S*markSum x E L.flatten-markSum x E L'*S‖ ≤ 2*(N*B) := by
      refine (norm_sub_le _ _).trans ?_
      have a₁ := (norm_mul_le S (markSum x E L.flatten)).trans ((mul_le_of_le_one_left (norm_nonneg _) hS).trans hX)
      have a₂ := (norm_mul_le (markSum x E L') S).trans ((mul_le_of_le_one_right (norm_nonneg _) hS).trans hY)
      linarith
    have a₃ : 0 ≤ N*(t*B) := by positivity
    calc _ ≤ 2*(N*B)*t := mul_le_mul_of_nonneg_right k₁ ht.le
      _ = 2*(N*(t*B))*1 := by ring
      _ ≤ 2*(N*(t*B))*(N*(t*B)) := by gcongr
      _ = 2*N^2*B^2*t^2 := by ring
      _ ≤ _ := by
        have : 0 ≤ 4*N*ρ := by positivity
        have : 0 ≤ 3*N^2*ε := by positivity
        linarith

end Products

section Patterns
variable {d : ℕ} [NeZero d] {Ω ι : Type} [Fintype Ω] [DecidableEq Ω] {R : Registers Ω ι}

theorem arrival_marks {e n : ℕ} {c μ : ℝ} {P : RegisterRows R d e c} {η : Bond d} {τ : ι → ℝ} (E : RegisterEnds P η n τ μ) (L : List ι) :
    E.arrivals L = markSum (liftedRow P 0 (n+1)) (fun i => extendStar (Cfg d (n+1)) (R.put i) (E.arrival i)) L := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [RegisterEnds.arrivals,markSum,ih,list_rows]

/-- A matrix that exchanges the rows and the small end terms of two lists also exchanges their complete end terms. -/
theorem incoming_relation {e n : ℕ} {c μ : ℝ} {P : RegisterRows R d e c} {η : Bond d} {τ : ι → ℝ} (E : RegisterEnds P η n τ μ) (hn : e ≤ n+1) {W : Mat Ω} (hW : Wᴴ*W = 1) {L L' : List ι} {δ ε σ : ℝ}
    (h : ‖auxHom Ω (Cfg d (n+1)) W*E.arrivals L-E.arrivals L'*auxHom Ω (Cfg d (n+1)) W‖ ≤ δ)
    (h' : ‖auxHom Ω (Cfg d (n+1)) W*rowProduct (liftedRow P 0 (n+1)) L-rowProduct (liftedRow P 0 (n+1)) L'*auxHom Ω (Cfg d (n+1)) W‖ ≤ ε) (hσ : (L.map τ).sum ≤ σ) (hσ' : (L'.map τ).sum ≤ σ) :
    ‖auxHom Ω (Cfg d (n+1)) W*E.incoming L-E.incoming L'*auxHom Ω (Cfg d (n+1)) W‖ ≤ δ+2*μ*ε+2*σ := by
  let S := auxHom Ω (Cfg d (n+1)) W
  let A : Joint Ω d (n+1) := siteHom Ω (Cfg d (n+1)) E.first
  let V (L : List ι) : Joint Ω d (n+1) := (P.list (n+1) L 0 (n+1) : Joint Ω d (n+1))
  have hS : ‖S‖ ≤ 1 := (aux_norm_le _).trans (norm_isometry hW)
  have hA : ‖A‖ ≤ μ := (norm_siteHom _ _).trans E.first_norm
  have hε : 0 ≤ ε := (norm_nonneg _).trans h'
  rw [← list_rows,← list_rows] at h'
  have g₂ : ‖S*(A-turnBy (V L)ᴴ A)-(A-turnBy (V L')ᴴ A)*S‖ ≤ 2*μ*ε := by
    have hcomm : Commute S A := aux_site_comm _ _
    refine (turned_relation (RegisterEnds.list_unit L 0 (n+1)).2 (RegisterEnds.list_unit L' 0 (n+1)).2 hcomm h').trans ?_
    gcongr
  have g₅ : ‖S*(E.arrivals L+(A-turnBy (V L)ᴴ A))-(E.arrivals L'+(A-turnBy (V L')ᴴ A))*S‖ ≤ δ+2*μ*ε := by
    have k₁ : S*(E.arrivals L+(A-turnBy (V L)ᴴ A))-(E.arrivals L'+(A-turnBy (V L')ᴴ A))*S =
        (S*E.arrivals L-E.arrivals L'*S)+(S*(A-turnBy (V L)ᴴ A)-(A-turnBy (V L')ᴴ A)*S) := by rw [Matrix.mul_add,Matrix.add_mul]; abel
    rw [k₁]
    exact (norm_add_le _ _).trans (add_le_add h g₂)
  exact relation_near hS g₅ ((E.incoming_near hn L).trans hσ) ((E.incoming_near hn L').trans hσ')

/-- The total error of the exchange of the end terms. -/
theorem end_numbers {μ c x f D N n t ε s : ℝ} (hμ : 0 ≤ μ) (hx : 0 ≤ x) (hf : 0 ≤ f) (hD : 0 ≤ D) (hN : 0 ≤ N) (hN' : N ≤ N^2) (hn : 0 ≤ n) (ht : 0 < t) (ht' : t ≤ 1)
    (hs₀ : 0 ≤ s) (hs : s ≤ 2*(n+2)) (hε : ε = s*(x*t^2)) : (4*N*(2*μ*t^2)+2*N^2*c^2*t^2+3*N^2*ε)/t+2*f*(N^2*ε)+2*(N*(s*D*t^2)) ≤ (8*μ+2*c^2+(6+4*f)*x+4*D)*N^2*(n+2)*t := by
  have hε' : ε ≤ 2*x*(n+2)*t^2 := by
    rw [hε]
    calc _ ≤ (2*(n+2))*(x*t^2) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by ring
  have htt : t^2 ≤ t := by nlinarith
  have a₀ : (4*N*(2*μ*t^2)+2*N^2*c^2*t^2+3*N^2*ε)/t ≤ (8*μ+2*c^2+6*x)*N^2*(n+2)*t := by
    rw [div_le_iff₀ ht]
    have a₁ : 4*N*(2*μ*t^2) ≤ 8*μ*N^2*(n+2)*t^2 := by
      have : N ≤ N^2*(n+2) := hN'.trans (le_mul_of_one_le_right (by positivity) (by linarith))
      calc _ = 8*μ*t^2*N := by ring
        _ ≤ 8*μ*t^2*(N^2*(n+2)) := by gcongr
        _ = _ := by ring
    have a₂ : 2*N^2*c^2*t^2 ≤ 2*c^2*N^2*(n+2)*t^2 := by
      have : (1:ℝ) ≤ n+2 := by linarith
      calc _ = 2*c^2*N^2*t^2*1 := by ring
        _ ≤ 2*c^2*N^2*t^2*(n+2) := by gcongr
        _ = _ := by ring
    have a₃ : 3*N^2*ε ≤ 6*x*N^2*(n+2)*t^2 := by
      calc _ ≤ 3*N^2*(2*x*(n+2)*t^2) := by gcongr
        _ = _ := by ring
    calc _ ≤ 8*μ*N^2*(n+2)*t^2+2*c^2*N^2*(n+2)*t^2+6*x*N^2*(n+2)*t^2 := add_le_add (add_le_add a₁ a₂) a₃
      _ = _ := by ring
  have a₄ : 2*f*(N^2*ε) ≤ 4*f*x*N^2*(n+2)*t := by
    have : ε ≤ 2*x*(n+2)*t := hε'.trans (by gcongr)
    calc _ ≤ 2*f*(N^2*(2*x*(n+2)*t)) := by gcongr
      _ = _ := by ring
  have a₅ : 2*(N*(s*D*t^2)) ≤ 4*D*N^2*(n+2)*t := by
    calc _ ≤ 2*(N^2*((2*(n+2))*D*t)) := by gcongr
      _ = _ := by ring
  calc _ ≤ (8*μ+2*c^2+6*x)*N^2*(n+2)*t+4*f*x*N^2*(n+2)*t+4*D*N^2*(n+2)*t := add_le_add (add_le_add a₀ a₄) a₅
    _ = _ := by ring

variable {S : Cartesian (One d)} {γ : Type} [Fintype γ] [DecidableEq γ] {P₀ : Pattern S γ} {κ : ℝ} {η : Bond d} {m : ℕ} {f : Completion S}

/-- The rows of the registers when the spin at the first site is rescaled as a correction. -/
def markedRow (R : Registers Ω ι) {r L p : ℕ} {b u : ℝ} (h : (P₀.tagged κ).Passes r) (hw : ∀ c, (P₀.tagged κ).width c ≤ r) (hR : ∀ i, Ready L (2*(P₀.tagged κ).size L) b p (R.size i)) (hu : |u| ≤ 1/2)
    (e n : ℕ) {y : ℝ} (hy : |1+y| ≤ 2) (i : ι) : Joint Ω d (n+1) :=
  extendStar (Cfg d (n+1)) (R.put i)
    ((((h.tested hw (n+1)).rescale (none,0) (1+y)).intervals (((P₀.tagged κ).windows (n+1) L).rescale (none,0) hy) (hR i)).whole hu e 0 (n+1))

/-- The constant for the exchange of the end terms. -/
def endPrice (P₀ : Pattern S γ) (κ : ℝ) (η : Bond d) (f : Completion S) (L a e : ℕ) : ℝ :=
  8*Cartesian.Family.markCost L (a+2) ((P₀.tagged κ).size L)+2*registerCost (P₀.tagged κ) L (a+2) e^2+
    (6+4*f.size)*(exchangeCost L a e ((P₀.tagged κ).size L)+exchangeCost L a e (2*(P₀.tagged κ).size L))+4*trainPrice P₀ κ η f L (a+2) e

theorem marked_commutant {r L e p : ℕ} {b u : ℝ} (h : (P₀.tagged κ).Passes r) (hw : ∀ c, (P₀.tagged κ).width c ≤ r) (hR : ∀ i, Ready L (2*(P₀.tagged κ).size L) b p (R.size i)) (hu : |u| ≤ 1/2)
    (n : ℕ) {y : ℝ} (hy : |1+y| ≤ 2) (i : ι) {F : Mat Ω} (hF : F ∈ R.commutant [i]) : Commute (markedRow R h hw hR hu e n hy i) (auxHom Ω (Cfg d (n+1)) F) :=
  extendStar_commutes _ _ _ fun X => hF i (List.mem_singleton.mpr rfl) X

theorem marked_separate {r L e p : ℕ} {b u : ℝ} (h : (P₀.tagged κ).Passes r) (hw : ∀ c, (P₀.tagged κ).width c ≤ r) (hR : ∀ i, Ready L (2*(P₀.tagged κ).size L) b p (R.size i)) (hu : |u| ≤ 1/2)
    (n : ℕ) {y : ℝ} (hy : |1+y| ≤ 2) : Separate R (markedRow R h hw hR hu e n hy) where
  unit i := by
    have h₁ (X : unitary (Joint (SymIdx 2 (R.size i)) d (n+1))) : (extendStar (Cfg d (n+1)) (R.put i) (X : Joint (SymIdx 2 (R.size i)) d (n+1)))ᴴ*extendStar (Cfg d (n+1)) (R.put i) X = 1 := by
      rw [RegisterEnds.lift_star,← map_mul]
      exact (congrArg _ (Unitary.coe_star_mul_self X)).trans (map_one _)
    exact h₁ _
  apart i j hij F := marked_commutant h hw hR hu n hy i (R.put_commutant (by simpa using hij) F)

/-- The matrix of a word takes the energy at the first sites from the original order of the registers to the order of the word. -/
theorem word_ends (hη : Isotropic η S) (hB : P₀.Boundary η f κ m) {r : ℕ} (h : (P₀.tagged κ).Passes r) (hw : ∀ c, (P₀.tagged κ).width c ≤ r) {L₀ e q : ℕ} {b z : ℝ}
    (hR : ∀ i, Ready L₀ ((P₀.tagged κ).size L₀) b (2*q+2) (R.size i)) (hR' : ∀ i, Ready L₀ (2*(P₀.tagged κ).size L₀) b (2*q+2) (R.size i)) (hu : |z| ≤ 1/2) (ha : |z| ≤ b/2)
    (hz : z ≠ 0) (hz₂ : |z| ≤ 1/8) (hs : ∀ i, 4 ≤ R.size i) (he : 0 < e) (hl : 2*(2*q+2)*r+1 ≤ e) (hm : m+1 ≤ e) (hL₀ : 2*e+1 ≤ L₀) {n : ℕ} (hn : e ≤ n)
    {V : Network HalfSpin.rows} (hV : V.u = z⁻¹) {L : List (List ι)} (hL : L.flatten.Nodup) (hsize : L.Pairwise fun T T' => ∀ i ∈ T, ∀ j ∈ T', 2*R.size i ≤ R.size j) {y : ℕ} (hy : 1 ≤ y)
    (hRy : ∀ i ∈ L.flatten, y ≤ R.size i) (w : Word L) :
    let E := patternEnds (R:=R) hη hB h hw hR hu ha hs (Nat.succ_pos _) he hl hm hL₀ n
    ‖auxHom Ω (Cfg d (n+1)) (R.arrange V L w)*E.incoming L.flatten-E.incoming (Word.rest L w++Word.moved L w)*auxHom Ω (Cfg d (n+1)) (R.arrange V L w)‖ ≤
      endPrice P₀ κ η f L₀ (2*q) e*(L.flatten.length:ℝ)^2*(n+2)/(y:ℝ)^q := by
  intro E
  let T := P₀.tagged κ
  let K := T.size L₀
  let p := 2*q+2
  let N : ℝ := L.flatten.length
  let t : ℝ := 1/(y:ℝ)^q
  have hy₁ : (1:ℝ) ≤ y := by exact_mod_cast hy
  have hyq : (1:ℝ) ≤ (y:ℝ)^q := one_le_pow₀ hy₁
  have ht : 0 < t := by positivity
  have ht₁ : t ≤ 1 := (div_le_one (by positivity)).mpr hyq
  have ht' : |t| ≤ 1 := by rwa [abs_of_pos ht]
  have hc : |1+t| ≤ 2 := by rw [abs_of_pos (by linarith)]; linarith
  let P := patternRows R h hw hR hu ha hs (Nat.succ_pos (2*q+1)) he (by omega) hL₀
  let x : ι → Joint Ω d (n+1) := liftedRow P 0 (n+1)
  let x' := markedRow R h hw hR' hu e n hc
  let G : ι → Joint Ω d (n+1) := fun i => extendStar (Cfg d (n+1)) (R.put i) (E.arrival i)
  let c := registerCost T L₀ p e
  let μ := Cartesian.Family.markCost L₀ p K
  let x₁ := exchangeCost L₀ (2*q) e K
  let x₂ := exchangeCost L₀ (2*q) e (2*K)
  have hc₀ : 0 ≤ c := (registerCost_parts L₀ p e).1
  have hμ : 0 ≤ μ := Cartesian.Family.markCost_nonneg _ _ _
  have hx₁ : 0 ≤ x₁ := exchangeCost_nonneg _ _ _ _
  have hx₂ : 0 ≤ x₂ := exchangeCost_nonneg _ _ _ _
  let ε := (2*((n+1 : ℕ):ℝ)+1)*((x₁+x₂)*t^2)
  have hε : 0 ≤ ε := by positivity
  have htt : t^2 = 1/(y:ℝ)^(2*q) := by simp only [t]; rw [div_pow,one_pow,← pow_mul,mul_comm q]
  have hinv (i : ι) (hi : i ∈ L.flatten) (a : ℕ) (hqa : 2*q ≤ a) : 1/(R.size i : ℝ)^a ≤ t^2 := by
    rw [htt]
    have : (y:ℝ) ≤ R.size i := by exact_mod_cast hRy i hi
    exact one_div_le_one_div_of_le (by positivity) ((pow_le_pow_right₀ hy₁ hqa).trans (pow_le_pow_left₀ (by positivity) this a))
  have hmem {T' : List ι} (h' : T' ∈ L) {i : ι} (hi : i ∈ T') : i ∈ L.flatten := List.mem_flatten.mpr ⟨T',h',hi⟩
  have hne (T₁ T₂ : List ι) (h₁ : T₁ ∈ L) (i j : ι) (hi : i ∈ T₁) (hj : j ∈ T₂) (hij : 2*R.size i ≤ R.size j) : j ≠ i := by
    rintro rfl
    have := hs j
    omega
  have h₁ : L.Pairwise fun T T' => ∀ i ∈ T, ∀ j ∈ T', Exchanged (V.link (R.slot i) (R.slot j)) (x j) (x i) ε := by
    refine hsize.imp_of_mem fun {T₁ T₂} m₁ m₂ hT i hi j hj => ?_
    refine (family_exchange (h.tested hw (n+1)) (T.windows (n+1) L₀) hz hu ha hz₂ he (by omega) hL₀ R (hR i) (hR j) (hs i) hV (hne T₁ T₂ m₁ i j hi hj (hT i hi j hj)) (hT i hi j hj) (n+1)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_one_div]
    exact mul_le_mul (le_add_of_nonneg_right hx₂) (hinv i (hmem m₁ hi) _ le_rfl) (by positivity) (by positivity)
  have h₂ : L.Pairwise fun T T' => ∀ i ∈ T, ∀ j ∈ T', Exchanged (V.link (R.slot i) (R.slot j)) (x' j) (x' i) ε := by
    refine hsize.imp_of_mem fun {T₁ T₂} m₁ m₂ hT i hi j hj => ?_
    refine (family_exchange ((h.tested hw (n+1)).rescale (none,0) (1+t)) ((T.windows (n+1) L₀).rescale (none,0) hc) hz hu ha hz₂ he (by omega) hL₀ R (hR' i) (hR' j) (hs i) hV
      (hne T₁ T₂ m₁ i j hi hj (hT i hi j hj)) (hT i hi j hj) (n+1)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← mul_one_div]
    exact mul_le_mul (le_add_of_nonneg_left hx₁) (hinv i (hmem m₁ hi) _ le_rfl) (by positivity) (by positivity)
  have h₃ (i : ι) (_ : i ∈ L.flatten) : ‖G i‖ ≤ c := (RegisterEnds.lift_norm i _).trans ((E.enter_near i).trans (div_le_self hc₀ (by exact_mod_cast (by have := hs i; omega : 1 ≤ R.size i))))
  have hG (i : ι) : E.arrival i = (T.family (n+1)).entrance (T.inside (n+1)) p (R.size i) e 0 z (none,0) := enter_split h hw (hR i) hu n
  have h₄ (i : ι) (hi : i ∈ L.flatten) : ‖x' i-x i*(1+(Complex.I*t:ℂ)•G i)‖ ≤ 2*μ*t^2 := by
    have k₁ := (h.tested hw (n+1)).marked_row (T.windows (n+1) L₀) (hR i) (hR' i) (hs i) hu ha (i:=(none,0)) (d:=e) (n:=n+1) rfl rfl (by omega) (by omega) (by omega) ht' hc
    have k₂ : x' i-x i*(1+(Complex.I*t:ℂ)•G i) = extendStar (Cfg d (n+1)) (R.put i) (((((h.tested hw (n+1)).rescale (none,0) (1+t)).intervals ((T.windows (n+1) L₀).rescale (none,0) hc) (hR' i)).whole hu e 0 (n+1) :
        Joint (SymIdx 2 (R.size i)) d (n+1))-(((h.tested hw (n+1)).intervals (T.windows (n+1) L₀) (hR i)).whole hu e 0 (n+1) : Joint (SymIdx 2 (R.size i)) d (n+1))*
          (1+(Complex.I*t:ℂ)•(T.family (n+1)).entrance (T.inside (n+1)) p (R.size i) e 0 z (none,0))) := by
      rw [map_sub,map_mul,map_add,map_one,map_smul,← hG i]
      rfl
    rw [k₂]
    refine (RegisterEnds.lift_norm i _).trans (k₁.trans ?_)
    have := mul_le_mul_of_nonneg_left (hinv i hi p (by omega)) hμ
    calc _ ≤ μ*(t^2+t^2) := mul_le_mul_of_nonneg_left (add_le_add le_rfl (hinv i hi p (by omega))) hμ
      _ = _ := by ring
  have hz' : ‖(Complex.I*t:ℂ)‖ = t := by rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have main := word_marks (z:=Complex.I*t) (E:=G) (lifted_separate P 0 (n+1)) (marked_separate h hw hR' hu n hc) (fun i F hF => lifted_commutant P 0 (n+1) i hF) (fun i F hF => marked_commutant h hw hR' hu n hc i hF)
    hε hc₀ (by positivity) hz' ht hL h₁ h₂ h₃ h₄ w (N:=N) rfl
  rw [← arrival_marks,← arrival_marks] at main
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hN₂ : N ≤ N^2 := by
    have : L.flatten.length ≤ L.flatten.length^2 := Nat.le_self_pow (by norm_num) _
    simp only [N]
    exact_mod_cast this
  let D := trainPrice P₀ κ η f L₀ p e
  have hD : 0 ≤ D := (windowPrice_nonneg ..).trans (trainPrice_le η f L₀ p e)
  let L' := Word.rest L w++Word.moved L w
  have hp := Word.perm L w
  have hsum (M : List ι) (hM : ∀ i ∈ M, i ∈ L.flatten) (hlen : M.length = L.flatten.length) : (M.map fun i => (2*((n+1 : ℕ):ℝ)+1)*D/(R.size i:ℝ)^p).sum ≤ N*((2*((n+1 : ℕ):ℝ)+1)*D*t^2) := by
    refine (List.sum_le_length_nsmul _ _ fun y hy => ?_).trans_eq (by rw [List.length_map,nsmul_eq_mul,hlen])
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (hinv i (hM i hi) p (by omega)) (by positivity)
  have g₁ := (lifted_separate P 0 (n+1)).arrange (V:=V) (fun i F hF => lifted_commutant P 0 (n+1) i hF) hε hL h₁ w
  refine (incoming_relation E (by omega) (R.arrange_unit V hL w) main g₁ (hsum _ (fun _ hi => hi) rfl) (hsum L' (fun i hi => hp.mem_iff.mp hi) hp.length_eq)).trans ?_
  have hs' : 2*((n+1 : ℕ):ℝ)+1 ≤ 2*((n:ℝ)+2) := by push_cast; linarith
  refine (end_numbers hμ (add_nonneg hx₁ hx₂) f.size_nonneg hD hN hN₂ (Nat.cast_nonneg n) ht ht₁ (by positivity) hs' rfl).trans (le_of_eq ?_)
  rw [mul_one_div]
  rfl

end Patterns
end Kpz.ThermalCorrected
