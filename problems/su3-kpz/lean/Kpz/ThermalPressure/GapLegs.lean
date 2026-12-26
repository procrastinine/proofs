import Kpz.ThermalPressure.GapClass
import Kpz.ThermalDefect.SiteRepresentation

/-!
# Transport through a product of fundamental sites

A larger spin is contained in a product of fundamental sites, and a gate on
this spin is the restriction of an ordered product of matrices, one for each
site. When these matrices are close to one unitary gate, the scalar in this
restriction has modulus close to one. If each factor moves a sequence of
register matrices by one step, up to a small error, then the restricted gate
moves it by as many steps as there are sites.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Rows.Gate
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.Profile Kpz.Profile.Scatter
open Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalPressure.Kernel

section Isometry
variable {E F : Type} [Fintype E] [DecidableEq E] [Nonempty E] [Fintype F] [DecidableEq F]

/-- A compression by an isometry does not increase the Hilbert–Schmidt norm. -/
lemma compress_hn {J : Matrix E F ℂ} (hJ : Jᴴ * J = 1) (T : Matrix E E ℂ) : hn (Jᴴ * T * J) ≤ hn T := by
  let P := J * Jᴴ
  have hP : Pᴴ = P := by unfold P; rw [conjTranspose_mul,conjTranspose_conjTranspose]
  have hPP : P * P = P := by
    unfold P
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Jᴴ,hJ,Matrix.one_mul]
  have hn₁ : ‖P‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self P
    rw [hP,hPP] at h
    by_contra! hc
    nlinarith
  have he : hn (Jᴴ * T * J) = hn (P * T * P) := by
    refine (sq_eq_sq₀ (hn_nonneg _) (hn_nonneg _)).mp ?_
    rw [hn_sq,hn_sq]
    congr 1
    calc
      _ = trace (Jᴴ * (Tᴴ * P * T * J)) := by
        simp only [P,conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc]
      _ = trace (Tᴴ * P * T * P) := by
        rw [Matrix.trace_mul_comm]; simp only [P,Matrix.mul_assoc]
      _ = trace (P * (Tᴴ * P * T * P)) := by
        rw [Matrix.trace_mul_comm P]
        simp only [Matrix.mul_assoc,hPP]
      _ = _ := by
        rw [conjTranspose_mul (P*T) P,conjTranspose_mul P T,hP]
        congr 1
        rw [show P * (Tᴴ * P) * (P * T * P) = P * Tᴴ * (P * P) * T * P by simp only [Matrix.mul_assoc],hPP]
        simp only [Matrix.mul_assoc]
  rw [he]
  calc
    _ ≤ hn (P * T) * ‖P‖ := Gap.right_hn _ _
    _ ≤ hn (P * T) := mul_le_of_le_one_right (hn_nonneg _) hn₁
    _ ≤ ‖P‖ * hn T := Gap.left_hn _ _
    _ ≤ _ := mul_le_of_le_one_left (hn_nonneg _) hn₁

end Isometry

section Words
variable {E : Type} [Fintype E] [DecidableEq E] [Nonempty E]

/-- A product of matrices near unitary ones. -/
lemma word_near {P : Type} {T G : P → Matrix E E ℂ} {a : ℝ} (ha : 0 ≤ a)
    (hG : ∀ p, ‖G p‖ ≤ 1) (hT : ∀ p, ‖T p‖ ≤ 2) (h : ∀ p, ‖T p - G p‖ ≤ a) (l : List P) :
    ‖(l.map T).prod‖ ≤ 2^l.length ∧ ‖(l.map G).prod‖ ≤ 1 ∧
      ‖(l.map T).prod - (l.map G).prod‖ ≤ l.length*2^l.length*a := by
  induction l with
  | nil => simp [norm_one]
  | cons p l ih =>
    obtain ⟨h₁,h₂,h₃⟩ := ih
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    refine ⟨?_,?_,?_⟩
    · rw [_root_.pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul (hT p) h₁ (norm_nonneg _) (by norm_num))
    · exact (norm_mul_le _ _).trans (mul_le_one₀ (hG p) (norm_nonneg _) h₂)
    · have e : T p * (l.map T).prod - G p * (l.map G).prod =
          T p * ((l.map T).prod - (l.map G).prod) + (T p - G p) * (l.map G).prod := by noncomm_ring
      rw [e]
      have b₁ := (norm_mul_le (T p) ((l.map T).prod - (l.map G).prod)).trans
        (mul_le_mul (hT p) h₃ (norm_nonneg _) (by norm_num))
      have b₂ := (norm_mul_le (T p - G p) (l.map G).prod).trans
        (mul_le_mul (h p) h₂ (norm_nonneg _) ha)
      have b₃ : (1:ℝ) ≤ 2^(l.length+1) := one_le_pow₀ (by norm_num)
      refine (norm_add_le _ _).trans ((add_le_add b₁ b₂).trans ?_)
      push_cast
      have : 2^(l.length+1) = (2:ℝ)*2^l.length := _root_.pow_succ' _ _
      rw [this] at b₃ ⊢
      nlinarith [mul_le_mul_of_nonneg_right b₃ ha]

/-- A product moves a sequence by its length. -/
lemma product_moves {P : Type} {T : P → Matrix E E ℂ} {X : ℕ → Matrix E E ℂ} {δ : ℝ} {N : ℕ}
    (hT : ∀ p, ‖T p‖ ≤ 2) (h : ∀ p, ∀ j < N, normalizedHS (T p * X j - X (j+1) * T p) ≤ δ)
    (l : List P) {j : ℕ} (hj : j + l.length ≤ N) :
    normalizedHS ((l.map T).prod * X j - X (j+l.length) * (l.map T).prod) ≤ l.length*2^l.length*δ := by
  induction l with
  | nil =>
    have : normalizedHS (0 : Matrix E E ℂ) = 0 := by
      have := hs_smul 0 (0 : Matrix E E ℂ)
      rwa [zero_smul,norm_zero,zero_mul] at this
    simp [this]
  | cons p l ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons] at hj ⊢
    have h₁ := ih (by omega)
    have h₂ := h p (j+l.length) (by omega)
    have hδ : 0 ≤ δ := (normalizedHS_nonneg _).trans h₂
    have hw := (word_near (G:=fun _ => (0:Matrix E E ℂ)) (a:=2) (by norm_num) (fun _ => by simp) hT
      (fun p => by simpa using hT p) l).1
    have e : T p * (l.map T).prod * X j - X (j+(l.length+1)) * (T p * (l.map T).prod) =
        T p * ((l.map T).prod * X j - X (j+l.length) * (l.map T).prod) +
          (T p * X (j+l.length) - X (j+l.length+1) * T p) * (l.map T).prod := by
      rw [← add_assoc]; noncomm_ring
    rw [e]
    have b₁ := (hs_mul_left (T p) ((l.map T).prod * X j - X (j+l.length) * (l.map T).prod)).trans
      (mul_le_mul (hT p) h₁ (normalizedHS_nonneg _) (by norm_num))
    have b₂ := (hs_mul_right (T p * X (j+l.length) - X (j+l.length+1) * T p) (l.map T).prod).trans
      (mul_le_mul h₂ hw (norm_nonneg _) hδ)
    refine (normalizedHS_add_le _ _).trans ((add_le_add b₁ b₂).trans ?_)
    push_cast
    have h₃ : 2^(l.length+1) = (2:ℝ)*2^l.length := _root_.pow_succ' _ _
    have h₄ : (0:ℝ) ≤ 2^l.length*δ := by positivity
    rw [h₃]
    nlinarith

end Words

section Legs
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d p l : ℕ} [NeZero d] [NeZero p]

omit [Nonempty α] [NeZero d] in
lemma leg_norm (i : Fin l) (X : PairM α (Fin d)) : ‖(thA i X : PairM α (Cfg d l))‖ ≤ ‖X‖ :=
  NonUnitalStarAlgHom.norm_apply_le ({ thA (d:=d) i with
    map_star' := thA_conjTranspose i } : PairM α (Fin d) →⋆ₐ[ℂ] PairM α (Cfg d l)) X

lemma leg_hs (i : Fin l) (X : PairM α (Fin d)) :
    normalizedHS (thA i X : PairM α (Cfg d l)) = normalizedHS X :=
  normalizedHS_hom ({ thA (d:=d) i with
    map_star' := thA_conjTranspose i } : PairM α (Fin d) →⋆ₐ[ℂ] PairM α (Cfg d l)) X

lemma gate_norm (G : Gate α d) : ‖G.R‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self G.R
  rw [G.unit_left,norm_one] at h
  nlinarith [norm_nonneg G.R]

/-- The cost of the passage from a product of sites to one spin. -/
def legCost (d l : ℕ) : ℝ := 2 * (Real.sqrt (d^l:ℕ) * (l*2^l))

lemma legCost_nonneg (d l : ℕ) : 0 ≤ legCost d l := by unfold legCost; positivity

/-- A gate that is the restriction of a product of legs moves a sequence by the number of legs. -/
theorem legs_move {J : Matrix (Cfg d l) (Fin p) ℂ} (hJ : Jᴴ * J = 1) {T : Fin l → PairM α (Fin d)}
    {G : Gate α d} {W : Gate α p} {c : ℂ} (h : Restricts J (orderedSlots T) (c • W.R)) {a : ℝ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hs : l*2^l*a ≤ 1/4) (hT : ∀ i, ‖T i - G.R‖ ≤ a)
    {X : ℕ → Mat α} {δ : ℝ} {N : ℕ}
    (hX : ∀ i, ∀ j < N, normalizedHS (T i * auxHom α (Fin d) (X j) - auxHom α (Fin d) (X (j+1)) * T i) ≤ δ)
    {j : ℕ} (hj : j+l ≤ N) :
    normalizedHS (W.R * auxHom α (Fin p) (X j) - auxHom α (Fin p) (X (j+l)) * W.R) ≤ legCost d l * δ := by
  let K : Matrix (α × Cfg d l) (α × Fin p) ℂ := (1:Mat α) ⊗ₖ J
  have hK : Kᴴ * K = 1 := by
    unfold K
    rw [conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,Matrix.one_mul,hJ,one_kronecker_one]
  have hr : orderedSlots T * K = K * (c • W.R) := h
  have hKa (Y : Mat α) : auxHom α (Cfg d l) Y * K = K * auxHom α (Fin p) Y := by
    unfold K
    rw [auxHom_apply,auxHom_apply,← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul,
      Matrix.one_mul,Matrix.mul_one]
  have hKn : ‖K‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self K
    rw [hK,norm_one] at h
    nlinarith [norm_nonneg K]
  have hKn' : ‖Kᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hT₂ (i : Fin l) : ‖T i‖ ≤ 2 := by
    have := norm_add_le (T i - G.R) G.R
    rw [sub_add_cancel] at this
    linarith [hT i,gate_norm G]
  have hll : (List.finRange l).length = l := List.length_finRange
  -- the scalar in the restriction
  have hw := word_near (T:=fun i : Fin l => (thA i (T i) : PairM α (Cfg d l)))
    (G:=fun i : Fin l => (thA i G.R : PairM α (Cfg d l))) ha
    (fun i => (leg_norm i _).trans (gate_norm G)) (fun i => (leg_norm i _).trans (hT₂ i))
    (fun i => by rw [← map_sub]; exact (leg_norm i _).trans (hT i)) (List.finRange l)
  rw [hll] at hw
  set O := orderedSlots T with hO
  set O₀ := orderedSlots (fun _ : Fin l => G.R) with hO₀
  have hu : O₀ᴴ * O₀ = 1 := by
    have h₁ (l' : List (Fin l)) : ((l'.map fun i => (thA i G.R : PairM α (Cfg d l))).prod)ᴴ *
        (l'.map fun i => (thA i G.R : PairM α (Cfg d l))).prod = 1 := by
      induction l' with
      | nil => simp
      | cons i l' ih =>
        rw [List.map_cons,List.prod_cons,conjTranspose_mul,Matrix.mul_assoc,
          ← Matrix.mul_assoc (thA i G.R)ᴴ,← thA_conjTranspose,← map_mul,G.unit_left,map_one,Matrix.one_mul,ih]
    exact h₁ _
  have hd : ‖O - O₀‖ ≤ 1/4 := hw.2.2.trans hs
  have hO₁ : ‖O₀‖ ≤ 1 := hw.2.1
  have hc : (1/2:ℝ) ≤ ‖c‖ := by
    have e₁ : Kᴴ * (Oᴴ * O) * K = ((‖c‖^2:ℝ):ℂ) • 1 := by
      calc
        _ = (O*K)ᴴ * (O*K) := by simp only [conjTranspose_mul,Matrix.mul_assoc]
        _ = (star c * c) • (W.Rᴴ * (Kᴴ * K) * W.R) := by
          rw [hr]
          simp only [conjTranspose_mul,conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
            Matrix.mul_assoc,mul_comm]
        _ = _ := by
          rw [hK,Matrix.mul_one,W.unit_left]
          congr 1
          rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
    have e₂ : Oᴴ * O = 1 + (O₀ᴴ * (O-O₀) + (O-O₀)ᴴ * O₀ + (O-O₀)ᴴ * (O-O₀)) := by
      rw [← hu,conjTranspose_sub]; noncomm_ring
    set Q := O₀ᴴ * (O-O₀) + (O-O₀)ᴴ * O₀ + (O-O₀)ᴴ * (O-O₀)
    have e₃ : Kᴴ * Q * K = ((‖c‖^2-1:ℝ):ℂ) • 1 := by
      have : Kᴴ * (1+Q) * K = 1 + Kᴴ * Q * K := by
        rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,hK]
      rw [e₂,this] at e₁
      rw [eq_sub_of_add_eq' e₁]
      push_cast
      rw [sub_smul,one_smul]
    have b₁ : ‖Q‖ ≤ 3/4 := by
      have a₁ := norm_mul_le O₀ᴴ (O-O₀)
      have a₂ := norm_mul_le (O-O₀)ᴴ O₀
      have a₃ := norm_mul_le (O-O₀)ᴴ (O-O₀)
      rw [Matrix.l2_opNorm_conjTranspose] at a₁ a₂ a₃
      have a₄ := norm_add_le (O₀ᴴ * (O-O₀) + (O-O₀)ᴴ * O₀) ((O-O₀)ᴴ * (O-O₀))
      have a₅ := norm_add_le (O₀ᴴ * (O-O₀)) ((O-O₀)ᴴ * O₀)
      have h₀ := norm_nonneg (O-O₀)
      nlinarith [norm_nonneg O₀]
    have b₂ : ‖Kᴴ * Q * K‖ ≤ 3/4 := by
      calc
        _ ≤ ‖Kᴴ * Q‖ * ‖K‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖Kᴴ * Q‖ := mul_le_of_le_one_right (norm_nonneg _) hKn
        _ ≤ ‖Kᴴ‖ * ‖Q‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ ‖Q‖ := mul_le_of_le_one_left (norm_nonneg _) hKn'
        _ ≤ _ := b₁
    rw [e₃,norm_smul,norm_one,mul_one,Complex.norm_real,Real.norm_eq_abs] at b₂
    have := (abs_le.mp b₂).1
    nlinarith [norm_nonneg c]
  -- the motion of the sequence
  have hδ' := product_moves (T:=fun i : Fin l => (thA i (T i) : PairM α (Cfg d l)))
    (X:=fun j => auxHom α (Cfg d l) (X j)) (δ:=δ) (N:=N) (fun i => (leg_norm i _).trans (hT₂ i))
    (fun i j hj => by
      have : thA i (T i) * auxHom α (Cfg d l) (X j) - auxHom α (Cfg d l) (X (j+1)) * thA i (T i) =
          thA i (T i * auxHom α (Fin d) (X j) - auxHom α (Fin d) (X (j+1)) * T i) := by
        rw [map_sub,map_mul,map_mul,thA_aux,thA_aux]
      rw [this,leg_hs]
      exact hX i j hj) (List.finRange l) (j:=j) (by rwa [hll])
  rw [hll] at hδ'
  have e : Kᴴ * (O * auxHom α (Cfg d l) (X j) - auxHom α (Cfg d l) (X (j+l)) * O) * K =
      c • (W.R * auxHom α (Fin p) (X j) - auxHom α (Fin p) (X (j+l)) * W.R) := by
    calc
      _ = Kᴴ * (O * (auxHom α (Cfg d l) (X j) * K)) - Kᴴ * (auxHom α (Cfg d l) (X (j+l)) * (O * K)) := by
        simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
      _ = Kᴴ * ((O * K) * auxHom α (Fin p) (X j)) - Kᴴ * ((auxHom α (Cfg d l) (X (j+l)) * K) * (c • W.R)) := by
        rw [hKa (X j),← Matrix.mul_assoc O K,hr]; simp only [Matrix.mul_assoc]
      _ = (Kᴴ * K) * (c • W.R) * auxHom α (Fin p) (X j) -
          (Kᴴ * K) * auxHom α (Fin p) (X (j+l)) * (c • W.R) := by
        rw [hr,hKa]; simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hK,Matrix.one_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_smul,smul_sub]
  set Y := W.R * auxHom α (Fin p) (X j) - auxHom α (Fin p) (X (j+l)) * W.R
  have b := compress_hn hK (O * auxHom α (Cfg d l) (X j) - auxHom α (Cfg d l) (X (j+l)) * O)
  rw [e,hn_smul] at b
  have hα : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hp : (1:ℝ) ≤ p := by exact_mod_cast NeZero.one_le
  have s₁ : hn Y ≥ normalizedHS Y * Real.sqrt (Fintype.card α) := by
    rw [normalizedHS,div_mul_eq_mul_div,ge_iff_le,Fintype.card_prod,Fintype.card_fin]
    push_cast
    rw [Real.sqrt_mul hα.le,div_le_iff₀ (by positivity)]
    have : 1 ≤ Real.sqrt p := Real.one_le_sqrt.mpr hp
    have h₀ : 0 ≤ hn Y * Real.sqrt (Fintype.card α) := mul_nonneg (hn_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have s₂ (Z : PairM α (Cfg d l)) : hn Z = normalizedHS Z * (Real.sqrt (Fintype.card α) * Real.sqrt (d^l:ℕ)) := by
    have hd₀ : (0:ℝ) < (d^l:ℕ) := by exact_mod_cast pow_pos (NeZero.pos d) l
    have hcard : (Fintype.card (α × Cfg d l) : ℝ) = Fintype.card α * (d^l:ℕ) := by
      rw [Fintype.card_prod]
      push_cast
      rw [show Fintype.card (Cfg d l) = d^l by simp [Cfg]]
      push_cast; rfl
    rw [normalizedHS,hcard,Real.sqrt_mul hα.le,div_mul_cancel₀]
    exact (mul_pos (Real.sqrt_pos.mpr hα) (Real.sqrt_pos.mpr hd₀)).ne'
  rw [s₂] at b
  have hq : 0 < Real.sqrt (Fintype.card α) := Real.sqrt_pos.mpr hα
  have b₂ : 1/2 * (normalizedHS Y * Real.sqrt (Fintype.card α)) ≤
      (l*2^l*δ) * (Real.sqrt (Fintype.card α) * Real.sqrt (d^l:ℕ)) := by
    calc
      _ ≤ ‖c‖ * hn Y := mul_le_mul hc s₁ (mul_nonneg (normalizedHS_nonneg _) hq.le) (norm_nonneg _)
      _ ≤ _ := b.trans (mul_le_mul_of_nonneg_right hδ' (by positivity))
  refine le_of_mul_le_mul_right ?_ hq
  unfold legCost
  nlinarith

end Legs

end Kpz.ThermalPressure.Kernel
