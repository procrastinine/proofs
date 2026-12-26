import Kpz.ThermalPressure.CutList

/-!
# Comparing two lists of rows at one cut

Two disjoint lists of rows can be applied in either order when a unitary
matrix on the common register exchanges them. Both transported vectors are
then approximated by register matrices at the same cut. The squared distance
of the vectors is therefore close to the normalized trace of the square of
one register matrix, which no longer depends on the state of the chain.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound
open Kpz.Rows Kpz.Rows.Finite Kpz.Setting Kpz.ThermalCurrent Kpz.ThermalState
open Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent.Laurent
open Kpz.ThermalDefect
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalPressure.Kernel

variable {d : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

section Sweeps
variable {R S : Gate κ d} {r : ℕ} {W q q' : Mat κ}

lemma head_aux (h : Commute (auxHom κ (Fin d) q) R.R) (k : ℕ) :
    Commute (R.Uk (r := r) k) (auxHom κ (Cfg d r) q) := by
  induction k with
  | zero => exact Commute.one_left _
  | succ k ih =>
    by_cases hk : k < r
    · rw [R.Uk_succ hk]
      have h₁ := h.map (thA (⟨k,hk⟩ : Fin r))
      rw [thA_aux] at h₁
      exact h₁.symm.mul_left ih
    · rw [Gate.Uk,dif_neg hk]
      exact ih

lemma head_cross (h : auxHom κ (Fin d) W * R.R = S.R * auxHom κ (Fin d) W) (k : ℕ) :
    auxHom κ (Cfg d r) W * R.Uk k = S.Uk k * auxHom κ (Cfg d r) W := by
  induction k with
  | zero => simp only [Gate.Uk,Matrix.mul_one,Matrix.one_mul]
  | succ k ih =>
    by_cases hk : k < r
    · rw [R.Uk_succ hk,S.Uk_succ hk]
      have h₁ := congrArg (thA (⟨k,hk⟩ : Fin r)) h
      rw [map_mul,map_mul,thA_aux] at h₁
      change auxHom κ (Cfg d r) W * R.Rg ⟨k,hk⟩ = S.Rg ⟨k,hk⟩ * auxHom κ (Cfg d r) W at h₁
      rw [← Matrix.mul_assoc,h₁,Matrix.mul_assoc,ih,Matrix.mul_assoc]
    · rw [Gate.Uk,Gate.Uk,dif_neg hk,dif_neg hk]
      exact ih

lemma register_cross (h : auxHom κ (Fin d) W * R.R = S.R * auxHom κ (Fin d) W) (n : ℕ) :
    fullRegister R (Wᴴ * q * W) n = turnBy (auxHom κ _ Wᴴ) (fullRegister S q n) := by
  have h₁ := head_cross (r := edges n+1) h (n+2)
  rw [fullRegister,fullRegister,turnBy,conjTranspose_auxHom,conjTranspose_conjTranspose,map_mul,
    map_mul,← conjTranspose_auxHom W]
  calc _ = (auxHom κ (Cfg d (edges n+1)) W * R.Uk (n+2))ᴴ * auxHom κ _ q *
        (auxHom κ (Cfg d (edges n+1)) W * R.Uk (n+2)) := by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [h₁,conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-! ### The change of a charge under one gate -/

lemma drift_sub : drift R (q - q') ≤ drift R q + drift R q' := by
  unfold drift
  refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
  congr 1
  rw [map_sub,Matrix.mul_sub,Matrix.sub_mul]
  abel

/-- When the sum of a charge and the charge of the site is conserved, one gate changes the charge
by at most twice the charge of the site. -/
lemma drift_conserved {p : One d}
    (h : Commute R.R (auxHom κ (Fin d) q + siteHom κ (Fin d) p)) : drift R q ≤ 2*‖p‖ := by
  have h₁ : R.Rᴴ * (auxHom κ (Fin d) q + siteHom κ (Fin d) p) * R.R =
      auxHom κ (Fin d) q + siteHom κ (Fin d) p := by
    rw [Matrix.mul_assoc,← h.eq,← Matrix.mul_assoc,R.unit_left,Matrix.one_mul]
  have h₂ : R.Rᴴ * auxHom κ (Fin d) q * R.R - auxHom κ (Fin d) q =
      siteHom κ (Fin d) p - R.Rᴴ * siteHom κ (Fin d) p * R.R := by
    rw [Matrix.mul_add,Matrix.add_mul] at h₁
    rw [sub_eq_sub_iff_add_eq_add,h₁,add_comm]
  have h₃ : ‖siteHom κ (Fin d) p‖ ≤ ‖p‖ := by
    let f : One d →⋆ₐ[ℂ] Matrix (κ × Fin d) (κ × Fin d) ℂ :=
      { siteHom κ (Fin d) with map_star' := fun X => (conjTranspose_siteHom X).symm }
    exact NonUnitalStarAlgHom.norm_apply_le f p
  unfold drift
  rw [h₂]
  refine (norm_sub_le _ _).trans ?_
  have h₄ := conj_norm R.unit_left (siteHom κ (Fin d) p)
  linarith

/-- A gate that commutes with the charge does not change its drift. -/
lemma drift_times (h : Commute (auxHom κ (Fin d) q) R.R) : drift (times R S) q = drift S q := by
  unfold drift
  change ‖(R.R * S.R)ᴴ * _ * (R.R * S.R) - _‖ = _
  rw [conjTranspose_mul,Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc _ R.R,h.eq,
    Matrix.mul_assoc R.R,← Matrix.mul_assoc R.Rᴴ,R.unit_left,Matrix.one_mul,Matrix.mul_assoc]

lemma drift_cross (hW : Wᴴ * W = 1)
    (h : auxHom κ (Fin d) W * R.R = S.R * auxHom κ (Fin d) W) :
    drift R (Wᴴ * q * W) ≤ drift S q := by
  have hu : (auxHom κ (Fin d) W)ᴴ * auxHom κ (Fin d) W = 1 := by
    rw [conjTranspose_auxHom,← map_mul,hW,map_one]
  have h₁ : R.Rᴴ * auxHom κ (Fin d) (Wᴴ * q * W) * R.R - auxHom κ (Fin d) (Wᴴ * q * W) =
      (auxHom κ (Fin d) W)ᴴ * (S.Rᴴ * auxHom κ (Fin d) q * S.R - auxHom κ (Fin d) q) *
        auxHom κ (Fin d) W := by
    have h₂ : R.Rᴴ * auxHom κ (Fin d) (Wᴴ * q * W) * R.R =
        (auxHom κ (Fin d) W * R.R)ᴴ * auxHom κ (Fin d) q * (auxHom κ (Fin d) W * R.R) := by
      rw [map_mul,map_mul,conjTranspose_mul,conjTranspose_auxHom]
      simp only [Matrix.mul_assoc]
    rw [h₂,h,conjTranspose_mul,map_mul,map_mul,conjTranspose_auxHom]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  unfold drift
  rw [h₁]
  exact conj_norm hu _

end Sweeps

section Words
variable {ι : Type} {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  {f : ∀ i, Emb (I i) κ} {g : ∀ i, Gate (I i) d} {Q : ∀ i, Mat (I i)} {L M : List ι}

lemma gate_ext {R S : Gate κ d} (h : R.R = S.R) : R = S := by
  cases R; cases S; cases h; rfl

lemma word_append : wordGate f g (L ++ M) = times (wordGate f g L) (wordGate f g M) := by
  induction L with
  | nil => exact gate_ext (Matrix.one_mul _).symm
  | cons i L ih =>
    refine gate_ext ?_
    change _ * (wordGate f g (L ++ M)).R = (_ * _) * _
    rw [ih,Matrix.mul_assoc]
    rfl

lemma word_other (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) (h : L.Disjoint M) :
    Commute (auxHom κ (Fin d) (wordCharge f Q M)) (wordGate f g L).R := by
  rw [wordCharge,map_list_sum]
  refine Commute.list_sum_left _ _ fun y hy => ?_
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  exact (word_spectates hf fun hi => h hi hj).2 (Q j)

lemma word_conserves (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) {p : One d}
    (hq : ∀ i, Commute (g i).R (auxHom (I i) (Fin d) (Q i) + siteHom (I i) (Fin d) p))
    (hl : L.Nodup) :
    Commute (wordGate f g L).R (auxHom κ (Fin d) (wordCharge f Q L) + siteHom κ (Fin d) p) := by
  induction L with
  | nil => exact Commute.one_left _
  | cons i L ih =>
    have hi : i ∉ L := (List.nodup_cons.mp hl).1
    have h₁ := (hq i).map (extendStar (Fin d) (f i))
    rw [map_add,extendStar_aux,extendStar_site] at h₁
    have h₂ := ih hl.of_cons
    have h₃ := (word_spectates (g := g) hf hi).2 (Q i)
    have h₄ : Commute (extendStar (Fin d) (f i) (g i).R)
        (auxHom κ (Fin d) (wordCharge f Q L)) := by
      have h₅ := (word_other (g := g) (Q := Q) (L := [i]) (M := L) hf
        (by simpa using hi)).symm
      change Commute (extendStar (Fin d) (f i) (g i).R * 1) _ at h₅
      rwa [Matrix.mul_one] at h₅
    have he : wordCharge f Q (i :: L) = f i (Q i) + wordCharge f Q L := by
      rw [wordCharge,List.map_cons,List.sum_cons]; rfl
    rw [he,map_add]
    change Commute (extendStar (Fin d) (f i) (g i).R * (wordGate f g L).R) _
    refine Commute.mul_left ?_ ?_
    · have h₆ := h₁.add_right h₄
      convert h₆ using 1
      abel
    · have h₆ := h₃.symm.add_right h₂
      rwa [← add_assoc] at h₆

lemma wordCharge_herm (hQ : ∀ i, (Q i)ᴴ = Q i) : (wordCharge f Q L)ᴴ = wordCharge f Q L := by
  induction L with
  | nil => simp [wordCharge]
  | cons i L ih =>
    have he : wordCharge f Q (i :: L) = f i (Q i) + wordCharge f Q L := by
      rw [wordCharge,List.map_cons,List.sum_cons]; rfl
    have h₁ := map_star (f i) (Q i)
    rw [star_eq_conjTranspose,star_eq_conjTranspose,hQ] at h₁
    rw [he,conjTranspose_add,ih,← h₁]

lemma wordCharge_norm : ‖wordCharge f Q L‖ ≤ (L.map fun i => ‖Q i‖).sum := by
  induction L with
  | nil => simp [wordCharge]
  | cons i L ih =>
    rw [wordCharge,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add (NonUnitalStarAlgHom.norm_apply_le (f i) (Q i)) ih)

lemma wordCharge_mean [Nonempty κ] [∀ i, Nonempty (I i)] (hz : ∀ i, ntr (Q i) = 0) : ntr (wordCharge f Q L) = 0 := by
  induction L with
  | nil => simp [wordCharge,ntr]
  | cons i L ih =>
    have h₁ := ntr_hom (f i).toAlgHom (Q i)
    change ntr (f i (Q i)) = _ at h₁
    rw [wordCharge,List.map_cons,List.sum_cons,ntr_add,h₁,hz,zero_add]
    exact ih

/-- The register matrix that represents the difference of two lists. -/
def crossCharge (f : ∀ i, Emb (I i) κ) (Q : ∀ i, Mat (I i)) (W : Mat κ) (L M : List ι) : Mat κ :=
  Wᴴ * wordCharge f Q L * W - wordCharge f Q M

lemma crossCharge_herm {W : Mat κ} (hQ : ∀ i, (Q i)ᴴ = Q i) :
    (crossCharge f Q W L M)ᴴ = crossCharge f Q W L M := by
  rw [crossCharge,conjTranspose_sub,conjTranspose_mul,conjTranspose_mul,
    conjTranspose_conjTranspose,wordCharge_herm hQ,wordCharge_herm hQ,Matrix.mul_assoc]

lemma crossCharge_mean [Nonempty κ] [∀ i, Nonempty (I i)] {W : Mat κ} (hW : Wᴴ * W = 1) (hz : ∀ i, ntr (Q i) = 0) :
    ntr (crossCharge f Q W L M) = 0 := by
  rw [crossCharge,ntr_sub,ntr_mul_comm,← Matrix.mul_assoc,mul_eq_one_comm.mp hW,Matrix.one_mul,
    wordCharge_mean hz,wordCharge_mean hz,sub_zero]

lemma crossCharge_norm {W : Mat κ} (hW : Wᴴ * W = 1) :
    ‖crossCharge f Q W L M‖ ≤ ((L ++ M).map fun i => ‖Q i‖).sum := by
  rw [List.map_append,List.sum_append]
  exact (norm_sub_le _ _).trans
    (add_le_add ((conj_norm hW _).trans wordCharge_norm) wordCharge_norm)

lemma crossCharge_square {W : Mat κ} (hW : Wᴴ * W = 1) :
    (ntr (crossCharge f Q W L M * crossCharge f Q W L M)).re =
      (ntr (wordCharge f Q L * wordCharge f Q L)).re +
        (ntr (wordCharge f Q M * wordCharge f Q M)).re -
          2*(ntr (Wᴴ * wordCharge f Q L * W * wordCharge f Q M)).re := by
  obtain ⟨A,hA⟩ : ∃ A, A = wordCharge f Q L := ⟨_,rfl⟩
  obtain ⟨H,hH⟩ : ∃ H, H = wordCharge f Q M := ⟨_,rfl⟩
  have h₁ : ntr ((Wᴴ * A * W) * (Wᴴ * A * W)) = ntr (A * A) := by
    have he : (Wᴴ * A * W) * (Wᴴ * A * W) = Wᴴ * (A * A * W) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc W,mul_eq_one_comm.mp hW,Matrix.one_mul]
    rw [he,ntr_mul_comm,Matrix.mul_assoc,mul_eq_one_comm.mp hW,Matrix.mul_one]
  rw [crossCharge,← hA,← hH,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,ntr_sub,ntr_sub,ntr_sub,
    h₁,ntr_mul_comm H]
  simp only [Complex.sub_re]
  ring

/-- **The drift of the difference of two lists** is bounded by the charge of one site, for lists
of any length. -/
theorem crossCharge_drift {W : Mat κ} (hW : Wᴴ * W = 1)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) {p : One d}
    (hq : ∀ i, Commute (g i).R (auxHom (I i) (Fin d) (Q i) + siteHom (I i) (Fin d) p))
    (hl : (L ++ M).Nodup)
    (h : auxHom κ (Fin d) W * (wordGate f g (L ++ M)).R =
      (wordGate f g (M ++ L)).R * auxHom κ (Fin d) W) :
    drift (wordGate f g (L ++ M)) (crossCharge f Q W L M) ≤ 4*‖p‖ := by
  have hd : L.Disjoint M := List.disjoint_of_nodup_append hl
  refine drift_sub.trans ?_
  have h₁ := drift_cross (q := wordCharge f Q L) hW h
  have h₂ : drift (wordGate f g (M ++ L)) (wordCharge f Q L) ≤ 2*‖p‖ := by
    rw [word_append,drift_times (word_other hf hd.symm)]
    exact drift_conserved (word_conserves hf hq hl.of_append_left)
  have h₃ : drift (wordGate f g (L ++ M)) (wordCharge f Q M) ≤ 2*‖p‖ := by
    rw [word_append,drift_times (word_other hf hd)]
    exact drift_conserved (word_conserves hf hq hl.of_append_right)
  linarith

end Words

section Vectors
variable [NeZero d] [Nonempty κ] {η : Bond d} {β : ℝ} {G : GibbsLimit η β}
  {ι : Type} {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
  {f : ∀ i, Emb (I i) κ} {g : ∀ i, Gate (I i) d} {Q : ∀ i, Mat (I i)} {L M : List ι}
  {V : ι → G.form.H →L[ℂ] G.form.H} {x : ι → G.form.H}

omit [NeZero d] [Nonempty κ] in
lemma register_other {R S : Gate κ d} (ha : Apart R.R S.R) {q : Mat κ}
    (h : Commute (auxHom κ (Fin d) q) R.R) (n : ℕ) :
    fullRegister (times R S) q n = fullRegister S q n := by
  have hk : n+2 ≤ edges n+1 := by unfold edges; omega
  rw [fullRegister,times_head ha hk]
  exact peel (R.Uk_unitary _).1 (head_aux h _) _

omit [NeZero d] [Nonempty κ] [∀ i, Nonempty (I i)] in
lemma words_apart (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) (h : L.Disjoint M) :
    Apart (wordGate f g L).R (wordGate f g M).R := by
  induction L with
  | nil => exact Apart.one.symm
  | cons i L ih =>
    rw [List.disjoint_cons_left] at h
    exact ((word_apart hf h.1).symm.mul (ih h.2).symm).symm

/-- The difference of the vectors of two lists, seen on the register at one cut. -/
theorem cross_carried {W : Mat κ} (hW : Wᴴ * W = 1)
    (hf : ∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b))
    (T : ∀ i, Train η (g i)) (hT : ∀ i, (T i).FixedEnds) (hV : ∀ i, Moves G (g i) (V i))
    (hx : ∀ i, Carried G (fullRegister (g i) (Q i)) (x i)) (hl : (L ++ M).Nodup)
    (h : auxHom κ (Fin d) W * (wordGate f g (L ++ M)).R =
      (wordGate f g (M ++ L)).R * auxHom κ (Fin d) W) :
    Carried G (fullRegister (wordGate f g (L ++ M)) (crossCharge f Q W L M))
      (wordSpin V x L - wordSpin V x M) := by
  have hd : L.Disjoint M := List.disjoint_of_nodup_append hl
  have h₁ := word_carried (f := f) hf T hT hV hx hl.of_append_left
  have h₂ := (word_carried (f := f) hf T hT hV hx hl.of_append_right).smul (-1)
  have hW' : Wᴴᴴ * Wᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hW
  have h₃ : Carried G (fun n => turnBy (auxHom κ _ Wᴴ)
      (fullRegister (wordGate f g L) (wordCharge f Q L) n)) (wordSpin V x L) := by
    obtain ⟨v,hv,hv'⟩ := h₁
    exact ⟨v,hv.turn hW',hv'⟩
  have h₄ := h₃.add h₂
  rw [neg_one_smul,← sub_eq_add_neg] at h₄
  convert h₄ using 1
  funext n
  have h₅ : fullRegister (wordGate f g (L ++ M)) (crossCharge f Q W L M) n =
      fullRegister (wordGate f g (L ++ M)) (Wᴴ * wordCharge f Q L * W) n -
        fullRegister (wordGate f g (L ++ M)) (wordCharge f Q M) n := by
    simp only [fullRegister,crossCharge,map_sub,Matrix.mul_sub,Matrix.sub_mul]
  rw [h₅,register_cross h,word_append,word_append,
    register_other (words_apart hf hd) (word_other hf hd),
    register_other (words_apart hf hd.symm) (word_other hf hd.symm),neg_one_smul,sub_eq_add_neg]

/-- **The distance of the vectors of two lists.** Up to the size of the end terms and of the
charge of one site, it is the normalized trace of a register matrix. The constants depend only on
the interaction and the temperature. -/
theorem cross_cost (η : Bond d) (β : ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 < C ∧ ∀ (G : GibbsLimit η β)
      {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
      {ι : Type} {I : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
      [∀ i, Nonempty (I i)] {f : ∀ i, Emb (I i) κ} {g : ∀ i, Gate (I i) d} {Q : ∀ i, Mat (I i)}
      {L M : List ι} {V : ι → G.form.H →L[ℂ] G.form.H} {x : ι → G.form.H} {W : Mat κ} {p : One d}
      {B F : ℝ},
      Wᴴ * W = 1 → (∀ i j, i ≠ j → ∀ a b, Commute (f i a) (f j b)) →
      ∀ T : ∀ i, Train η (g i), (∀ i, (T i).FixedEnds) → (∀ i, Moves G (g i) (V i)) →
      (∀ i, Carried G (fullRegister (g i) (Q i)) (x i)) → (L ++ M).Nodup →
      auxHom κ (Fin d) W * (wordGate f g (L ++ M)).R =
        (wordGate f g (M ++ L)).R * auxHom κ (Fin d) W →
      (∀ i, (Q i)ᴴ = Q i) → (∀ i, ntr (Q i) = 0) →
      (∀ i, Commute (g i).R (auxHom (I i) (Fin d) (Q i) + siteHom (I i) (Fin d) p)) →
      ((L ++ M).map fun i => (T i).B).sum ≤ B → B ≤ 1 →
      ((L ++ M).map fun i => ‖Q i‖).sum ≤ F → ∀ {l : ℕ}, 1 ≤ l →
      |‖wordSpin V x L - wordSpin V x M‖^2 -
        (ntr (crossCharge f Q W L M * crossCharge f Q W L M)).re| ≤
          2*C*((1/2)^l + B)*F^2 + 12*(K*l+2)*(‖p‖*F) := by
  obtain ⟨K,hK,C,hC,h⟩ := register_cost η β
  refine ⟨K,hK,C,hC,?_⟩
  intro G κ _ _ _ ι I _ _ _ f g Q L M V x W p B F hW hf T hT hV hx hl he hQ hz hq hB hB₁ hF l hl₁
  obtain ⟨U,hU,X,hX,_⟩ := word_train (f := f) hf T hT hl
  obtain ⟨v,hv,hv'⟩ := cross_carried hW hf T hT hV hx hl he
  have hB₂ : U.B ≤ B := hU.trans_le hB
  have h₁ := h U ⟨X,hX⟩ (hB₂.trans hB₁) G (crossCharge_herm hQ) (crossCharge_mean hW hz)
    (U.register_approximates hv hv') hl₁
  refine h₁.trans ?_
  have hE : ‖crossCharge f Q W L M‖ ≤ F := (crossCharge_norm hW).trans hF
  have hF₀ : 0 ≤ F := (norm_nonneg _).trans hE
  have hD := crossCharge_drift hW hf hq hl he
  have h₂ : drift (wordGate f g (L ++ M)) (crossCharge f Q W L M) *
      ‖crossCharge f Q W L M‖ ≤ 4*‖p‖*F :=
    mul_le_mul hD hE (norm_nonneg _) (by positivity)
  have h₃ : 0 ≤ U.B := (norm_nonneg _).trans (U.local_term 0 false).bound
  have hB₃ : 0 ≤ B := h₃.trans hB₂
  have h₄ : ((1/2:ℝ)^l + U.B)*‖crossCharge f Q W L M‖^2 ≤ ((1/2)^l + B)*F^2 := by
    gcongr
  have h₅ : (0:ℝ) ≤ K*l+2 := by positivity
  calc _ = 2*C*(((1/2)^l + U.B)*‖crossCharge f Q W L M‖^2) + 3*(K*l+2)*
        (drift (wordGate f g (L ++ M)) (crossCharge f Q W L M) * ‖crossCharge f Q W L M‖) := by
        ring
    _ ≤ 2*C*(((1/2)^l + B)*F^2) + 3*(K*l+2)*(4*‖p‖*F) := by gcongr
    _ = _ := by ring

end Vectors
end Kpz.ThermalPressure.Kernel
