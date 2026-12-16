import Readings.Cov7A
import Readings.Cov7B
import Readings.Cov7C
import ComparatorChallenges.GeneralizedStarHeight

/-!
# Round 7 closures, row O59: the bounds four and thirteen from OpenAI's frozen bound three

Frozen: `OAI.GeneralizedStarHeight.main` (`ComparatorChallenges/GeneralizedStarHeight.lean`, rev d8a83e95f):
every regular language over a `Finite` alphabet has an `Expression` of `height ≤ 3`.
Each reader's expression type is the frozen one constructor by constructor; the translation preserves the
language (proved word by word, no definitional shortcut) and the height (by `rfl` per constructor), and
`3 ≤ 4`, `3 ≤ 13`. Direction: frozen ⇒ reading only (the readings are weaker bounds; no converse expected).
-/

namespace TargetO.Cov7Height

open OAI.GeneralizedStarHeight
open scoped Computability

universe u

/-! ## Reader A (`Type u`, `Fintype`, `IsRegularDFA`, `hSigma : ℕ∞`) -/

def toA {α : Type u} : Expression α → ReaderCov7A.GRE α
  | .zero => .zero
  | .one => .one
  | .letter a => .letter a
  | .union P Q => .union (toA P) (toA Q)
  | .concat P Q => .concat (toA P) (toA Q)
  | .compl P => .compl (toA P)
  | .star P => .star (toA P)

theorem toA_denote {α : Type u} (P : Expression α) : (toA P).denote = P.language := by
  induction P with
  | zero => ext w; simp [toA, ReaderCov7A.GRE.denote, Expression.language, Language.zero_def]
  | one => ext w; simp [toA, ReaderCov7A.GRE.denote, Expression.language, Language.one_def]
  | letter a => rfl
  | union P Q hP hQ =>
    ext w
    show w ∈ ({w | w ∈ (toA P).denote ∨ w ∈ (toA Q).denote} : Set (List α)) ↔ w ∈ P.language + Q.language
    rw [Language.mem_add, hP, hQ]; rfl
  | concat P Q hP hQ =>
    ext w
    show w ∈ ({w | ∃ x ∈ (toA P).denote, ∃ y ∈ (toA Q).denote, w = x ++ y} : Set (List α)) ↔
      w ∈ P.language * Q.language
    rw [Language.mem_mul, hP, hQ]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩
    · rintro ⟨x, hx, y, hy, rfl⟩; exact ⟨x, hx, y, hy, rfl⟩
  | compl P hP =>
    ext w
    show w ∈ ({w | w ∉ (toA P).denote} : Set (List α)) ↔ w ∈ (P.language)ᶜ
    rw [hP]; rfl
  | star P hP =>
    ext w
    show w ∈ ({w | ∃ ws : List (List α), w = ws.flatten ∧ ∀ x ∈ ws, x ∈ (toA P).denote} : Set (List α)) ↔
      w ∈ (P.language)∗
    rw [Language.mem_kstar, hP]; rfl

theorem toA_height {α : Type u} (P : Expression α) : (toA P).height = P.height := by
  induction P with
  | zero => rfl
  | one => rfl
  | letter a => rfl
  | union P Q hP hQ => simp only [toA, ReaderCov7A.GRE.height, Expression.height, hP, hQ]
  | concat P Q hP hQ => simp only [toA, ReaderCov7A.GRE.height, Expression.height, hP, hQ]
  | compl P hP => simp only [toA, ReaderCov7A.GRE.height, Expression.height, hP]
  | star P hP => simp only [toA, ReaderCov7A.GRE.height, Expression.height, hP]

theorem A_le {k : ℕ} (hk : 3 ≤ k) (h : type_of% @OAI.GeneralizedStarHeight.main.{u}) :
    ∀ (α : Type u) [Fintype α] (L : Language α), ReaderCov7A.IsRegularDFA L → ReaderCov7A.hSigma L ≤ k := by
  intro α _ L hL
  obtain ⟨P, hPL, hPh⟩ := h L ((ReaderCov7A.isRegularDFA_iff L).mp hL)
  exact (ReaderCov7A.hSigma_le_iff L k).mpr ⟨toA P, by rw [toA_denote, hPL], by rw [toA_height]; omega⟩

theorem height_four_closes_A (h : type_of% @OAI.GeneralizedStarHeight.main.{u}) :
    type_of% @ReaderCov7A.reading_height_four.{u} := A_le (by norm_num) h

theorem height_thirteen_closes_A (h : type_of% @OAI.GeneralizedStarHeight.main.{u}) :
    type_of% @ReaderCov7A.reading_height_thirteen.{u} := A_le (by norm_num) h

/-! ## Reader B (`Type`, `Fintype`, Mathlib `IsRegular`, `HeightLE`) -/

def toB {α : Type} : Expression α → ReaderCov7B.GRE α
  | .zero => .zero
  | .one => .one
  | .letter a => .letter a
  | .union P Q => .union (toB P) (toB Q)
  | .concat P Q => .concat (toB P) (toB Q)
  | .compl P => .compl (toB P)
  | .star P => .star (toB P)

theorem toB_lang {α : Type} (P : Expression α) : (toB P).lang = P.language := by
  induction P with
  | zero => ext w; simp [toB, ReaderCov7B.GRE.lang, Expression.language, Language.zero_def]
  | one => ext w; simp [toB, ReaderCov7B.GRE.lang, Expression.language, Language.one_def]
  | letter a => rfl
  | union P Q hP hQ => simp only [toB, ReaderCov7B.GRE.lang, Expression.language, hP, hQ]
  | concat P Q hP hQ => simp only [toB, ReaderCov7B.GRE.lang, Expression.language, hP, hQ]
  | compl P hP => simp only [toB, ReaderCov7B.GRE.lang, Expression.language, hP]
  | star P hP => simp only [toB, ReaderCov7B.GRE.lang, Expression.language, hP]

theorem toB_sht {α : Type} (P : Expression α) : (toB P).sht = P.height := by
  induction P with
  | zero => rfl
  | one => rfl
  | letter a => rfl
  | union P Q hP hQ => simp only [toB, ReaderCov7B.GRE.sht, Expression.height, hP, hQ]
  | concat P Q hP hQ => simp only [toB, ReaderCov7B.GRE.sht, Expression.height, hP, hQ]
  | compl P hP => simp only [toB, ReaderCov7B.GRE.sht, Expression.height, hP]
  | star P hP => simp only [toB, ReaderCov7B.GRE.sht, Expression.height, hP]

theorem B_le {k : ℕ} (hk : 3 ≤ k) (h : type_of% @OAI.GeneralizedStarHeight.main.{0}) :
    ∀ (S : Type) [Fintype S] (L : Language S), L.IsRegular → ReaderCov7B.HeightLE L k := by
  intro S _ L hL
  obtain ⟨P, hPL, hPh⟩ := h L hL
  exact ⟨toB P, by rw [toB_sht]; omega, by rw [toB_lang, hPL]⟩

theorem height_four_closes_B (h : type_of% @OAI.GeneralizedStarHeight.main.{0}) :
    type_of% @ReaderCov7B.reading_height_four := B_le (by norm_num) h

theorem height_thirteen_closes_B (h : type_of% @OAI.GeneralizedStarHeight.main.{0}) :
    type_of% @ReaderCov7B.reading_height_thirteen := B_le (by norm_num) h

/-! ## Reader C (`Type`, `Fintype`, Mathlib `IsRegular`, explicit existence) -/

def toC {α : Type} : Expression α → ReaderCov7C.GRE α
  | .zero => .zero
  | .one => .one
  | .letter a => .letter a
  | .union P Q => .union (toC P) (toC Q)
  | .concat P Q => .concat (toC P) (toC Q)
  | .compl P => .compl (toC P)
  | .star P => .star (toC P)

theorem toC_denote {α : Type} (P : Expression α) : (toC P).denote = P.language := by
  induction P with
  | zero => ext w; simp [toC, ReaderCov7C.GRE.denote, Expression.language, Language.zero_def]
  | one => ext w; simp [toC, ReaderCov7C.GRE.denote, Expression.language, Language.one_def]
  | letter a => rfl
  | union P Q hP hQ =>
    ext w
    show w ∈ (((toC P).denote : Set (List α)) ∪ ((toC Q).denote : Set (List α)) : Set (List α)) ↔
      w ∈ P.language + Q.language
    rw [Language.mem_add, hP, hQ]; rfl
  | concat P Q hP hQ => simp only [toC, ReaderCov7C.GRE.denote, Expression.language, hP, hQ]
  | compl P hP =>
    ext w
    show w ∈ ((toC P).denote : Set (List α))ᶜ ↔ w ∈ (P.language)ᶜ
    rw [hP]
  | star P hP => simp only [toC, ReaderCov7C.GRE.denote, Expression.language, hP]

theorem toC_ht {α : Type} (P : Expression α) : (toC P).ht = P.height := by
  induction P with
  | zero => rfl
  | one => rfl
  | letter a => rfl
  | union P Q hP hQ => simp only [toC, ReaderCov7C.GRE.ht, Expression.height, hP, hQ]
  | concat P Q hP hQ => simp only [toC, ReaderCov7C.GRE.ht, Expression.height, hP, hQ]
  | compl P hP => simp only [toC, ReaderCov7C.GRE.ht, Expression.height, hP]
  | star P hP => simp only [toC, ReaderCov7C.GRE.ht, Expression.height, hP]; omega

theorem C_le {k : ℕ} (hk : 3 ≤ k) (h : type_of% @OAI.GeneralizedStarHeight.main.{0}) :
    ∀ (α : Type) [Fintype α] (L : Language α), Language.IsRegular L →
      ∃ e : ReaderCov7C.GRE α, e.denote = L ∧ e.ht ≤ k := by
  intro α _ L hL
  obtain ⟨P, hPL, hPh⟩ := h L hL
  exact ⟨toC P, by rw [toC_denote, hPL], by rw [toC_ht]; omega⟩

theorem height_four_closes_C (h : type_of% @OAI.GeneralizedStarHeight.main.{0}) :
    type_of% @ReaderCov7C.reading_height_four := C_le (by norm_num) h

theorem height_thirteen_closes_C (h : type_of% @OAI.GeneralizedStarHeight.main.{0}) :
    type_of% @ReaderCov7C.reading_height_thirteen := C_le (by norm_num) h

end TargetO.Cov7Height

#print axioms TargetO.Cov7Height.height_four_closes_A
#print axioms TargetO.Cov7Height.height_thirteen_closes_A
#print axioms TargetO.Cov7Height.height_four_closes_B
#print axioms TargetO.Cov7Height.height_thirteen_closes_B
#print axioms TargetO.Cov7Height.height_four_closes_C
#print axioms TargetO.Cov7Height.height_thirteen_closes_C
