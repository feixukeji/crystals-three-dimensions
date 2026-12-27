import Ground.Rows
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1200000

abbrev Has (s i : ℕ) := s.testBit i = true
def Masks.any (m : Masks) := m.s ||| m.l
def Masks.add (m n : Masks) : Masks := ⟨m.s ||| n.s, m.l ||| n.l⟩
def Masks.empty : Masks := ⟨0,0⟩
def Masks.hit (m : Masks) (i : ℕ) := Has m.s i ∨ Has m.l i
lemma has_or {s t i : ℕ} : Has (s ||| t) i ↔ Has s i ∨ Has t i := by
  simp only [Has,Nat.testBit_or,Bool.or_eq_true]
lemma has_and {s t i : ℕ} : Has (s &&& t) i ↔ Has s i ∧ Has t i := by
  simp only [Has,Nat.testBit_and,Bool.and_eq_true]
lemma no_zero {i : ℕ} : ¬ Has 0 i := by simp [Has]
lemma disj {x y i : ℕ} (e : x &&& y = 0) (a : Has x i) (b : Has y i) : False :=
  no_zero (e ▸ (has_and.mpr ⟨a,b⟩) : Has 0 i)
lemma incl {x y i : ℕ} (e : x &&& y = x) (a : Has x i) : Has y i :=
  (has_and.mp (show Has (x &&& y) i by rw [e]; exact a)).2

def env (T : ℕ → Masks) (v : ℕ) := offset (T (v / 360)) (v % 360)
def RowsOK (T : ℕ → Masks) := ∀ r : ℕ, r < 53 → GoodRow (base r) (T r)

-- A list of column indices is certified by clearing one bit at a time.
-- Use low bits instead of Nat.log2, which has no primitive kernel reduction.
def wipe (m i : ℕ) := m ^^^ (1 <<< i)
def foldRows (T : ℕ → Masks) (s : ℕ) : List ℕ → Masks
  | [] => if s = 0 then Masks.empty else ⟨(1 <<< 19080)-1,(1 <<< 19080)-1⟩
  | i::is => (env T i).add (foldRows T (wipe s i) is)

lemma wipe_has {s j i : ℕ} (h : Has s j) (e : i ≠ j) : Has (wipe s i) j := by
  simp only [Has] at h ⊢
  simp [wipe,Nat.one_shiftLeft,Nat.testBit_xor,Nat.testBit_two_pow,h,e,Ne.symm e]

lemma foldRows_sound {s i j : ℕ} (T : ℕ → Masks) (l : List ℕ) (h : Has s i)
    (hj : j < 19080) :
    (Has (env T i).s j → Has (foldRows T s l).s j) ∧
    (Has (env T i).l j → Has (foldRows T s l).l j) := by
  induction l generalizing s with
  | nil =>
    have e : s ≠ 0 := by rintro rfl;exact no_zero h
    simp [foldRows,e,Has,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,hj]
  | cons x l ih =>
    simp only [foldRows,Masks.add,has_or]
    by_cases e : x=i
    · subst i; exact ⟨Or.inl,Or.inl⟩
    obtain ⟨u,v⟩ := ih (wipe_has h e)
    exact ⟨fun a => Or.inr (u a),fun b => Or.inr (v b)⟩

def RowsHit (T : ℕ → Masks) (i j : ℕ) := Has (env T i).any j
def Safe (T : ℕ → Masks) (s : ℕ) (l : List ℕ) :=
  (foldRows T s l).any &&& s == 0

lemma safe_sound {T : ℕ → Masks} {s i j} {l} (g : Safe T s l)
    (hi : Has s i) (hj : Has s j) (b : j < 19080) : ¬RowsHit T i j := by
  intro h
  obtain ⟨a,c⟩ := foldRows_sound T l hi b
  exact disj (eq_of_beq g) (has_or.mpr ((has_or.mp h).imp a c)) hj
end Ground.Star
