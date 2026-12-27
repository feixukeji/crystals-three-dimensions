import Ground.Cuts
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1200000
-- One bit per column, in blocks of 360. Columns are measured from the
-- lower end of the box, so the centers of narrower rows need no special cases.
def rangeBits (a b : ℕ) := ((1 <<< (b-a))-1) <<< a
lemma rangeBits_spec {i a b : ℕ} (l : a ≤ i) (h : i < b) : (rangeBits a b).testBit i := by
  simp only [rangeBits,Nat.one_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true,decide_eq_true_eq]
  omega

def intervalBits (l r : ℤ) : ℕ :=
  rangeBits ((l+199)/200).toNat (min 360 ((r+200)/200).toNat)

lemma intervalBits_spec {i : ℕ} {l r : ℤ} (hi : i < 360) (a : l ≤ 200*i) (b : 200*(i:ℤ) ≤ r) :
    (intervalBits l r).testBit i := by
  apply rangeBits_spec <;> omega

def between (z : ℤ) (l r : ℕ) :=
  intervalBits (z-r) (z-l) ||| intervalBits (z+l) (z+r)

lemma between_spec {i l r : ℕ} {z : ℤ} (hi : i < 360)
    (a : l ≤ (z - 200*i).natAbs) (b : (z - 200*i).natAbs ≤ r) :
    (between z l r).testBit i := by
  rw [between,Nat.testBit_or,Bool.or_eq_true]
  by_cases t : 200*(i:ℤ) ≤ z
  · left; apply intervalBits_spec hi <;> omega
  · right; apply intervalBits_spec hi <;> omega

def spans (u v : Box) (l r : ℕ) :=
  let z := 36000+(mid u:ℤ)-mid v
  between z l r ||| between z (36000-r) (36000-l)

-- u and v are the starting boxes of rows. A source column is shifted to
-- column 180, so each target row occupies the same 360 bits.
structure Loc (u a : Box) (i : ℕ) : Prop where
  same : alike u a
  pos : mid a = mid u + 200*i
  bound : mid a ≤ 36000
  col : i < 180

lemma spans_spec {u v a b : Box} {i j l r : ℕ} (s : Loc u a i) (t : Loc v b j)
    (x : l ≤ arc a b) (y : arc a b ≤ r) :
    (spans u v l r).testBit (180-i+j) := by
  have f : 180-i+j < 360 := by have := t.col; omega
  have g : (36000+(mid u:ℤ)-mid v-200*(↑(180-i+j : ℕ) : ℤ)) =
      (mid a:ℤ)-mid b := by have := s.pos;have := t.pos;have := s.col;omega
  let k := ((mid a:ℤ)-mid b).natAbs
  have km : k ≤ 36000 := by have := s.bound;have := t.bound;unfold k;omega
  change l ≤ min k (36000-k) at x
  change min k (36000-k) ≤ r at y
  unfold spans
  rw [Nat.testBit_or,Bool.or_eq_true]
  by_cases h : k ≤ 18000
  · left; apply between_spec f <;> rw [g] <;> unfold k at x y km <;> omega
  · right; apply between_spec f <;> rw [g] <;> unfold k at x y km <;> omega

structure Masks where
  s : ℕ
  l : ℕ
  deriving DecidableEq

def masks (u v : Box) (c : Cut) : Masks :=
  ⟨if c.stop = 0 then 0 else spans u v c.start (c.stop-1),spans u v c.far 18000⟩

def Allows (a b : Box) (m : Masks) (n : ℕ) : Prop :=
  (short a b → m.s.testBit n) ∧ (long a b → m.l.testBit n)

lemma masks_sound {u v a b : Box} {i j : ℕ} {c : Cut}
    (s : Loc u a i) (t : Loc v b j) (ha : u.x+u.w ≤ 18000) (hb : v.x+v.w ≤ 18000)
    (ok : checkCut u v c) : Allows a b (masks u v c) (180-i+j) :=
  ⟨fun e => by
    have ⟨g,h⟩ := (cut_sound ha hb s.same t.same ok).1 e
    simp only [masks,if_neg (show ¬ c.stop = 0 by omega)]
    exact spans_spec s t g (by omega),
    fun e => spans_spec s t ((cut_sound ha hb s.same t.same ok).2 e) (arc_le a b)⟩
end Ground.Star
