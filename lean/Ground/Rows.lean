import Ground.BitArcs
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1000000

def base (r : ℕ) : Box :=
  if r < 51 then cell r 0 else if r = 51 then ⟨7000,0,100,200⟩ else ⟨7100,0,100,200⟩
def code (r j : ℕ) := 360*r+j

lemma base_valid {r : ℕ} (h : r < 53) : (base r).x+(base r).w ≤ 18000 := by
  unfold base; split_ifs <;> simp only [cell] <;> omega

lemma belt_index {b : Box} (hb : Belt b) :
    ∃ r : ℕ, r < 53 ∧ ∃ j : ℕ, Loc (base r) b j ∧
      (if r < 51 then b = cell r (b.y / band r) ∧ b.y < 36000 ∧
      (r ≠ 35 ∨ b.y ≠ 10600) else j = 53) ∧ b.y = j*200 := by
  rcases hb with ⟨⟨r,hr⟩,⟨i,hi⟩,rfl,lt,w⟩|rfl|rfl
  · refine ⟨r,by omega,(band r*i)/200,?_⟩
    simp only [base,if_pos hr,cell] at *
    have e : band r = 800 ∨ band r = 400 ∨ band r = 200 := by
      unfold band; split_ifs <;> simp
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,lt,?_⟩,?_⟩
    · simp [alike]
    · simp only [mid]; rcases e with e|e|e <;> rw [e] <;> omega
    · simp only [mid]; rcases e with e|e|e <;> rw [e] at lt ⊢ <;> omega
    · omega
    · rw [Nat.mul_div_cancel_left _ (by omega : 0 < band r)]
    · by_cases g : r = 35
      · subst r; norm_num [band] at w ⊢; omega
      · exact Or.inl g
    · rcases e with e|e|e <;> rw [e] <;> omega
  · exact ⟨51,by decide,53,⟨⟨rfl,rfl,rfl⟩,rfl,by decide,by decide⟩,by simp,rfl⟩
  · exact ⟨52,by decide,53,⟨⟨rfl,rfl,rfl⟩,rfl,by decide,by decide⟩,by simp,rfl⟩

def unpack (n i : ℕ) : Cut :=
  let t := n >>> (48*i)
  ⟨t % 65536,(t >>> 16) % 65536,(t >>> 32) % 65536⟩

def checkRow (a : Box) (n : ℕ) :=
  allTree (fun i => decide (53 ≤ i) || checkCut a (base i) (unpack n i)) 0 6

def packed (a : Box) (n : ℕ) : ℕ → Masks
  | 0 => ⟨0,0⟩
  | i+1 =>
    let m := packed a n i
    let b := masks a (base i) (unpack n i)
    ⟨m.s ||| (b.s <<< (360*i)),m.l ||| (b.l <<< (360*i))⟩

def offset (m : Masks) (k : ℕ) : Masks := ⟨m.s >>> (180-k),m.l >>> (180-k)⟩

lemma packed_bits (a : Box) (n k i j) (h : i < k) :
    let q := masks a (base i) (unpack n i)
    (q.s.testBit j → (packed a n k).s.testBit (360*i+j)) ∧
    (q.l.testBit j → (packed a n k).l.testBit (360*i+j)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : i = k
    · subst i
      simp [packed,Nat.testBit_or,Nat.testBit_shiftLeft]
      exact ⟨Or.inr,Or.inr⟩
    · obtain ⟨u,v⟩ := ih (by omega)
      simp only [packed,Nat.testBit_or,Bool.or_eq_true]
      exact ⟨fun g => Or.inl (u g),fun g => Or.inl (v g)⟩

def GoodRow (u : Box) (m : Masks) : Prop :=
  ∀ {a b : Box} {i j r : ℕ}, Loc u a i → r < 53 → Loc (base r) b j →
    Allows a b (offset m i) (code r j)

lemma row_sound {a : Box} {n : ℕ} {m : Masks}
    (ha : a.x+a.w ≤ 18000) (ok : checkRow a n) (eq : packed a n 53 = m) :
    GoodRow a m := by
  subst m
  intro u v i j r s h t
  have c := allTree_sound _ 6 0 r ok (by simp) (by norm_num;omega)
  simp [show ¬53 ≤ r by omega] at c
  have z := masks_sound s t ha (base_valid h) c
  obtain ⟨k,l⟩ := packed_bits a n 53 r (180-i+j) h
  simp only [Allows,offset,code,Nat.testBit_shiftRight,
    show 180-i+(360*r+j)=360*r+(180-i+j) by omega]
  exact ⟨fun e => k (z.1 e),fun e => l (z.2 e)⟩
end Ground.Star
