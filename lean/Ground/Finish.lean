import Ground.Propagate

namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 1000000

lemma entry_symm (i j d : ℕ) : entry i j d = entry j i d := by
  unfold entry; ring
lemma lower_upper_symm (a b : Box) : lower a b = lower b a ∧ upper a b = upper b a := by
  have arc' : arc a b = arc b a := by
    have h : ((mid a:ℤ)-mid b).natAbs = ((mid b:ℤ)-mid a).natAbs := by omega
    simp [arc,h]
  have er : error a b = error b a := by unfold error; ring
  simp only [lower,upper,minimum,maximum,er,du,dl,arc',Nat.add_comm (half a) (half b)]
  simp only [entry_symm b.x a.x,entry_symm (b.x+b.w) a.x,entry_symm b.x (a.x+a.w),
    entry_symm (b.x+b.w) (a.x+a.w),min_assoc,min_left_comm,min_comm,
    max_assoc,max_left_comm,max_comm]
  exact ⟨trivial,trivial⟩
lemma short_rev {a b} (h : short a b) : short b a := by
  unfold short at *
  rwa [(lower_upper_symm b a).1,(lower_upper_symm b a).2]
lemma long_rev {a b} (h : long a b) : long b a := by
  unfold long at *
  rwa [(lower_upper_symm b a).1]

structure Bucket where
  dom : ℕ
  adj : Masks

def compatible (b : I → Box) :=
  ∀ i j, i ≠ j → short (b i) (b j) ∨ long (b i) (b j)

def Tracks (b : I → Box) (n : I → ℕ) (g : Bucket) :=
  ∀ i, Has g.dom (n i) → ∀ j, i ≠ j → Allows (b i) (b j) g.adj (n j)

def badMask (g : Bucket) (d : ℕ) := if d = 9 then g.adj.l else g.adj.s
def ready (g : I → Bucket) (h : Bool) :=
  ∀ i : I, (g i).dom &&& (g i).adj.any = 0 ∧ ∀ j : I, i ≠ j →
    (badMask (g i) (D h i j) &&& (g j).dom = 0 ∨
      badMask (g j) (D h i j) &&& (g i).dom = 0)

instance (g : I → Bucket) (h : Bool) : Decidable (ready g h) := by
  unfold ready; infer_instance

def Good (b : I → Box) := ∃ h e, matchGraph b h e

lemma conclude {b : I → Box} {n : I → ℕ} {g : I → Bucket} {h : Bool} (c : compatible b)
    (t : ∀ i, Tracks b n (g i)) (cover : ∀ j, ∃ i, Has (g i).dom (n j))
    (ok : ready g h) : Good b := by
  choose a hit using cover
  have inj : Function.Injective a := by
    intro i j e
    by_contra ne
    have m := t _ i (hit i) j ne
    apply disj (ok (a i)).1 (by rw [e]; exact hit j)
    exact has_or.mpr ((c i j ne).imp m.1 m.2)
  let q := Equiv.ofBijective a ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have e (i : I) : Has (g i).dom (n (q.symm i)) := by
    have u := hit (q.symm i)
    rwa [show a (q.symm i) = i from q.apply_symm_apply _] at u
  refine ⟨h,q.symm,?_⟩
  intro i j ne
  have v := q.symm.injective.ne ne
  have s := t _ _ (e i) _ v
  have u := t _ _ (e j) _ v.symm
  have a := (ok i).2 j ne
  constructor
  · intro hd hl
    simp only [badMask,if_pos hd] at a
    exact a.elim (fun r => disj r (s.2 hl) (e j)) (fun r => disj r (u.2 (long_rev hl)) (e i))
  · intro hd hs
    simp only [badMask,if_neg hd.ne'] at a
    exact a.elim (fun r => disj r (s.1 hs) (e j)) (fun r => disj r (u.1 (short_rev hs)) (e i))

def big (i : Fin 5) := 19080+i.val
def nums (z : Z) : I → ℕ := Fin.append big z
def headBox (w : Box × Box) : Fin 5 → Box := ![pole,az 0 0,az 7052 1,w.1,w.2]
lemma board_eq (w : Box × Box) (f : Fin 7 → Box) :
    board w f = Fin.append (headBox w) f := by
  funext i
  fin_cases i <;> rfl

def bit (i : ℕ) := 1 <<< i
lemma bit_spec (i j) : Has (bit i) j ↔ i=j := by
  simp only [Has,bit,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq]

def anchors : ℕ := 31 <<< 19080
lemma mem_anchors : ∀ i, Has anchors (big i) := by decide +kernel
def keep (s : ℕ) := s % (1 <<< 19080)
lemma keep_spec {s i} (h : Has s i) (a : i < 19080) : Has (keep s) i := by
  unfold Has at *
  simp only [keep,Nat.one_shiftLeft,Nat.testBit_mod_two_pow,decide_eq_true a,h,Bool.and_self]
lemma small_keep {s i} (h : Has (keep s) i) : i < 19080 := by
  simp only [Has,keep,Nat.one_shiftLeft,Nat.testBit_mod_two_pow,Bool.and_eq_true,
    decide_eq_true_eq] at h
  exact h.1

def group (T : ℕ → Masks) (s : ℕ) (l : List ℕ) : Bucket :=
  let m := foldRows T s l
  ⟨keep s,⟨m.s ||| anchors,m.l ||| anchors⟩⟩
def spike (i : Fin 5) (m : Masks) (l r : ℕ) : Bucket :=
  ⟨bit (big i),⟨keep (offset m 0).s ||| (l <<< 19080),
    keep (offset m 0).l ||| (r <<< 19080)⟩⟩

structure Places (T : ℕ → Masks) (z : Z) (w : Box × Box) (f : Fin 7 → Box) : Prop where
  small : ∀ i, z i < 19080
  belt : ∀ i j, Allows (f i) (f j) (env T (z i)) (z j)
  link : ∀ i j m, GoodRow (headBox w i) m →
    Allows (headBox w i) (f j) (offset m 0) (z j)

variable {T : ℕ → Masks} {z : Z} {w : Box × Box} {f : Fin 7 → Box}

lemma Places.group (p : Places T z w f) (s : ℕ) (l : List ℕ) :
    Tracks (board w f) (nums z) (group T s l) := by
  rw [board_eq]
  intro i
  refine Fin.addCases (m := 5) (n := 7) ?_ ?_ i
  · intro a ha
    rw [nums,Fin.append_left] at ha
    have b := small_keep (s := s) ha
    unfold big at b; omega
  intro a ha j
  rw [nums,Fin.append_right] at ha
  have h : Has s (z a) := by
    change Has (keep s) _ at ha
    simp only [Has,keep,Nat.one_shiftLeft,Nat.testBit_mod_two_pow,Bool.and_eq_true] at ha
    exact ha.2
  refine Fin.addCases (m := 5) (n := 7) ?_ ?_ j
  · intro b _
    rw [nums,Fin.append_left,Fin.append_left]
    exact ⟨fun _ => has_or.mpr (Or.inr (mem_anchors _)),
      fun _ => has_or.mpr (Or.inr (mem_anchors _))⟩
  · intro b _
    rw [nums,Fin.append_right,Fin.append_right,Fin.append_right]
    obtain ⟨q,r⟩ := foldRows_sound T l h (p.small b)
    exact ⟨fun e => has_or.mpr (Or.inl (q ((p.belt a b).1 e))),
      fun e => has_or.mpr (Or.inl (r ((p.belt a b).2 e)))⟩

def inter (w : Box × Box) (i : Fin 5) (b : Bucket) : Prop :=
  ∀ j : Fin 5, i ≠ j → Allows (headBox w i) (headBox w j) b.adj (big j)

instance (w : Box × Box) (i : Fin 5) (b : Bucket) : Decidable (inter w i b) := by
  unfold inter Allows short long; infer_instance

lemma Places.spike (p : Places T z w f) (i : Fin 5) (m : Masks) (l r : ℕ)
    (ok : GoodRow (headBox w i) m) (e : inter w i (spike i m l r)) :
    Tracks (board w f) (nums z) (spike i m l r) := by
  rw [board_eq]
  intro a ha
  have g := (bit_spec _ _).mp (show Has (bit (big i)) (nums z a) from ha)
  have eq : a = i.castAdd 7 := by
    clear ha
    revert g
    refine Fin.addCases (m := 5) (n := 7) ?_ ?_ a
    · intro j
      rw [nums,Fin.append_left]
      unfold big; intro h; congr 1; omega
    · intro j
      rw [nums,Fin.append_right]
      have := p.small j; unfold big; omega
  subst a
  intro j
  rw [Fin.append_left]
  refine Fin.addCases (m := 5) (n := 7) ?_ ?_ j
  · intro b ne
    rw [nums,Fin.append_left,Fin.append_left]
    exact e _ (fun h => ne (by rw [h]))
  · intro b _
    rw [nums,Fin.append_right,Fin.append_right]
    have t := p.link i b m ok
    exact ⟨fun h => has_or.mpr (Or.inl (keep_spec (t.1 h) (p.small _))),
      fun h => has_or.mpr (Or.inl (keep_spec (t.2 h) (p.small _)))⟩
end Ground.Star
