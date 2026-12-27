import Ground.Gram

noncomputable section
open scoped RealInnerProductSpace Classical
namespace Ground.Star
set_option linter.all false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048
abbrev I := Fin 12

def dist0 : I → I → ℕ :=
  ![![0,9,27,36,27,9,9,27,18,27,9,18],
    ![9,0,9,27,36,27,9,18,27,27,18,9],
    ![27,9,0,9,27,36,18,9,27,18,27,9],
    ![36,27,9,0,9,27,27,9,18,9,27,18],
    ![27,36,27,9,0,9,27,18,9,9,18,27],
    ![9,27,36,27,9,0,18,27,9,18,9,27],
    ![9,9,18,27,27,18,0,9,9,36,27,27],
    ![27,18,9,9,18,27,9,0,9,27,36,27],
    ![18,27,27,18,9,9,9,9,0,27,27,36],
    ![27,27,18,9,9,18,36,27,27,0,9,9],
    ![9,18,27,27,18,9,27,36,27,9,0,9],
    ![18,9,9,18,27,27,27,27,36,9,9,0]]

def dist1 : I → I → ℕ :=
  ![![0,9,27,36,27,9,9,27,18,9,27,18],
    ![9,0,9,27,36,27,9,18,27,9,18,27],
    ![27,9,0,9,27,36,18,9,27,18,9,27],
    ![36,27,9,0,9,27,27,9,18,27,9,18],
    ![27,36,27,9,0,9,27,18,9,27,18,9],
    ![9,27,36,27,9,0,18,27,9,18,27,9],
    ![9,9,18,27,27,18,0,9,9,24,33,33],
    ![27,18,9,9,18,27,9,0,9,33,24,33],
    ![18,27,27,18,9,9,9,9,0,33,33,24],
    ![9,9,18,27,27,18,24,33,33,0,9,9],
    ![27,18,9,9,18,27,33,24,33,9,0,9],
    ![18,27,27,18,9,9,33,33,24,9,9,0]]

def D (h : Bool) := if h then dist1 else dist0

def Alt (h : Bool) (p a b c d : I) :=
  D h p a = 9 ∧ D h p b = 9 ∧ D h p c = 9 ∧ D h p d = 9 ∧
  D h a b = 9 ∧ D h c d = 9 ∧ D h b c = 18 ∧ D h d a = 18 ∧
  D h a c = 27 ∧ D h b d = 27
def Adj (h : Bool) (p a b c d : I) :=
  D h p a = 9 ∧ D h p b = 9 ∧ D h p c = 9 ∧ D h p d = 9 ∧
  D h a b = 9 ∧ D h b c = 9 ∧ D h c d = 18 ∧ D h d a = 18 ∧
  D h a c = 24 ∧ D h b d = 27

instance (h : Bool) (p a b c d : I) : Decidable (Alt h p a b c d) := by unfold Alt; infer_instance
instance (h : Bool) (p a b c d : I) : Decidable (Adj h p a b c d) := by unfold Adj; infer_instance

lemma symmetric : ∀ h i j, D h i j = D h j i := by decide +kernel

lemma complement : ∀ h i j, D h i j = 18 → ∃ u v,
    D h u v = 18 ∧ D h i u = 9 ∧ D h i v = 9 ∧ D h j u = 9 ∧ D h j v = 9 := by
  decide +kernel

lemma turns (h : Bool) (i j : I) (sq : D h i j = 18) :
    (∃ p a d, Alt h p a i j d) ∨
    (∃ p a b, Adj h p a b i j) ∨ (∃ p a b, Adj h p a b j i) := by
  cases h
  · have cases : ∀ i j, D false i j = 18 →
      (i = 0 ∧ j = 8) ∨
      (i = 0 ∧ j = 11) ∨
      (i = 1 ∧ j = 7) ∨
      (i = 1 ∧ j = 10) ∨
      (i = 2 ∧ j = 6) ∨
      (i = 2 ∧ j = 9) ∨
      (i = 3 ∧ j = 8) ∨
      (i = 3 ∧ j = 11) ∨
      (i = 4 ∧ j = 7) ∨
      (i = 4 ∧ j = 10) ∨
      (i = 5 ∧ j = 6) ∨
      (i = 5 ∧ j = 9) ∨
      (i = 6 ∧ j = 2) ∨
      (i = 6 ∧ j = 5) ∨
      (i = 7 ∧ j = 1) ∨
      (i = 7 ∧ j = 4) ∨
      (i = 8 ∧ j = 0) ∨
      (i = 8 ∧ j = 3) ∨
      (i = 9 ∧ j = 2) ∨
      (i = 9 ∧ j = 5) ∨
      (i = 10 ∧ j = 1) ∨
      (i = 10 ∧ j = 4) ∨
      (i = 11 ∧ j = 0) ∨
      (i = 11 ∧ j = 3) := by decide +kernel
    rcases cases i j sq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · left; exact ⟨5,10,4,by decide⟩
    · left; exact ⟨1,6,2,by decide⟩
    · left; exact ⟨2,11,3,by decide⟩
    · left; exact ⟨0,6,5,by decide⟩
    · left; exact ⟨1,11,0,by decide⟩
    · left; exact ⟨3,7,4,by decide⟩
    · left; exact ⟨4,9,5,by decide⟩
    · left; exact ⟨2,7,1,by decide⟩
    · left; exact ⟨3,9,2,by decide⟩
    · left; exact ⟨5,8,0,by decide⟩
    · left; exact ⟨0,10,1,by decide⟩
    · left; exact ⟨4,8,3,by decide⟩
    · left; exact ⟨1,0,11,by decide⟩
    · left; exact ⟨0,1,10,by decide⟩
    · left; exact ⟨2,3,11,by decide⟩
    · left; exact ⟨3,2,9,by decide⟩
    · left; exact ⟨5,4,10,by decide⟩
    · left; exact ⟨4,5,9,by decide⟩
    · left; exact ⟨3,4,7,by decide⟩
    · left; exact ⟨4,3,8,by decide⟩
    · left; exact ⟨0,5,6,by decide⟩
    · left; exact ⟨5,0,8,by decide⟩
    · left; exact ⟨1,2,6,by decide⟩
    · left; exact ⟨2,1,7,by decide⟩
  
  · have cases : ∀ i j, D true i j = 18 →
      (i = 0 ∧ j = 8) ∨
      (i = 0 ∧ j = 11) ∨
      (i = 1 ∧ j = 7) ∨
      (i = 1 ∧ j = 10) ∨
      (i = 2 ∧ j = 6) ∨
      (i = 2 ∧ j = 9) ∨
      (i = 3 ∧ j = 8) ∨
      (i = 3 ∧ j = 11) ∨
      (i = 4 ∧ j = 7) ∨
      (i = 4 ∧ j = 10) ∨
      (i = 5 ∧ j = 6) ∨
      (i = 5 ∧ j = 9) ∨
      (i = 6 ∧ j = 2) ∨
      (i = 6 ∧ j = 5) ∨
      (i = 7 ∧ j = 1) ∨
      (i = 7 ∧ j = 4) ∨
      (i = 8 ∧ j = 0) ∨
      (i = 8 ∧ j = 3) ∨
      (i = 9 ∧ j = 2) ∨
      (i = 9 ∧ j = 5) ∨
      (i = 10 ∧ j = 1) ∨
      (i = 10 ∧ j = 4) ∨
      (i = 11 ∧ j = 0) ∨
      (i = 11 ∧ j = 3) := by decide +kernel
    rcases cases i j sq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · right; right; exact ⟨5,11,4,by decide⟩
    · right; right; exact ⟨5,8,4,by decide⟩
    · right; right; exact ⟨2,10,3,by decide⟩
    · right; right; exact ⟨2,7,3,by decide⟩
    · right; right; exact ⟨1,9,0,by decide⟩
    · right; right; exact ⟨1,6,0,by decide⟩
    · right; right; exact ⟨4,11,5,by decide⟩
    · right; right; exact ⟨4,8,5,by decide⟩
    · right; right; exact ⟨3,10,2,by decide⟩
    · right; right; exact ⟨3,7,2,by decide⟩
    · right; right; exact ⟨0,9,1,by decide⟩
    · right; right; exact ⟨0,6,1,by decide⟩
    · right; left; exact ⟨1,9,0,by decide⟩
    · right; left; exact ⟨0,9,1,by decide⟩
    · right; left; exact ⟨2,10,3,by decide⟩
    · right; left; exact ⟨3,10,2,by decide⟩
    · right; left; exact ⟨5,11,4,by decide⟩
    · right; left; exact ⟨4,11,5,by decide⟩
    · right; left; exact ⟨1,6,0,by decide⟩
    · right; left; exact ⟨0,6,1,by decide⟩
    · right; left; exact ⟨2,7,3,by decide⟩
    · right; left; exact ⟨3,7,2,by decide⟩
    · right; left; exact ⟨5,8,4,by decide⟩
    · right; left; exact ⟨4,8,5,by decide⟩
end Ground.Star
