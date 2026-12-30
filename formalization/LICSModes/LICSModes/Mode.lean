/-!
The ordered-monoid presentation of Gratzer, Weinberger and Buchholtz,
LICS 2026, §2.3. Composition is written in function order. In particular
op and the identity are incomparable, and a second op cancels the first.
-/
namespace RSTT.LICS
inductive Mode where
  | plain
  | flat
  | sharp
  | op
  deriving DecidableEq, Repr

namespace Mode
def mul : Mode → Mode → Mode
  | plain, a => a
  | flat, _ => flat
  | sharp, _ => sharp
  | op, plain => op
  | op, flat => flat
  | op, sharp => sharp
  | op, op => plain

scoped infixl:70 " ⋆ " => Mode.mul

def Cell (a b : Mode) : Prop := a = flat ∨ b = sharp ∨ a = b
instance (a b : Mode) : Decidable (Cell a b) := by unfold Cell; infer_instance

@[simp] theorem left (μ : Mode) : plain ⋆ μ = μ := rfl
@[simp] theorem right (μ : Mode) : μ ⋆ plain = μ := by cases μ <;> rfl
@[simp] theorem flat_mul (μ : Mode) : flat ⋆ μ = flat := rfl
@[simp] theorem sharp_mul (μ : Mode) : sharp ⋆ μ = sharp := rfl
@[simp] theorem op_op : op ⋆ op = plain := rfl
@[simp] theorem op_flat : op ⋆ flat = flat := rfl
@[simp] theorem op_sharp : op ⋆ sharp = sharp := rfl

theorem assoc (μ ν ξ : Mode) : (μ ⋆ ν) ⋆ ξ = μ ⋆ (ν ⋆ ξ) := by
  cases μ <;> cases ν <;> cases ξ <;> rfl

theorem refl (μ : Mode) : Cell μ μ := .inr (.inr rfl)
theorem bottom (μ : Mode) : Cell flat μ := .inl rfl
theorem top (μ : Mode) : Cell μ sharp := .inr (.inl rfl)
theorem trans {a b c : Mode} : Cell a b → Cell b c → Cell a c := by
  unfold Cell; grind
theorem antisymm {a b : Mode} : Cell a b → Cell b a → a = b := by
  unfold Cell; grind
theorem horiz {a b c d : Mode} (h : Cell a b) (k : Cell c d) :
    Cell (a ⋆ c) (b ⋆ d) := by
  rcases h with rfl | rfl | rfl
  · exact bottom _
  · exact top _
  · cases a
    · exact k
    · exact refl _
    · exact refl _
    · rcases k with rfl | rfl | rfl
      · exact bottom _
      · exact top _
      · exact refl _

/-- Precisely the equations on generators in §2.3, with an ambient ordered monoid. -/
structure Presentation (M : Type u) where
  unit : M
  disc : M
  codisc : M
  dual : M
  comp : M → M → M
  le : M → M → Prop
  left : ∀ x, comp unit x = x
  right : ∀ x, comp x unit = x
  assoc : ∀ x y z, comp (comp x y) z = comp x (comp y z)
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  anti : ∀ {x y}, le x y → le y x → x = y
  mono : ∀ {a b c d}, le a b → le c d → le (comp a c) (comp b d)
  dd : comp disc disc = disc
  ds : comp disc codisc = disc
  do' : comp disc dual = disc
  sd : comp codisc disc = codisc
  ss : comp codisc codisc = codisc
  so : comp codisc dual = codisc
  oo : comp dual dual = unit
  lower : le disc unit
  upper : le unit codisc

namespace Presentation
variable {M : Type u} (P : Presentation M)

def read : Mode → M
  | plain => P.unit
  | flat => P.disc
  | sharp => P.codisc
  | op => P.dual

theorem disc_dual : P.le P.disc P.dual := by
  have h := P.mono P.lower (P.refl P.dual)
  rwa [P.do', P.left] at h
theorem dual_codisc : P.le P.dual P.codisc := by
  have h := P.mono P.upper (P.refl P.dual)
  rwa [P.so, P.left] at h

theorem dual_disc : P.comp P.dual P.disc = P.disc := by
  have h := P.mono P.disc_dual (P.refl P.disc)
  rw [P.dd] at h
  have k := P.mono (P.refl P.dual) h
  rw [← P.assoc, P.oo, P.left] at k
  exact P.anti k h

theorem dual_sharp : P.comp P.dual P.codisc = P.codisc := by
  have h := P.mono P.dual_codisc (P.refl P.codisc)
  rw [P.ss] at h
  have k := P.mono (P.refl P.dual) h
  rw [← P.assoc, P.oo, P.left] at k
  exact P.anti h k

theorem mul (a b : Mode) : P.read (a ⋆ b) = P.comp (P.read a) (P.read b) := by
  cases a <;> cases b <;>
    simp [Mode.mul,read,P.left,P.right,P.dd,P.ds,P.do',P.sd,P.ss,P.so,P.oo,P.dual_disc,P.dual_sharp]

theorem cell {a b} (h : Cell a b) : P.le (P.read a) (P.read b) := by
  rcases h with rfl | rfl | rfl
  · cases b
    · exact P.lower
    · exact P.refl _
    · exact P.trans P.lower P.upper
    · exact P.disc_dual
  · cases a
    · exact P.upper
    · exact P.trans P.lower P.upper
    · exact P.refl _
    · exact P.dual_codisc
  · exact P.refl _

theorem unique (f : Mode → M) (e : f plain = P.unit) (d : f flat = P.disc)
    (s : f sharp = P.codisc) (o : f op = P.dual) : f = P.read := by
  funext a
  cases a <;> assumption
end Presentation

def initial : Presentation Mode :=
  ⟨plain,flat,sharp,op,mul,Cell,left,right,assoc,refl,@trans,@antisymm,@horiz,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,bottom _,top _⟩

end Mode
end RSTT.LICS
