import FlatParameters.PowerFibers
import FlatParameters.UnaryDetect

namespace RSTT.FlatParameters.Derivation
open TT
set_option maxRecDepth 33000
set_option maxHeartbeats 8900000

namespace PowerTransfer
open Transpose TotalContraction

def strong (m : Nat) (a b f : Expr) := onFlat (cubes m a) (cubes m b) (act m a f)
variable {Γ : Env} {n : Nat} {a b c d f h v w p q t : Expr}

theorem allDims (m : Nat) (hn : n ≤ 1) (s : Strict f h v w)
    (ha : Judges (Γ.lock .flat) a (.univ n)) (hb : Judges (Γ.lock .flat) b (.univ n))
    (hc : Judges (Γ.lock .flat) c (.univ n)) (hd : Judges (Γ.lock .flat) d (.univ n))
    (hf : Judges (Γ.lock .flat) f (a.fn b)) (hh : Judges (Γ.lock .flat) h (c.fn d))
    (hv : Judges (Γ.lock .flat) v (a.fn c)) (hw : Judges (Γ.lock .flat) w (b.fn d))
    (hp : Judges Γ p (invertible a c v)) (hq : Judges Γ q (invertible b d w))
    (ht : Judges Γ t (strong m c d h)) :
    ∃ k, Judges Γ k (strong m a b f) := by
  induction m generalizing a b c d f h v w p q with
  | zero => exact transfer s ha hb hc hd hf hh hv hw hp hq ht
  | succ m ih =>
    obtain ⟨_,l⟩ := power hn ha.fromLock hc.fromLock hv.fromLock hp
    obtain ⟨_,r⟩ := power hn hb.fromLock hd.fromLock hw.fromLock hq
    exact ih (s.powered a b c) ha.power hb.power hc.power hd.power
      (powerAction ha hf) (powerAction hc hh) (powerAction ha hv) (powerAction hb hw) l r ht

theorem tests (hn : n ≤ 1) (detect : Detects n)
    (ha : Judges (Γ.lock .flat) a (.univ n)) (hb : Judges (Γ.lock .flat) b (.univ n))
    (hf : Judges (Γ.lock .flat) f (a.fn b))
    (u : ∀ m, ∃ k, Judges Γ k (strong m a b f)) (m : Nat) :
    ∃ k, Judges Γ k (Detection.test m a b f) := by
  obtain ⟨_,h⟩ := u m
  exact TotalContraction.zero hn detect (cubesTyped m ha) (cubesTyped m hb) (actTyped m ha hf) h

theorem criterion (hn : n ≤ 1) (detect : Detects n)
    (sep : Detection.SeparatesAt n (fun Δ z => ∃ k, Judges Δ k z))
    (ha : Judges (Γ.lock .flat) a (.univ n)) (hb : Judges (Γ.lock .flat) b (.univ n))
    (hf : Judges (Γ.lock .flat) f (a.fn b))
    (u : ∀ m, ∃ k, Judges Γ k (strong m a b f)) :
    ∃ k, Judges Γ k (invertible a b f) :=
  sep ha hb hf (tests hn detect ha hb hf u)

end PowerTransfer
end RSTT.FlatParameters.Derivation
