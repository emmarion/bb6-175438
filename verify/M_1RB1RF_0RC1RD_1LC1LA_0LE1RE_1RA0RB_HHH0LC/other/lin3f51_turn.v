From L3 Require lin3e27_geo lin3e699_bound lin3e699_guard lin3e699_pin lin3e83_law.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e83_law lin3e699_guard lin3e699_bound lin3e699_pin.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK lin3e35_kap.P0K lin3e137_cnt.cntA lin3e696_room.lastRoom lastTurn Z.pow.
Lemma turn_pin k q :
 (7<=k)%nat -> charge k q<2^pK k -> 2^pK k<=charge k (S q) -> lastTurn k=S q.
Proof.
 intros K A B. destruct (turn_spec k K) as (_ & X & Bd). unfold turnsOK in X,Bd. apply Z.ltb_ge in X.
 destruct (Nat.lt_trichotomy (lastTurn k) (S q)) as [D|[D|D]];[|exact D|].
 - exfalso. destruct (Nat.eq_dec (lastTurn k) q) as [E|E].
   + rewrite E in X. lia.
   + pose proof (charge_rise k (lastTurn k) q ltac:(lia)) as R. unfold lam2 in R. lia.
 - specialize (Bd (S q) D). apply Z.ltb_lt in Bd. lia.
Qed.
Local Transparent Z.pow Yq.
Local Opaque Z.pow Yq.
