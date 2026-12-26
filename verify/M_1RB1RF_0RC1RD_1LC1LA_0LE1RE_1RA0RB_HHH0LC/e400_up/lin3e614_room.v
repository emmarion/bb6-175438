From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e550_early lin3e550_first lin3e83_law lin3e92_crossz lin3e614_tower.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma first_room k x : 7<=k -> firstPrice k x -> 300<x.
Proof.
 intros K X.
 apply (proj1 (X 300)). apply safe_second;[lia|].
   pose proof (uK_l k ltac:(lia)) as Z0. unfold uK in Z0. rewrite pK_l.
   assert (G:(140000+6*Z.of_nat k<=23*4^Z.of_nat k)%Z).
   { clear - K. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
   lia.
Qed.
Theorem ample k : 7<=k -> exists x,firstPrice k x /\ 125+duration 2<=x.
Proof.
 intro K. destruct (first_price k ltac:(lia)) as (x & X & _).
 exists x. split;[exact X|]. change (253<=x).
 exact (Nat.le_trans 253 300 x ltac:(lia) (Nat.lt_le_incl _ _ (first_room _ _ K X))).
Qed.
