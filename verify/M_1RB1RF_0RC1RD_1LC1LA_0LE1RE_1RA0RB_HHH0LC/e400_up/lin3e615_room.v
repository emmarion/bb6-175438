From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e550_early lin3e550_first lin3e565_seed lin3e565_tail lin3e597_bound lin3e597_cut lin3e83_law lin3e92_crossz.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma growth_room k x : 7<=k -> firstPrice k x -> 410<x.
Proof.
 intros K X.
 apply (proj1 (X 410)). apply safe_second;[lia|].
   pose proof (uK_l k ltac:(lia)) as Z0. unfold uK in Z0. rewrite pK_l.
   assert (G:(200000+6*Z.of_nat k<=23*4^Z.of_nat k)%Z).
   { clear - K. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
   lia.
Qed.
Lemma row_room k x y :
 7<=k -> firstPrice k x -> thirdLimit k x y -> 13<=thirdLength y.
Proof.
 intros K X Y. pose proof (growth_room _ _ K X).
 pose proof (minimum_regular k x y ltac:(lia) X Y).
 pose proof (third_tail y ltac:(lia)). unfold thirdDate in *. lia.
Qed.
