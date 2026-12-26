From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_round lin3w_wipe lin3e16_res lin3e35_kap lin3e78_old lin3e96_ind lin3e137_cnt.
Import ListNotations.
From L3 Require Import lin3e205_turn lin3e197_turn lin3e209_supply lin3e216_room lin3e213_train lin3e360_gap lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition from_index m Fb i :=
 resN (Lres m Fb) (List.map (lin3e78_old.chk (S m+2)) (seq i (cntA m false-i))).
Lemma take_pair m Fb i v r : i+2<=cntA m false ->
 lin3w_wipe.CHr (from_index m Fb i) [2;v] [Tp] r =
 input (S m+2) i v (from_index m Fb (i+2)) r.
Proof.
 intro H. unfold from_index,input.
 replace (cntA m false-i) with (S (S (cntA m false-(i+2)))) by lia.
 replace (i+2) with (S (S i)) by lia. reflexivity.
Qed.
Lemma funds_next ka : 3<=ka ->
 (64*p4 (baseE ka)<=p4 (S (next_size (P0K ka))))%Z.
Proof.
 intro H.
 pose proof (compare_p4 (S (S (S (baseE ka)))) (S (next_size (P0K ka)))
   ltac:(unfold baseE,next_size,end_size,tsize;lia)) as T.
 rewrite base_scale,base_scale,fourS in T. lia.
Qed.
