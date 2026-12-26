From L3 Require lin3e108_l1s lin3e134_tok lin3e137_cnt lin3e221_loop lin3e35_kap lin3e368_origin lin3e36_res lin3e37_lean lin3e477_index lin3e702_case lin3e705_end lin3e705_gate lin3e705_price lin3e706_single lin3e707_train lin3e708_chain lin3e708_paid lin3e83_law lin3e92_inv.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e35_kap lin3e83_law lin3e137_cnt lin3e221_loop lin3e368_origin.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK P0K cntA lin3e696_room.lastRoom.
Local Open Scope Z_scope.
Local Opaque lin3e699_guard.lastTurn.
From L3 Require Import lin3e92_inv lin3e702_case lin3e36_res lin3e705_gate lin3e705_end lin3e705_price lin3e706_single lin3e477_index lin3e134_tok lin3e37_lean lin3e108_l1s lin3e708_paid lin3e708_chain lin3e707_train.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent pK P0K cntA.
Import ListNotations.
Definition stock n q := turnsLeft (S n) (tailPairs q).
Definition objects n q g :=
 let k:=level n in
 trlO k (i0K k+(tailBase k q-2)) (tailWait q) g [] (finalPlan n (tailPairs q)).
Lemma fits_stock n q :
 let k:=level n in 2*tailPairs q+4<=cntA (S n) false ->
 PK k+7+stock n q*(PK k+3)+tailWait q<=ceiling k.
Proof.
 intros k H. destruct (turns_spec _ _ H) as (_ & L).
 fold (stock n q) in L.
 pose proof (last_margin (S n) false) as J. cbv zeta in J.
 replace (S n+3) with k in J by (unfold k,level;lia).
 unfold pK,expZ,last_index in J. cbn [Nat.add] in J.
 assert (A:cntA (S n) false<=P0K k) by (destruct (Nat.even (S n));lia).
 assert (B:stock n q<=P0K k) by lia.
 assert (C:tailWait q<=P0K k) by (unfold tailWait,tailPairs in *;lia).
 clear - B C. unfold PK,ceiling. rewrite Nat.pow_2_r.
 pose proof (Nat.mul_le_mono_r _ _ (2*P0K k+2+3) B). nia.
Qed.
Theorem object_series n q g :
 let m:=S n in let k:=level n in 7<=k -> lowerBand k q -> (L6K k<=g)%N ->
 series k g (tailWait q) (tailSeed m+1) (stock n q) (objects n q g) /\
 PK k+7+stock n q*(PK k+3)+tailWait q<=ceiling k.
Proof.
 intros m k K F Pay.
 destruct (fourth_room n q K F) as (A & X & N & R).
 split;[|apply fits_stock;exact N].
 destruct (fourth_amount k q K F) as (E & Y).
 pose proof (fourth_paid k q K F) as C.
 fold k in X,R,A. rewrite <-R in E,Y,C.
 set (a:=tailBase k q) in *. set (i:=i0K k+(a-2)) in *.
 set (t:=tailWait q) in *. set (u:=stock n q).
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m _ N) as (U & L). change (turnsLeft m (tailPairs q)) with u in U,L.
 assert (Z:cntA m false=i+2+2*u+leftCount m)
   by (unfold firstIndex,origin in X;unfold i;lia).
 pose proof (align_last m i u Z) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 unfold objects,finalPlan. fold k a i t m. change (turnsLeft m (tailPairs q)) with u.
 destruct u as [|v];[lia|]. replace (S v-1) with v by lia.
 pose proof (count_room k i t _ _ v B D ltac:(unfold t,tailWait;lia) E H Y) as J.
 exact (plan_series k _ _ v _ _ _ ltac:(lia) B D J H ltac:(unfold expOK in *;lia) Pay C).
Qed.
