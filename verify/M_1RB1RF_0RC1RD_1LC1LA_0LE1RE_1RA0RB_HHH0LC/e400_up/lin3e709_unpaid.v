From L3 Require lin3e137_cnt lin3e221_loop lin3e368_origin lin3e36_res lin3e37_lean lin3e478_moves lin3e702_case lin3e705_end lin3e705_gate lin3e705_price lin3e706_single lin3e708_row lin3e709_body lin3e709_edge lin3e709_old lin3e92_inv.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e137_cnt lin3e221_loop lin3e368_origin.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e83_law.Yq lin3e83_law.pK lin3e35_kap.P0K cntA lin3e696_room.lastRoom.
Local Open Scope Z_scope.
Local Opaque lin3e699_guard.lastTurn.
From L3 Require Import lin3e92_inv lin3e702_case lin3e36_res lin3e705_gate lin3e705_end lin3e705_price lin3e706_single lin3e37_lean.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Local Transparent lin3e83_law.pK lin3e35_kap.P0K cntA.
Import ListNotations.
From L3 Require Import lin3e708_row lin3e709_edge lin3e709_old lin3e709_body lin3e478_moves.
Local Open Scope nat_scope.
Definition lastThree n q :=
 three (level n) (i0K (level n)+(tailBase (level n) q-2)) (tailWait q).
Theorem oldest_exact n q g pre o :
 let k:=level n in 7<=k -> lowerBand k q -> (L6K k<=g)%N ->
 objects n q g=pre++[o] -> pending o=lastThree n q++[g].
Proof.
 intros k K F Pay O. set (m:=S n).
 destruct (fourth_room n q K F) as (A & X & N & R).
 destruct (fourth_amount k q K F) as (E & Y).
 pose proof (first_charge k q K F) as C.
 fold k in X,R,A. rewrite <-R in E,Y,C.
 set (a:=tailBase k q) in *. set (i:=i0K k+(a-2)) in *.
 set (t:=tailWait q) in *. set (u:=stock n q).
 assert (M:m+3=k) by (unfold m,k,level;lia).
 destruct (turns_spec m _ N) as (U & L). change (turnsLeft m (tailPairs q)) with u in U,L.
 assert (Z:cntA m false=i+2+2*u+leftCount m)
   by (unfold firstIndex,origin in X;unfold i;lia).
 pose proof (align_last m i u Z) as H. rewrite M in H.
 destruct (seed_cases m) as (B & D). rewrite M in D.
 unfold objects,finalPlan in O. fold k a i t m in O. change (turnsLeft m (tailPairs q)) with u in O.
 destruct u as [|v];[lia|]. replace (S v-1) with v in O by lia.
 pose proof (count_room k i t _ _ v B D ltac:(unfold t,tailWait;lia) E H Y) as J.
 pose proof (schedule_ready k _ _ v _ _ _ ltac:(lia) B D J H ltac:(unfold expOK in *;lia) Pay) as P.
 exact (pending_exact k _ i t g pre o ltac:(lia) ltac:(unfold t,tailWait;lia) E C P O).
Qed.
