From BusyCoq Require BB62 Helper.
From L3 Require lin3w_wipe.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3c3_marker lin3e27_inv.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e359_return lin3e25_body lin3e216_room lin3e213_train lin3r_round lin3e42_fast lin3e214_end lin3c9_glue lin3e9_inv lin3e251_deposit lin3e253_space.
Import ListNotations.
From L3 Require Import lin3e382_fund lin3e40_w4 lin3e20_zone lin3e371_end lin3e386_fund lin3e227_room lin3e227_upper lin3e9_ret lin3e20_asc lin3e38_lvl lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition row4 y := startL (N.of_nat (y-2)).
Lemma fresh4_ready n y :
 let ka:=level n in let e:=returnSize n in
 (p4 (S e)<=Z.of_nat y)%Z -> 2<=y /\ pre4 ka (row4 y).
Proof.
 intros ka e Y. set (P:=front4 ka).
 assert (A:RegA P) by exact (regA_PL ka 3 ltac:(unfold ka,level;lia)).
 assert (D:5<=P) by (unfold P,front4,Pnx;lia).
 assert (B:(4*M4K ka<=4^Z.of_nat P)%Z).
 { unfold M4K. change (PL ka 3) with P. lia. }
 assert (E:6+P+P<=S e).
 { pose proof (proj1 (regular_price n)) as H. unfold e,returnSize,endHeight,highQ,PEof,P,ka. lia. }
 assert (L:2<=y).
 { pose proof (compare_p4 1 (S e) ltac:(lia)) as T. change (4<=p4 (S e))%Z in T. lia. }
 split;[exact L|]. split;[apply TrGL_nil|].
 apply (large_B0 P _ _ A B).
 pose proof (compare_p4 (S (S (S (S (S (S (P+P))))))) (S e) ltac:(lia)) as T.
 rewrite !fourS,p4plus in T. rewrite fourS in Y. pose proof (four_pos P). assert (A0:(1<=p4 P*p4 P)%Z) by nia. clear - T Y A0. lia.
Qed.
Theorem walk_back4 ka y f tail e :
 Fin tail -> 2<=y ->
 exists R, mk6 *> trainE e f tail=den R 0inf /\
 forall l Bs x, (2<=x)%N ->
 exists extra a T, ge2 extra /\ (2<=a)%N /\
 gapsR extra ([S0]^^(N.to_nat (a-2)) *> den T 0inf)=
  [S0]^^(N.to_nat (x-2)) *> denZ (front4 ka) (zone4 ka (row4 y)) R /\
 lin3w_wipe.CHr (ls (ls l (btoks Bs)) (btoks [x])) [2;y] [Tp] (trainE e f tail)=
 Walk l (extra++Bs) a T.
Proof.
 intros F Y.
 assert (B:Fin (trainE e f tail)).
 { unfold trainE. apply Fin_pow. apply Fin_trainR. apply Fin_app. apply Fin_pow. exact F. }
 destruct B as (T & Eq). exists ((S1,6%N)::T).
 split;[rewrite Eq;reflexivity|].
 intros l Bs x X.
 exists [N.of_nat y;x],2%N,T.
 split;[constructor;[lia|constructor;[exact X|constructor]]|]. split;[lia|]. split.
 - change (zone4 ka (row4 y)) with [([N.of_nat (y-2)],@None N,@None N)].
   rewrite denZ_cons,trailR_one. replace (N.of_nat (y-2)) with (N.of_nat y-2)%N by lia.
   reflexivity.
 - unfold Walk,lin3w_wipe.CHr. rewrite Eq.
   change ([N.of_nat y;x]++Bs) with ([N.of_nat y]++[x]++Bs).
   rewrite !btoks_app,!lin3c9_glue.ls_app.
   change (btoks [N.of_nat y]) with [2;N.to_nat (N.of_nat y)]. rewrite Nat2N.id. reflexivity.
Qed.
