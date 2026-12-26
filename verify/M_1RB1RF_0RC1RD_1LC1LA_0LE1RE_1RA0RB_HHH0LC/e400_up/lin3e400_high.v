From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3r20_round lin3e9_unit lin3r20_jumpc lin3e190_merge lin3e194_cut lin3e38_lvk lin3e399_vo lin3e399_stop lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e93_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma large_offset q p I b :
 let z:=sizeD q p in
 scales3 q p -> lin3e233_middle.middle q I ->
 (Z.of_nat b<=p4 (z3 q p))%Z ->
 (3*Z.of_N (LpN z+1)<vOffset z (valueD p I-Z.of_nat b))%Z.
Proof.
 intros z S0 M Top.
 pose proof (train3_range _ _ _ S0 M) as (_ & L & _).
 assert (A:5<=z3 q p) by (unfold z3;destruct S0;lia).
 pose proof (lin3e38_lvk.p4_lin _ A) as B. rewrite <-p4_eq in B.
 unfold vOffset,lin3r20_jumpc.Kc,offR,baseF. cbn [levF isOdd regN N.eqb].
 unfold valueD,z,sizeD. lia.
Qed.
Lemma head_zero z V B l r dst :
 (3*Z.of_N (LpN z+1)<vOffset z V)%Z -> stopped_V z V B l r dst ->
 let i:=stopAt (FVO z) (vOffset z V) in
 (LpN z+1<i /\ hdF (FVO z) i=0 /\ 1<=rrF (FVO z) i<LpN z)%N.
Proof.
 intros H ((_ & E & _) & (_ & J) & _) i.
 fold i in E,J. unfold offset,psi in E.
 assert (A:(LpN z+1<i)%N) by lia.
 cbn [maxSN] in J. unfold hdF,rrF. cbn [isOdd levF].
 rewrite (proj2 (N.eqb_neq i 0) ltac:(lia)), (proj2 (N.leb_gt i (LpN z)) ltac:(lia)).
 lia.
Qed.
