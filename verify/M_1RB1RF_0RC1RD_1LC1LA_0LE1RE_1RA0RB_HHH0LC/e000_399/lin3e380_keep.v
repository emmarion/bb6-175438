From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e221_loop lin3e203_ret lin3e359_return lin3e213_train lin3e371_end lin3e368_opening lin3e375_size lin3e238_cross lin3e240_guard lin3e377_exit lin3e377_guard lin3e377_date lin3e377_prices lin3e377_step lin3e38_lvk lin3e136_gap lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma reserve_far q p d B f extra :
 let e:=endHeight q p in
 (10<=e)%nat -> Z.of_nat (Z.to_nat (returnedMass false q p d B))<=10*p4 e ->
 extra+2*power e<=Z.of_nat f ->
 extra<=Z.of_nat (Z.to_nat (remainingFar false q p d f)).
Proof.
 intros e E Y F.
 pose proof (p4_Lp (e-1)) as L. replace (S (e-1)) with e in L by lia.
 pose proof (lin3e38_lvk.p4_lin e ltac:(lia)) as U. rewrite <-p4_eq in U.
 pose proof (four_pos p).
 assert (W:0<=(8*(p4 p-1)+12*Z.of_nat p)/3) by (apply Z.div_pos;lia).
 unfold power in F. rewrite <-p4_eq in F.
 replace (e+3)%nat with (S (S (S e))) in F by lia. rewrite !fourS in F.
 unfold remainingFar,returnedMass,endSize in *. fold e in Y |- *.
 unfold debtR. rewrite fourS in Y |- *. lia.
Qed.
Local Open Scope nat_scope.
Lemma keep_extra n y g extra :
 let ka:=level n in let q:=even4 ka in let p:=middleSize n in
 branch n=false -> (extra+needFar false q p<=Z.of_nat g)%Z ->
 let '(v,b):=restartMap n y g in
 (Z.of_nat v<=10*p4 (shape n))%Z -> (extra<=Z.of_nat b)%Z.
Proof.
 intros ka q p H F.
 unfold restartMap,shape. rewrite H. cbv zeta.
 intro V. refine (reserve_far q p _ _ g extra _ V F).
 pose proof (reentry_scale n) as T.
 fold ka in T. fold q p in T. unfold scales4,endHeight in *. lia.
Qed.
