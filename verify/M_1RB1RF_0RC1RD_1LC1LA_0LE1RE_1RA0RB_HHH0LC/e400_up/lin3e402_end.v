From BusyCoq Require BB62 Helper TM.
From L3 Require lin3w_wipe.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope N_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3d25_train lin3e107_cfold lin3e126_foldz lin3e126_dv lin3e136_fs lin3e402_gate lin3e51_wakef lin3e12_place lin3d27_death lin3c3_marker lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition died y l X :=
 ls l [2;X] {{C}}> [S1] *> [S0]^^(6*Lp y+2) *>
   trainR (dtr y) (mk6 *> [S0]^^6 *> Ddeath *> 0inf).
Definition frozen y l X :=
 lin3w_wipe.CHr l [] (repeat Tp X) (fzB (S y) (tc tE *> 0inf)).
Lemma end_one y t g W G l n :
 let s:sst:=(K1,[],y,t) in
 vendV s g=Some (K1,[0%nat],S y,(oneEnd y t-Z.of_N g)%Z) ->
 (12*Z.of_nat (S y)<=oneEnd y t-Z.of_N g)%Z -> 1<=y ->
 Rep s W G ->
 exists X, cfgS s W l n ([S0]^^(N.to_nat G) *> Dv *> 0inf) -[tm]->+ died y l X /\
 (Z.of_nat X=Z.of_nat (n+clS s W+N.to_nat G+10)+oneEnd y t+p4 (S (S y))-4*Z.of_nat (S y)-4)%Z.
Proof.
 intros s F H A R.
 pose proof (vobjZC_ok s (ZV [] g) _ F) as Step.
 destruct (death_1_blank _ _ _ (S y) _ ltac:(lia) 0 Step ltac:(rewrite Nat2Z.inj_0,Z.mul_0_l,Z.add_0_r;exact H) W G R l n)
   as (X & Run & Price).
 cbn [objZ map trainR] in Run. rewrite zinf in Run. replace (S y-1) with y in Run by lia.
 exists X. split;[exact Run|]. cbn [olenZ1 tlenN] in Price. lia.
Qed.
Lemma end_even y t g W G l n :
 let s:sst:=(KE,[0%nat],y,t) in
 vendV s g=Some (KE,[],S (S y),(evenEnd y t-Z.of_N g)%Z) ->
 (12*Z.of_nat (S (S y))<=evenEnd y t-Z.of_N g)%Z ->
 Rep s W G ->
 exists X, cfgS s W l n ([S0]^^(N.to_nat G) *> Dv *> 0inf) -[tm]->+ frozen y l X /\
 (Z.of_nat X=Z.of_nat (n+clS s W+N.to_nat G+10)+evenEnd y t-4*Z.of_nat (S (S y))-4-Z.of_nat (tlen tE))%Z.
Proof.
 intros s F H R.
 pose proof (vobjZC_ok s (ZV [] g) _ F) as Step.
 destruct (freeze_P_blank _ _ _ (S (S y)) _ ltac:(lia) KE ltac:(discriminate) Step H W G R l [] n)
   as (X & Run & Price).
 cbn [objZ map trainR] in Run. rewrite zinf in Run. replace (S (S y)-1) with (S y) in Run by lia.
 exists X. split;[exact Run|]. cbn [olenZ1 tlenN kT] in Price. lia.
Qed.
