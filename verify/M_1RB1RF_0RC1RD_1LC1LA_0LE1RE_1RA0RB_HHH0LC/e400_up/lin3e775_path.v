From BusyCoq Require BB62 Helper Individual62 TM.
From L3 Require lin3b2_rle lin3d25_train lin3d28_dd lin3e17_ret lin3e17_val lin3e20_asc lin3e230_enter lin3e775_child lin3e775_walk lin3e9_inv lin3m2_ahalf lin3r_round lin3r_rules.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3b2_rle lin3d25_train lin3d28_dd lin3m2_ahalf lin3e9_inv lin3e17_val lin3e17_ret lin3e20_asc.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e9_unit.KR lin3e570_row.rowIn.
From L3 Require Import lin3e775_child lin3e775_walk lin3e230_enter.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Definition shortExit P s b G gs Bs n T v :=
 let q:=P+(P-n) in
 forall g l R,(4100<=g)%N -> (shortCost q n T<=Z.of_N g-4)%Z ->
 ge2 (Z.to_N v::Bs) /\ (5<=shortToken q n T)%Z /\
 upAt P l s b G (trailR gs (trainR (map N.to_nat (dtsN P))
   (Dd *> [S0]^^(N.to_nat g) *> den R 0inf))) -[tm]->+
 Walk l (Z.to_N v::Bs) (Z.to_N (shortToken q n T))
 (sRuns (WOv (2*P+3))++(S0,Z.to_N (Z.of_N g-4-shortCost q n T))::R).
Theorem reach_walk P s b G gs Bs a c H n T v :
 Crosses P s b G gs Bs a c H ->
 n<=P -> (6<=v)%Z -> shorter P a c H n T v ->
 shortExit P s b G gs Bs n T v.
Proof.
 intros (Ge & _ & Cross) N0 V (i & m & Bill & Run). unfold shortExit. intros g l R Hg Room. set (q:=P+(P-n)) in *.
 destruct (short_walk q n T v i m g Bs l R Bill Hg V Room) as [Token Over].
 split;[constructor;[lia|exact Ge]|]. split;[exact Token|].
 replace (2*P+3) with (q+n+3) by (unfold q;lia).
 pose proof (Run g (ls l (btoks Bs)) (den R 0inf) Hg) as Merge.
 unfold upAt. eapply evstep_progress_trans;[apply Cross|].
 exact (progress_trans _ _ _ _ Merge Over).
Qed.
