From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e605_wake lin3e401_scale lin3e401_first lin3e394_cross lin3e233_mark lin3e233_train lin3e233_middle lin3e366_train lin3e107_cfold lin3e138_life1 lin3e138_frz1c lin3e98_frz0 lin3e51_wakef lin3e44_reach lin3e213_train lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma crossed_residue p I b :
 bres (valueD p I-Z.of_nat b)=b mod 4.
Proof.
 destruct (bres_spec (valueD p I-Z.of_nat b)) as (d & D & S0a).
 pose proof (Nat.div_mod b 4 ltac:(lia)).
 pose proof (Nat.mod_upper_bound b 4 ltac:(lia)).
 unfold valueD in *. lia.
Qed.
Definition one_done q e p b I j l dst :=
 let x:=e-2 in let z:=sizeD q x in
 exists W G n,
 let J:=(valueD x I-Z.of_nat b)%Z in let s:=wakeState z p J in
 lin3e233_middle.middle q I /\ enoughV z p J /\
 Rep s W G /\
 n+clS s W+N.to_nat G+length (fb1L p 0)=
 j+trainMass (S (S x))+14+b+length (fz1L p (Nfz p+0)) /\
 dst=cfgS s W l n ([S0]^^(N.to_nat G) *> fbehind1 p 0 0inf).
Theorem take_one q e p b src left I j :
 scales3 q (e-2) -> far_scale (sizeD q (e-2)) p ->
 (Z.of_nat b<=p4 (z3 q (e-2)))%Z -> 2<=b mod 4 ->
 lin3e233_middle.middle q I ->
 before_drop q (e-2) I j left b (fzB p ([S1] *> 0inf)) src ->
 exists dst, src -[tm]->* dst /\ one_done q e p b I j left dst.
Proof.
 intros Scale Size Top B Mid Before.
 destruct Before as (W & n & g & RepW & Eq & Room & Cost & Bal).
 set (x:=e-2) in *. set (z:=sizeD q x) in *.
 pose proof (enough_train _ _ _ _ _ Scale Mid Size Top) as E. fold x z in E.
 assert (R:2<=bres (valueD x I-Z.of_nat b)<=3).
 { rewrite crossed_residue. pose proof (Nat.mod_upper_bound b 4 ltac:(lia)). lia. }
 destruct (counted_one z p _ 0 Size E R W _ RepW left n 0inf)
   as (Y & h & v & RepY & Run & Count).
 rewrite Nat2N.id,lin3e44_reach.zeros_blank in Run.
 rewrite Nat2N.id in Count.
 eexists. split;[rewrite Eq;exact Run|].
 exists Y,h,v.
 split;[exact Mid|]. split;[exact E|]. split;[exact RepY|].
 split;[|reflexivity]. etransitivity;[exact Count|]. unfold trainMass. fold x. cbn [clS]. unfold trainMass in Bal. lia.
Qed.
