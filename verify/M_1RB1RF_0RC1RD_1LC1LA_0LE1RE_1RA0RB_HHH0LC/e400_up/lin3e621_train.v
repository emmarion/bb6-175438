From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e213_train lin3e401_scale lin3e17_val lin3e107_cfold lin3e401_first lin3e605_wake lin3e116_abs lin3e51_sweepv lin3e138_life1 lin3e136_fs lin3e611_train lin3e611_tail lin3e613_gain lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e612_contact lin3e621_fund lin3e612_guard.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem capped_large_one q p I W G l n :
 64<=p -> far_scale q (S p) -> enoughV q (S p) I -> (4*I<=3*p4 (S q)+608)%Z -> Rep (KE,[],q,waiting q p I) W G ->
 pricedWake q p (KE,[],q,waiting q p I) W G n ->
 exists v, (p4 (S (S (p+q)))<=Z.of_nat v<=512*p4 (p+q))%Z /\
 cfgS (KE,[],q,waiting q p I) W l n ([S0]^^(N.to_nat G) *> fbehind1 p 0 0inf)
  -[tm]->+ behindV (endSize q p) l v.
Proof.
 intros P A B H R Cap.
 pose proof (vobjXC_ok (KE,[],q,waiting q p I) (OA (dtsN p) 0) _ (after_one _ _ _ P A B)) as F.
 pose proof A as (_ & U & L).
 pose proof (proj1 (high_start q p I ltac:(lia) ltac:(lia) H)) as T.
 pose proof (high_gain q p _ ltac:(lia) ltac:(lia) T) as V.
 pose proof (four_pos (S (S (p+q)))).
 assert (Y:3<=endSize q p) by (unfold endSize;lia).
 destruct (freeze_V_blank _ _ _ (endSize q p) (64*trv p (waiting q p I)+80)%Z
    ltac:(lia) F ltac:(lia) W G R l [] n) as ([|v] & Path & E);[lia|].
 exists v. split.
 - split;[lia|]. exact (freeze_cap q p _ _ _ _ _ _ _ ltac:(lia) ltac:(lia) Cap R F E).
 - unfold fbehind1. rewrite dts_train by (destruct A;lia). exact Path.
Qed.
Lemma capped_large_train q p I W G l n :
 far_scale q p -> enoughV q p I -> (4*I<=3*p4 (S q)+608)%Z -> Rep (wakeState q p I) W G ->
 pricedWake q p (wakeState q p I) W G n ->
 exists v, (p4 (S (S (p+q)))<=Z.of_nat v<=512*p4 (p+q))%Z /\
 cfgS (wakeState q p I) W l n ([S0]^^(N.to_nat G) *> fbehind1 p 0 0inf)
  -[tm]->+ behindV (endSize q p) l v.
Proof.
 intros A B C R Cap.
 pose proof (vobjXC_ok (wakeState q p I) (OA (dtsN p) 0) _ (after_wake _ _ _ A B)) as F.
 pose proof A as (P & U & L).
 pose proof (proj2 (high_start q p I P L C)) as T.
 pose proof (high_gain q p _ P ltac:(lia) T) as V. fold (endValue q p I) in V.
 pose proof (four_pos (S (S (p+q)))).
 assert (Y:3<=endSize q p) by (unfold endSize;lia).
 destruct (freeze_V_blank _ _ _ (endSize q p) (endValue q p I)
    ltac:(lia) F ltac:(lia) W G R l [] n) as ([|v] & Path & E);[lia|].
 exists v. split.
 - split;[lia|]. exact (freeze_cap q p _ _ _ _ _ _ _ ltac:(lia) ltac:(lia) Cap R F E).
 - unfold fbehind1. rewrite dts_train by (destruct A;lia). exact Path.
Qed.
