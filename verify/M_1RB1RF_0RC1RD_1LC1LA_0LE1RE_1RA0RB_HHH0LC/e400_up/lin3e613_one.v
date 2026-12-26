From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e138_life1 lin3e107_cfold lin3e51_wakef lin3e17_val lin3e116_abs lin3e213_train lin3e401_scale lin3e401_first lin3e51_sweepv lin3e136_fs lin3e93_sweep lin3e611_train lin3e611_tail lin3e612_contact lin3e612_guard lin3e613_gain.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem large_one q p I W G l n :
 64<=p -> far_scale q (S p) -> enoughV q (S p) I -> (4*I<=3*p4 (S q)+608)%Z -> Rep (KE,[],q,waiting q p I) W G ->
 exists v, (p4 (S (S (p+q)))<=Z.of_nat v)%Z /\
 cfgS (KE,[],q,waiting q p I) W l n ([S0]^^(N.to_nat G) *> fbehind1 p 0 0inf)
  -[tm]->+ behindV (endSize q p) l v.
Proof.
 intros P A B H R.
 pose proof (vobjXC_ok (KE,[],q,waiting q p I) (OA (dtsN p) 0) _ (after_one _ _ _ P A B)) as F.
 pose proof A as (_ & U & L).
 pose proof (proj1 (high_start q p I ltac:(lia) ltac:(lia) H)) as T.
 pose proof (high_gain q p _ ltac:(lia) ltac:(lia) T) as V.
 pose proof (four_pos (S (S (p+q)))).
 assert (Y:3<=endSize q p) by (unfold endSize;lia).
 destruct (freeze_V_blank _ _ _ (endSize q p) (64*trv p (waiting q p I)+80)%Z
    ltac:(lia) F ltac:(lia) W G R l [] n) as ([|v] & Path & E);[lia|].
 exists v. split;[lia|]. unfold fbehind1. rewrite dts_train by (destruct A;lia). exact Path.
Qed.
Theorem large_token q p I W G l n :
 64<=p -> far_scale q (S p) -> enoughV q (S p) I -> (4*I<=3*p4 (S q)+608)%Z -> bres I=1 ->
 Rep (KV,[0],q,I) W G ->
 exists v,(p4 (S (S (p+q)))<=Z.of_nat v)%Z /\
 cfgS (KV,[0],q,I) W l n ([S0]^^(N.to_nat G) *> fzB (S p) ([S1] *> 0inf))
 -[tm]->+ behindV (endSize q p) l v.
Proof.
 intros P A B Cap M R.
 destruct (at_one q p I W G l n P A B M R) as (T & U & a & H & Run).
 destruct (large_one q p I T U l a P A B Cap H) as (v & L & Path).
 exists v. exact (conj L (evstep_progress_trans _ _ _ _ Run Path)).
Qed.
