From BusyCoq Require BB62 Helper TM.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e213_train lin3e233_mark lin3e233_middle lin3e366_train lin3e401_scale lin3e17_val lin3e107_cfold lin3e401_first lin3e605_wake lin3e605_rear lin3e605_split lin3e51_sweepv lin3e138_life1 lin3e136_fs lin3e611_train lin3e611_tail lin3e613_gain lin3e610_bound lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma large_train q p I W G l n :
 far_scale q p -> enoughV q p I -> (4*I<=3*p4 (S q)+608)%Z -> Rep (wakeState q p I) W G ->
 exists v, (p4 (S (S (p+q)))<=Z.of_nat v)%Z /\
 cfgS (wakeState q p I) W l n ([S0]^^(N.to_nat G) *> fbehind1 p 0 0inf)
  -[tm]->+ behindV (endSize q p) l v.
Proof.
 intros A B C R.
 pose proof (vobjXC_ok (wakeState q p I) (OA (dtsN p) 0) _ (after_wake _ _ _ A B)) as F.
 pose proof A as (P & U & L).
 pose proof (proj2 (high_start q p I P L C)) as T.
 pose proof (high_gain q p _ P ltac:(lia) T) as V. fold (endValue q p I) in V.
 pose proof (four_pos (S (S (p+q)))).
 assert (Y:3<=endSize q p) by (unfold endSize;lia).
 destruct (freeze_V_blank _ _ _ (endSize q p) (endValue q p I)
    ltac:(lia) F ltac:(lia) W G R l [] n) as ([|v] & Path & E);[lia|].
 exists v. split;[lia|]. unfold fbehind1. rewrite dts_train by (destruct A;lia). exact Path.
Qed.
Theorem large_two_three u q e b c l a dst :
 let p:=farSize true u in let z:=sizeD q (e-2) in
 scales3 q (e-2) -> far_scale z p -> 2<=b mod 4 ->
 keptLeaf true u q e b c l a dst ->
 exists v,(p4 (S (S (p+z)))<=Z.of_nat v)%Z /\ dst -[tm]->+ behindV (endSize z p) l v.
Proof.
 intros p z S0a A B (j & M & _ & H).
 rewrite (proj2 (Nat.ltb_ge _ _) B) in H.
 change (one_done q e p b (atOdd q (fst a) (snd a)) j l dst) in H.
 destruct H as (W & G & n & _ & V & R & _ & ->).
 exact (large_train z p _ W G l n A V (cross_top _ _ _ b S0a M) R).
Qed.
