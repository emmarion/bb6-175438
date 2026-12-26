From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e107_sweep lin3e17_ret lin3e20_zone lin3e39_sz lin3e51_sweepv lin3e608_fold lin3e722_read lin3e723_intro lin3e723_train lin3e77_real lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e39_sz lin3e51_sweepv lin3e96_ind lin3e107_sweep lin3e107_cfold lin3e608_fold lin3e722_read lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e77_real lin3e17_ret lin3e723_train lin3e723_intro lin3e93_sweep.
Local Open Scope nat_scope.
Definition pastFrozen n P q b R dst :=
 exists d W G t,pastB P q b d /\ Rep d W G /\ dst=counted n d W G t (den R).
Theorem read_frozen n P q g R c :
 ChSz P -> wideEnough P q -> priceB P g ->
 atFrozen n P q (runsB P (Some g) R) c ->
 exists dst,c -[tm]->* dst /\ pastFrozen n P (q+PEof P) (residueB P g) R dst.
Proof.
 intros Word W Band (s & Y & G & t & A & D & ->).
 destruct (pass_B _ _ _ _ Word W Band A) as (a & E & K).
 assert (V:vsweepX s [OB (2*P+3) g]=Some a).
 { cbn [vsweepX]. rewrite E. reflexivity. }
 destruct (sweep_lawC _ _ _ V _ _ D (Lpin n) t (den R 0inf)) as (Y1 & G1 & t1 & B & Path & _).
 unfold counted,runsB. rewrite sRuns_den. cbn [den].
 replace (PEof P) with (S (2*P+3)) by (unfold PEof;lia). rewrite WOv_fzB by lia.
 replace (S (2*P+3)) with (PEof P) by (unfold PEof;lia).
 eexists. split;[exact Path|]. exists a,Y1,G1,t1. exact (conj K (conj B eq_refl)).
Qed.
