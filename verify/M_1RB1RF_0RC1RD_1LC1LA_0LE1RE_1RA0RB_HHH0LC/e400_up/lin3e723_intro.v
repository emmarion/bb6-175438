From L3 Require lin3e105_skel lin3e107_sweep lin3e20_zone lin3e39_sz lin3e51_sweepv lin3e51_vbf lin3e707_cost lin3e714_reserve lin3e714_train lin3e722_read lin3e723_hold lin3e723_train lin3e723_word lin3e93_sweep.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e39_sz lin3e51_vbf lin3e51_sweepv lin3e105_skel lin3e107_sweep lin3e707_cost lin3e714_reserve lin3e714_train lin3e722_read lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque p4 lin3e111_marg.BQ.
From L3 Require Import lin3e723_word lin3e723_train lin3e723_hold lin3e93_sweep.
Local Open Scope nat_scope.
Definition frozenCost P := bneedV (2*P+3).
Definition priceB P g :=
 (p4 (Pnx P)<=Z.of_N g-Z.of_N (frozenCost P)<=64*p4 (Pnx P))%Z.
Definition residueB P g := rN (g-frozenCost P)%N.
Definition pastB P q b := margin 10 (p4 (Pnx P)) K1 0 q b.
Lemma frozen_case s P q :
 ahead P q s ->
 pX s (2*P+3)=2*P+2 /\ bnX s (2*P+3)=frozenCost P.
Proof.
 destruct s as [[[j Hd] y] I]. intros [(-> & _) _].
 cbn [pX bnX kOf isV]. split;[lia|reflexivity].
Qed.
Theorem pass_B P q s g :
 ChSz P -> wideEnough P q -> priceB P g -> ahead P q s ->
 exists a,vobjX s (OB (2*P+3) g)=Some a /\ pastB P (q+PEof P) (residueB P g) a.
Proof.
 intros Word W Band H.
 destruct (frozen_case _ _ _ H) as [X Y].
 destruct (upper_cost _ _ W) as ([L U] & C).
 pose proof W as (M & Q & D).
 assert (A:128<=Pnx P) by (unfold Pnx;lia).
 pose proof (big_price _ A) as F.
 pose proof (room_frozen P M) as T.
 unfold priceB in Band.
 assert (Check:bchkV (2*P+3) g=true) by (apply size_check;[exact Word|unfold frozenCost in Band;lia]).
 destruct (bank_frozen _ q (2*P+3) s g F Q ltac:(lia) ltac:(lia) Check H) as (v & E & J).
 destruct (frozen_train P q v W J) as (u & R & G).
 pose proof (small_cost (2*P+1) (q+(2*P+2)) ltac:(lia) D) as B.
 destruct (bank_false _ (q+(2*P+2)) u (g-frozenCost P)%N F ltac:(lia) (Z.le_trans _ _ _ B U)
   ltac:(lia) G) as (a & Z0 & K).
 exists a. split.
 - cbn [vobjX]. rewrite E,X,Y,R. exact Z0.
 - replace (q+PEof P) with (q+(2*P+2)+2) by (unfold PEof;lia). exact K.
Qed.
