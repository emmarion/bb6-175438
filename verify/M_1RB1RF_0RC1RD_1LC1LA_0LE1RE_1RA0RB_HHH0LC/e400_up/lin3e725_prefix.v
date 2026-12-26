From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e20_zone lin3e331_unit lin3e608_fold lin3e714_reserve lin3e714_train lin3e715_saved lin3e723_law lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e107_cfold lin3e331_unit lin3e608_fold lin3e714_reserve lin3e714_train lin3e715_saved lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e505_pay.exitPay lin3e668_law.finalCall.
From L3 Require Import lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
From L3 Require Import lin3e96_ind lin3e723_law lin3e93_sweep.
Local Open Scope nat_scope.
Lemma same_train r P k h gs :
 (1<=r)%Z -> 128<=P -> k<>KV -> Forall (taggedGap P) gs ->
 forall q s,64<=q -> q+length gs<=limit P ->
 margin r (p4 P) k h q 3 s ->
 exists d,vtrain s gs=Some d /\ margin r (p4 P) k h (q+length gs) 3 d.
Proof.
 intros R L K G. induction G as [|g gs [X T] H IH];intros q s Q U F;cbn [length] in *.
 - rewrite Nat.add_0_r. exists s;auto.
 - destruct (scale_marker r P k h q 3 s g R L ltac:(lia) K F X)
     as (u & E & J). rewrite T in J.
   cbn [vtrain]. rewrite E. replace (q+S (length gs)) with (S q+length gs) by lia.
   exact (IH (S q) u ltac:(lia) ltac:(lia) J).
Qed.
Theorem pass_second_prefix n P q gs R c :
 128<=Pnx P -> 64<=q -> q+length gs<=limit (Pnx P) ->
 Forall (taggedGap (Pnx P)) gs ->
 pastFrozen n P q 3 (trailRuns gs R) c ->
 exists dst,c -[tm]->* dst /\ pastFrozen n P (q+length gs) 3 R dst.
Proof.
 intros L Q C X (s & W & G & t & H & A & ->).
 destruct (same_train 10 _ K1 0 gs ltac:(lia) L ltac:(discriminate) X q s Q C H)
   as (d & E & V).
 destruct (vtrainC_ok _ _ _ E _ _ A (Lpin n) t (den R 0inf)) as (W1 & G1 & t1 & F & Run & _).
 rewrite <-markers in Run. unfold counted. rewrite trailRuns_den.
 eexists. split;[exact Run|]. exists d,W1,G1,t1. exact (conj V (conj F eq_refl)).
Qed.
