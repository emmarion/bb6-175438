From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e111_item lin3e123_chk lin3e17_val lin3e20_zone lin3e331_unit lin3e51_sweepv lin3e608_fold lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e714_unit lin3e715_pass lin3e715_saved lin3e717_paid lin3e718_six lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e107_cfold lin3e111_item lin3e123_chk lin3e331_unit lin3e608_fold lin3e707_cost lin3e714_reserve lin3e714_step lin3e714_train lin3e714_unit lin3e715_saved lin3e715_pass lin3e717_paid lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e96_ind lin3e718_six lin3e93_sweep.
Local Open Scope nat_scope.
Lemma read_end P q s gs g y :
 128<=P -> 64<=y<=limit P ->
 vtrain s gs=Some q -> credit P y 2 q -> endBounds P y g ->
 exists d,vobj s (OA gs g)=Some d /\ margin 9 (p4 P) KV 1 (y+3) 3 d.
Proof.
 intros L [Q U] E H ([A B] & R).
 destruct (bank_end 9 (p4 P) KE 1 y q g KV 1 (3+y) ltac:(lia) (small_cost P y L U)
   (big_price _ L) Q ltac:(discriminate) H A B eq_refl) as (d & F & V).
 rewrite R in V. exists d. cbn [vobj]. rewrite E. replace (y+3) with (3+y) by lia. auto.
Qed.
Lemma join_saved P q s gs :
 128<=P -> 64<=q -> q+length gs<=limit P -> 0<length gs ->
 Forall (taggedGap P) gs -> margin 9 (p4 P) KV 1 q 3 s ->
 exists d,vtrain s gs=Some d /\ credit P (q+length gs-1) 3 d.
Proof.
 intros L Q U H G F. destruct G as [|g gs A B];cbn [length] in *;[lia|].
 destruct (rejoin 9 P q s g ltac:(lia) L ltac:(lia) F A) as (a & E & V).
 cbn [vtrain]. rewrite E. replace (q+S (length gs)-1) with (q+length gs) by lia.
 exact (same_phase 9 P gs ltac:(lia) L B q a Q ltac:(lia) V).
Qed.
Definition reading n P q R c :=
 exists s W G t,credit P q 3 s /\ Rep s W G /\ c=counted n s W G t (den R).
Lemma view_unit gs p g R :
 1<=p -> den (trailRuns gs (runsA p (Some g) R)) 0inf =
 objsV [OA (gs++dtsN p) g] (den R 0inf).
Proof.
 intro H. rewrite trailRuns_den.
 pose proof (packed_unit gs p g R H) as E. unfold packA in E. cbn [toS itemsV] in E.
 rewrite combined,explicit_gaps,unit_expand in E by exact H. exact E.
Qed.
Theorem sweep_unit n P q c gs p g hs B y :
 128<=P -> 1<=p -> 64<=y -> y+3+length hs<=limit P ->
 0<length hs -> Forall (taggedGap P) hs ->
 endBounds P y g ->
 (forall s,credit P q 3 s ->
   exists a,vtrain s (gs++dtsN p)=Some a /\ credit P y 2 a) ->
 reading n P q (trailRuns gs (runsA p (Some g) (trailRuns hs B))) c ->
 exists dst,c -[tm]->* dst /\ reading n P (y+2+length hs) B dst.
Proof.
 intros L J Q U H G E Train (s & W & A & t & F & D & ->).
 destruct (Train s F) as (a & T & V).
 destruct (read_end P a s _ _ y L ltac:(lia) T V E) as (u & O & I).
 destruct (join_saved P (y+3) u hs L ltac:(lia) U H G I) as (d & R & M).
 destruct (StepOKC_trans _ _ _ _ _ _ _ (full_motion _ _ _ _ O) (vtrainC_ok _ _ _ R)
   _ _ D (Lpin n) t (den B 0inf)) as (W1 & G1 & t1 & F1 & Path & _).
 rewrite <-markers in Path. unfold counted. rewrite view_unit,trailRuns_den by exact J.
 eexists. split;[exact Path|]. replace (y+2+length hs) with (y+3+length hs-1) by lia.
 exists d,W1,G1,t1. exact (conj M (conj F1 eq_refl)).
Qed.
