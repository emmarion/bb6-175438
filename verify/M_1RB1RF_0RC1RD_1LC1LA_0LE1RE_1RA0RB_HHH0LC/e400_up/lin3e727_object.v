From BusyCoq Require Individual62 TM.
From L3 Require lin3b2_rle lin3e107_cfold lin3e17_val lin3e20_zone lin3e331_unit lin3e51_sweepv lin3e608_fold lin3e707_cost lin3e714_step lin3e714_train lin3e714_unit lin3e715_pass lin3e715_saved lin3e717_paid lin3e718_object lin3e727_six lin3e93_sweep lin3e96_ind lin3r_rules.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e17_val lin3e20_zone lin3e51_sweepv lin3e107_cfold lin3e331_unit lin3e608_fold lin3e707_cost lin3e714_step lin3e714_train lin3e714_unit lin3e715_saved lin3e715_pass lin3e717_paid lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e718_object lin3e96_ind lin3e727_six lin3e93_sweep.
Local Open Scope nat_scope.
Definition scanning n r f P q R c :=
 exists s W G t,funding r f P q 3 s /\ Rep s W G /\ c=counted n s W G t (den R).
Lemma close_unit r f P y a s gs g hs :
 (1<=r)%Z -> 128<=P -> 64<=y -> y+3+length hs<=limit P ->
 0<length hs -> Forall (taggedGap P) hs ->
 vtrain s gs=Some a -> funding r f P y 2 a -> endBounds P y g ->
 exists u d,vobj s (OA gs g)=Some u /\ vtrain u hs=Some d /\
 funding r false P (y+2+length hs) 3 d.
Proof.
 intros R L Q U J G E F ([A B] & T).
 assert (S0:=small_cost P y L ltac:(unfold limit in U;lia)).
 destruct f.
 - destruct (bank_end r (p4 P) K1 0 y a g KE 1 (2+y) R S0 (big_price _ L) Q
     ltac:(discriminate) F A B eq_refl) as (u & V & M).
   rewrite T in M. replace (2+y) with (y+2) in M by lia.
   destruct (same_phase r P hs R L G (y+2) u ltac:(lia) ltac:(lia) M) as (d & D & H).
   exists u,d. cbn [vobj]. rewrite E. exact (conj V (conj D H)).
 - destruct (bank_end r (p4 P) KE 1 y a g KV 1 (3+y) R S0 (big_price _ L) Q
     ltac:(discriminate) F A B eq_refl) as (u & V & M).
   rewrite T in M. replace (3+y) with (y+3) in M by lia.
   destruct G as [|g0 hs C D];cbn [length] in *;[lia|].
   destruct (rejoin r P (y+3) u g0 R L ltac:(lia) M C) as (w & W & I).
   destruct (same_phase r P hs R L D (y+3) w ltac:(lia) ltac:(lia) I) as (d & Z0 & H).
   exists u,d. cbn [vobj vtrain]. rewrite E,W.
   replace (y+2+S (length hs)) with (y+3+length hs) by lia. exact (conj V (conj Z0 H)).
Qed.
Theorem scan_unit n r f P q c gs p g hs B y :
 (1<=r)%Z -> 128<=P -> 1<=p -> 64<=y -> y+3+length hs<=limit P ->
 0<length hs -> Forall (taggedGap P) hs ->
 endBounds P y g ->
 (forall s,funding r f P q 3 s ->
   exists a,vtrain s (gs++dtsN p)=Some a /\ funding r f P y 2 a) ->
 scanning n r f P q (trailRuns gs (runsA p (Some g) (trailRuns hs B))) c ->
 exists dst,c -[tm]->* dst /\ scanning n r false P (y+2+length hs) B dst.
Proof.
 intros R0 L J Q U H G E Train (s & W & A & t & F & D & ->).
 destruct (Train s F) as (a & T & V).
 destruct (close_unit r f P y a s _ _ hs R0 L Q U H G T V E) as (u & d & O & R & M).
 destruct (StepOKC_trans _ _ _ _ _ _ _ (full_motion _ _ _ _ O) (vtrainC_ok _ _ _ R)
   _ _ D (Lpin n) t (den B 0inf)) as (W1 & G1 & t1 & F1 & Path & _).
 rewrite <-markers in Path. unfold counted. rewrite view_unit,trailRuns_den by exact J.
 eexists. split;[exact Path|].
 exists d,W1,G1,t1. exact (conj M (conj F1 eq_refl)).
Qed.
