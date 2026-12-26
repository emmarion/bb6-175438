(* lin3xs6_z_i03_scan: lin3i03_scan WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3i03_scan. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1 lin3e17_val lin3e20_zone lin3e227_upper lin3e331_unit lin3e41_tow lin3e525_tick lin3e573_order lin3e594_prefix lin3e659_bound lin3e675_drop lin3e695_drop lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e716_rear lin3e717_paid lin3e718_object lin3e725_tag lin3e727_middle lin3xs6_z_e727_middle lin3e727_object lin3xs6_z_e727_object lin3e727_six lin3xs6_z_e727_six lin3e93_sweep lin3e9_unit lin3f26_generic lin3h97_row lin3h97_scan lin3i03_meter.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e9_unit lin3e17_val lin3e20_zone lin3e41_tow lin3e108_l1 lin3e227_upper lin3e331_unit lin3e525_tick lin3e573_order lin3e659_bound lin3e675_drop lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_rear lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e594_prefix lin3e716_iter lin3e695_drop lin3e725_tag lin3e727_six lin3xs6_z_e727_six lin3e727_middle lin3xs6_z_e727_middle lin3e727_object lin3xs6_z_e727_object lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3e93_sweep lin3h97_scan lin3i03_meter.
From L3 Require Import lin3i03_scan.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Lemma unit_c mg f P q s gs p g hs y :
 (1<=mg)%Z -> 128<=P -> 1<=p -> 64<=y -> y+3+length hs<=limit P ->
 0<length hs -> Forall (taggedGap P) hs -> endBounds P y g ->
 (exists a,vtrain s (gs++dtsN p)=Some a /\ funding mg f P y 2 a) ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ funding mg false P (y+2+length hs) 3 e /\
  forall B,den (trailRuns gs (runsA p (Some g) (trailRuns hs B))) 0inf=obj (den B 0inf).
Proof.
 intros R0 L J Q U H G E (a & T & V) F.
 destruct (close_unit mg f P y a s _ _ hs R0 L Q U H G T V E) as (u & e & O & R & M).
 pose proof (StepM_trans _ _ _ _ _ _ _ (fullM_motion _ _ _ _ O) (trainM_ok _ _ _ R)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split;[exact M|].
 intro B. rewrite (view_unit gs p g (trailRuns hs B) J),trailRuns_den,markers. reflexivity.
Qed.
Section RowC.
Variables (d:ldat) (r:Z) (u0:nat).
Hypothesis Hrow:lin3h97_row.rowOK d r u0.
Lemma paid_c mg f u m q s :
 let h:=wideMarker d r u in let P:=dP d in
 (1<=mg)%Z -> u0<=u -> 0<h -> h<m -> pricesFit d r u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 (tollL P<=valueAt d r u h)%Z ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ funding mg false P (q+P+3+(m-h)) 3 e /\
  forall B,den (paidRear d r u h (remainderAt d r u m h B)) 0inf=obj (den B 0inf).
Proof.
 intros h P R U H J G Q V Pay A.
 destruct Hrow as (L & _ & Hpaid & _ & _). fold P in L.
 set (hs:=skipn h (passGaps d r u m)).
 destruct (lin3f26_generic.row_remaining d r u m h G) as [Len T]. fold hs in Len,T.
 pose proof (Hpaid u (q+P+1) U H ltac:(fold P;lia) Pay) as E.
 destruct (unit_c mg f P q s [sixGap P] P _ hs (q+P+1) R L ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) T E
   (whole_train mg f P q s R L Q ltac:(lia) A) A) as (obj & len & e & Run & M & D).
 exists obj,len,e. split;[exact Run|]. split.
 - replace (q+P+3+(m-h)) with (q+P+1+2+length hs) by lia. exact M.
 - intro B. exact (D B).
Qed.
Lemma lean_c mg f u q s p gs :
 let h:=wideMarker d r u in let P:=dP d in
 let x:=valueAt d r u h in
 (1<=mg)%Z -> u0<=u -> 0<length gs -> Forall (taggedGap P) gs ->
 64<=q -> q+P+5+length gs<=limit P ->
 (AP P<x<tollL P)%Z -> dropAt d x p ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ funding mg false P (q+P+4+length gs) 3 e /\
  forall B,den (leanRear d r u h p (trailRuns gs B)) 0inf=obj (den B 0inf).
Proof.
 intros h P x R U J T Q V E D A.
 destruct Hrow as (L & _ & _ & Hmid & Hend). fold P in L.
 set (j:=P-p-1).
 assert (F:1<=p<P) by exact (proj1 D).
 pose proof (Hmid u (S (S q+j)) p U ltac:(fold P;unfold j;lia) (proj2 E) D) as G.
 destruct (Hend u (q+P+2) U ltac:(fold P;lia) E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(4<=Z.of_N (t-2)%N<=64*p4 P)%Z).
 { unfold t. fold h P x in Z0. lia. }
 destruct (unit_c mg f P q s (sixGap P::leanGs p j t) p _ gs (q+P+2) R L ltac:(lia) ltac:(lia) ltac:(lia) J T Out
   (short_train mg f P p q s t R L F Q ltac:(lia) A Z1 G) A) as (obj & len & e & Run & M & I).
 exists obj,len,e. split;[exact Run|]. split.
 - replace (q+P+4+length gs) with (q+P+2+2+length gs) by lia. exact M.
 - intro B. exact (I B).
Qed.
Theorem turn_c mg f u m q s :
 let h:=wideMarker d r u in let P:=dP d in
 (1<=mg)%Z -> u0<=u -> 0<h ->
 canKeep d r u m -> pricesFit d r u m ->
 (h+2<=m \/ (h<m /\ (tollL P<=valueAt d r u h)%Z)) ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 funding mg f P q 3 s ->
 exists obj len e,StepM s obj len e /\ funding mg false P (q+P+3+(m-h)) 3 e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros h P R U H (_ & _ & F & X & _) G Alt Q V A.
 destruct (Z.leb (tollL (dP d)) (valueAt d r u h)) eqn:Cost.
 - pose proof Cost as Cost2. apply Z.leb_le in Cost2.
   destruct (paid_c mg f u m q s R U H ltac:(fold h;destruct Alt;lia) G Q V Cost2 A)
     as (obj & len & e & Run & M & I).
   exists obj,len,e. split;[exact Run|]. split;[exact M|].
   intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
 - pose proof Cost as Cost2. apply Z.leb_gt in Cost2.
   assert (J:h+2<=m) by (destruct Alt as [J|[_ Pay]];[exact J|fold P in Cost2;lia]).
   set (gs:=skipn (S h) (passGaps d r u m)).
   destruct (lin3f26_generic.row_remaining d r u m (S h) G) as [Len T]. fold gs in Len,T.
   pose proof (proj2 (aligned_drop d _ (proj1 (proj2 Hrow)) X (conj F Cost2))) as D.
   destruct (lean_c mg f u q s (fall d (valueAt d r u h)) gs R U ltac:(lia) T Q
     ltac:(fold h P;lia) (conj F Cost2) D A) as (obj & len & e & Run & M & I).
   exists obj,len,e. split;[exact Run|]. split.
   + replace (q+P+3+(m-h)) with (q+P+4+length gs) by lia. exact M.
   + intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
Qed.
Theorem rewind_c mg u m t :
 let P:=dP d in
 (1<=mg)%Z -> u0<=u -> guardsW d r u m t ->
 forall (f:bool) w s,64<=w -> w+t*(P+3)+m+1<=limit P+savedCount d r u m t ->
 funding mg f P w 3 s ->
 exists obj len e y,StepM s obj len e /\
  funding mg (match t with 0=>f | S _=>false end) P y 3 e /\
  y+savedCount d r u m t=w+t*(P+3)+m /\
  forall B,den (rearAfter d r u m t B) 0inf=obj (den B 0inf).
Proof.
 intros P R U. induction t as [|t IH];intros Can f w s Q L A.
 - pose proof (trainM_ok [] s s eq_refl) as Run0.
   do 2 eexists. exists s,w. split;[exact Run0|]. split;[exact A|].
   split;[cbn [Nat.mul savedCount];lia|]. intro B. reflexivity.
 - destruct (Can t (Nat.lt_succ_diag_r _)) as (H & Step & G & Alt).
   pose proof (savedW_le d r u m t (fun a X=>Can a ltac:(lia))) as Z.
   set (z:=savedCount d r u m t) in *. set (h:=wideMarker d r (u+t)) in *.
   cbn [savedCount] in L. fold h in L.
   rewrite Nat.mul_succ_l in L |- *.
   assert (Hz:h<=z) by (destruct Alt;lia).
   destruct (turn_c mg f (u+t) z w s R ltac:(lia) H Step G Alt Q ltac:(fold h P;lia) A)
     as (o1 & l1 & e1 & Run1 & M1 & D1).
   fold h P in M1.
   destruct (IH (fun a X=>Can a ltac:(lia)) false (w+P+3+(z-h)) e1 ltac:(lia) ltac:(fold z;lia) M1)
     as (o2 & l2 & e2 & y & Run2 & M2 & Y & D2).
   exists (fun x:side=>o1 (o2 x)),(l1+l2),e2,y.
   split;[exact (StepM_trans _ _ _ _ _ _ _ Run1 Run2)|].
   split;[destruct t;exact M2|].
   split;[cbn [savedCount];fold h;fold z in Y;lia|].
   intro B. cbn [rearAfter]. rewrite D1,D2. reflexivity.
Qed.
End RowC.
