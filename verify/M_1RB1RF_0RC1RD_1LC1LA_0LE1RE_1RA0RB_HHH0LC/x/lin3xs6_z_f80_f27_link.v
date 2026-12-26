(* lin3xs6_z_f80_f27_link: lin3f80_f27_link WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f27_link. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e107_cfold lin3e111_marg lin3e131_foldw lin3e136_foldv lin3e20_zone lin3e331_unit lin3e51_wakef lin3e525_tick lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e718_object lin3e729_slots lin3e93_sweep lin3f10_guard lin3xs6_z_f10_guard lin3f15_lift lin3xs6_z_f15_lift lin3f23_bottom lin3f23_read lin3xs6_z_f23_read lin3f27_link lin3xs6_z_f27_link lin3f79_base.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e20_zone lin3e107_cfold lin3e111_marg lin3e331_unit lin3e525_tick lin3e714_reserve lin3xs6_z_e714_reserve lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e93_sweep.
From L3 Require Import lin3e718_object lin3e107_cfold lin3e93_sweep.
From L3 Require Import lin3e715_saved lin3e93_sweep.
From L3 Require Import lin3e51_wakef lin3e136_foldv lin3e131_foldw lin3e107_cfold lin3f10_guard lin3xs6_z_f10_guard lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From L3 Require Import lin3e714_train lin3xs6_z_e714_train lin3e729_slots lin3e107_cfold lin3f15_lift lin3xs6_z_f15_lift lin3f23_read lin3xs6_z_f23_read lin3e93_sweep.
From L3 Require Import lin3e729_slots lin3e718_object lin3f15_lift lin3xs6_z_f15_lift lin3f23_read lin3xs6_z_f23_read lin3f23_bottom lin3e93_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link.
From L3 Require lin3xs6_rel.
From L3 Require Import lin3f80_f27_link.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper p4 BQ.
Local Open Scope nat_scope.
Local Opaque p4 BQ.
Lemma bottom_zero mg P fr G q s :
 rOK mg -> 128<=P -> taggedGap (Pnx P) G -> Z.to_nat (mg-536870912)+(Pnx P+35)<=q -> S q<=limit (Pnx P) ->
 frontAt mg P fr q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\ (p4 (Pnx P)<=Z.of_nat len)%Z /\
  frontAt (mg+1) (Pnx P) (afterGaps fr 1) (q+1-gapAdj fr 1) e /\
  forall T,den (trailRuns [G] T) 0inf=obj (den T 0inf).
Proof.
 intros R0 L Gap Q Lim H.
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ q 3 s R0 (p4_nonneg P) ltac:(lia) H) as H1.
 destruct (gaps_front (mg+1) (Pnx P) fr [G] q s ltac:(unfold rOK in R0;lia) ltac:(unfold Pnx;lia)
   (Forall_cons _ Gap (Forall_nil _)) ltac:(unfold Pnx in Q;lia) ltac:(cbn [length];lia) H1) as (e & E & M).
 do 2 eexists. exists e. split;[exact (lin3f79_base.vtrainC_okL _ _ _ E)|].
 split;[destruct Gap as [[A _] _];cbn [tlenN];lia|]. split;[exact M|].
 intro T. rewrite trailRuns_den,markers. reflexivity.
Qed.
Lemma bottom_word mg P G g q s :
 rOK mg -> rOK (mg+2) -> 128<=P -> bigGap P G -> wordOK P g ->
 Z.to_nat (mg-536870911)+(2*P+39)<=q -> q+2*P+4<=limit (2*P+1) ->
 frontAt mg P FE q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+2) (Pnx P) F1 (q+2*P+6) e /\
  forall T,den (trailRuns [G] (runsB P (Some g) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 L (Gl & Gu & Gr) (Chk & Wl & Wu & Wr) Q Lim H.
 destruct (large_word mg (p4 P) P q s G g R0 R2 (p4_nonneg P) L Q ltac:(lia)
   (conj (Gl q ltac:(lia)) Gu) Gr Chk (conj (Wl (S q+(2*P+3)) ltac:(lia)) Wu) H) as (a & e & Mk & It & End).
 rewrite Wr in End.
 assert (Mk':vitemV s (VW (WM G))=Some a) by exact Mk.
 do 2 eexists. exists e.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.vitemVC_okL _ _ _ Mk') (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split;[replace (q+2*P+6) with (q+(2*P+3)+3) by lia;exact End|].
 intro T. rewrite trailRuns_den,frozen_rear. reflexivity.
Qed.
Lemma bottom_fee mg P fr y q s :
 rOK mg -> 128<=P -> fr<>FV -> feeOK P y -> Z.to_nat (mg-536870912)+(Pnx P+31)<=q+P -> q+P+4<=limit P -> 64<=q ->
 frontAt mg P fr q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+1) (Pnx P) (match fr with FE=>FV | _=>FE end) (q+P+4) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) T)) 0inf=obj (den T 0inf).
Proof.
 intros R0 L J Fee Q Lim Q64 H.
 destruct (bottom_unit mg P fr y q s ltac:(unfold rOK in R0;lia) L J Fee Q64 Lim H) as (e & O & M).
 pose proof (lift_any mg (p4 P) (Pnx P) _ _ (q+P+4) 3 e R0 (p4_nonneg P) ltac:(lia) M) as M1.
 do 2 eexists. exists e. split;[exact (lin3f79_base.full_motionL _ _ _ _ O)|]. split;[exact M1|].
 intro T. rewrite (view_unit [sixGap P] P y T ltac:(lia)). reflexivity.
Qed.
Lemma bottom_pair mg P fr y g q s :
 rOK mg -> rOK (mg+2) -> 128<=P -> fr<>FV -> feeOK P y -> wordOK P g ->
 Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 frontAt mg P fr q s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+2) (Pnx P) F1 (q+3*P+9-(match fr with FE=>1 | _=>0 end)) e /\
  forall T,den (trailRuns [sixGap P] (runsA P (Some y) (runsB P (Some g) T))) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 L J Fee (Chk & Wl & Wu & Wr) Q Lim H.
 assert (R1:rOK (mg+1)) by (unfold rOK in *;lia).
 assert (R2':rOK (mg+1+1)) by (unfold rOK in *;lia).
 destruct (bottom_unit mg P fr y q s ltac:(unfold rOK in R0;lia) L J Fee ltac:(unfold Pnx in Q;lia) ltac:(lia) H) as (e & O & M).
 set (q2:=q+P+4) in *.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L1.
 pose proof (limit_mono (2*P+1) (2*P+4) ltac:(lia)) as L2.
 destruct (upper_room P q2 L ltac:(unfold q2;lia)) as (Rm & Sc & _).
 pose proof (lift_any mg (p4 P) (2*P+4) _ _ q2 3 e R0 (p4_nonneg P) ltac:(unfold q2,Pnx in *;lia) M) as M1.
 set (b:=match fr with FE=>false | _=>true end).
 assert (A1:(lin3xs6_rel.liftR (mg+1) (p4 (Pnx P)) ((if b then q2 else q2-1)+(2*P+3)))).
 { apply lift_cost;[exact R1|]. unfold q2,Pnx in *. destruct b;lia. }
 assert (A2:(BQ ((if b then q2 else q2-1)+(2*P+3))<=Z.of_N (g-bneed (2*P+3))<=64*p4 (Pnx P))%Z).
 { split;[|exact Wu]. apply Wl. unfold q2. destruct b;lia. }
 assert (A3:if b then margin (mg+1) (p4 (2*P+4)) KE 0 q2 3 e else margin (mg+1) (p4 (2*P+4)) KV 0 q2 3 e).
 { unfold b. destruct fr;try congruence;exact M1. }
 destruct (frozen_lift (mg+1) (2*P+4) (p4 (Pnx P)) P b q2 e g R1 R2'
   ltac:(lia) ltac:(lia) ltac:(unfold q2;lia) ltac:(unfold q2;lia) Rm Sc Chk
   (big_price (Pnx P) ltac:(unfold Pnx;lia)) A1 A2 A3) as (a & It & End).
 rewrite Wr in End. replace (mg+1+1)%Z with (mg+2)%Z in End by lia.
 do 2 eexists. exists a.
 split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vitemVC_okL _ _ _ It))|].
 split.
 - unfold frontAt. cbn [fK fH].
   replace (q+3*P+9-(match fr with FE=>1 | _=>0 end)) with ((if b then q2 else q2-1)+(2*P+3)+2)
     by (unfold b,q2;destruct fr;try congruence;lia).
   exact End.
 - intro T. rewrite (view_unit [sixGap P] P y _ ltac:(lia)),frozen_rear. reflexivity.
Qed.
Theorem bottom_link mg P fr v q s :
 rOK mg -> rOK (mg+2) -> 128<=P -> botGuard P fr v -> Z.to_nat (mg-536870912)+(Pnx P+36)<=q -> q+3*P+12<=limit P ->
 frontAt mg P fr q s ->
 exists obj len e q',lin3f79_base.StepOKL s obj len e /\
  frontAt (mg+botMg v) (Pnx P) (botFront fr v) q' e /\ q<=q'<=q+3*P+9 /\
  forall T,den (slotRuns P v T) 0inf=obj (den T 0inf).
Proof.
 intros R0 R2 L G Q Lim H. destruct v as [[[n G0] a] b].
 pose proof (limit_mono P (Pnx P) ltac:(unfold Pnx;lia)) as L1.
 pose proof (limit_mono P (2*P+1) ltac:(lia)) as L2.
 unfold botGuard,botMg,botFront,slotRuns in *. destruct a as [y|],b as [g|];cbn [runsA runsB].
 - destruct G as (J & -> & Fee & W).
   destruct (bottom_pair mg P fr y g q s R0 R2 L J Fee W Q Lim H) as (o & l & e & Run & M & D).
   exists o,l,e. eexists. split;[exact Run|]. split;[exact M|].
   split;[destruct fr;lia|exact D].
 - destruct G as (J & -> & Fee).
   destruct (bottom_fee mg P fr y q s R0 L J Fee ltac:(lia) ltac:(lia) ltac:(unfold Pnx in Q;lia) H)
     as (o & l & e & Run & M & D).
   exists o,l,e. eexists. split;[exact Run|]. split;[exact M|]. split;[lia|exact D].
 - destruct G as (-> & Gb & W).
   destruct (bottom_word mg P G0 g q s R0 R2 L Gb W ltac:(unfold Pnx in Q;lia) ltac:(lia) H)
     as (o & l & e & Run & M & D).
   exists o,l,e. eexists. split;[exact Run|]. split;[exact M|]. split;[lia|exact D].
 - destruct (bottom_zero mg P fr G0 q s R0 L G ltac:(lia) ltac:(lia) H) as (o & l & e & Run & Len & M & D).
   exists o,l,e. eexists. split;[exact Run|]. split;[exact M|].
   split;[pose proof (gapAdj_le fr 1);lia|exact D].
Qed.
