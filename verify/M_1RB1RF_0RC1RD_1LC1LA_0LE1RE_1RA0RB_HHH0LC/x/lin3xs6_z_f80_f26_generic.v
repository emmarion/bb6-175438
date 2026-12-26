(* lin3xs6_z_f80_f26_generic: lin3f80_f26_generic WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f26_generic. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e0_fastphi lin3e108_l1 lin3e111_marg lin3e20_zone lin3e227_upper lin3e331_unit lin3e41_tow lin3e525_tick lin3e573_order lin3e594_prefix lin3e657_gap lin3e659_bound lin3e675_drop lin3e695_drop lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e716_rear lin3e717_paid lin3e718_object lin3e725_tag lin3e93_sweep lin3e9_unit lin3f17_item lin3xs6_z_f17_item lin3f17_row lin3xs6_z_f17_row lin3f79_base.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e0_fastphi lin3e9_unit lin3e20_zone lin3e41_tow lin3e108_l1 lin3e111_marg lin3e227_upper lin3e331_unit lin3e525_tick lin3e573_order lin3e657_gap lin3e659_bound lin3e675_drop lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_rear lin3e717_paid lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e594_prefix lin3e716_iter lin3e695_drop lin3e725_tag lin3e93_sweep.
From L3 Require Import lin3f17_item lin3xs6_z_f17_item lin3f17_row lin3xs6_z_f17_row lin3e93_sweep.
From L3 Require Import lin3e93_sweep.
From L3 Require Import lin3f80_f26_generic.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate valueAt wideMarker lin3e653_start.horizonX lin3e554_source.initialUpper.
Local Open Scope nat_scope.
Section Row.
Variables (d:ldat) (r:Z) (u0:nat).
Hypothesis Hreg:128<=dP d.
Hypothesis Hlined:linedUp d.
Hypothesis Hpaid:forall u y,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 u0<=u -> 0<h -> y<=limit P -> (tollL P<=x)%Z -> endBounds P y (Z.to_N (x-tollL P)).
Hypothesis Hmid:forall u y K,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 u0<=u -> y<=limit P -> (x<tollL P)%Z -> dropAt d x K -> (BQ y<=Z.of_N (6*LpF K))%Z.
Hypothesis Hend:forall u y,
 let h:=wideMarker d r u in let P:=dP d in let x:=valueAt d r u h in
 let D:=(tollL P-x)%Z in let g:=(Z.of_N (gapAt d r u h)-4*D-12)%Z in
 u0<=u -> y<=limit P -> (AP P<x<tollL P)%Z ->
 (0<=3*D+12<=64*p4 P)%Z /\ endBounds P y (Z.to_N g).
Definition row_guards u m t :=
 forall a,a<t ->
 let v:=u+a in let z:=savedCount d r u m a in let h:=wideMarker d r v in
 0<h /\ h+2<=z /\ canKeep d r v z /\ pricesFit d r v z.
Lemma row_remaining u m j :
 let gs:=skipn j (passGaps d r u m) in
 pricesFit d r u m -> length gs=m-j /\ Forall (taggedGap (dP d)) gs.
Proof.
 intros gs [L G]. split;[unfold gs;now rewrite length_skipn,L|].
 rewrite <-(firstn_skipn j _) in G. apply Forall_app in G. exact (proj2 G).
Qed.
Lemma row_paid_c mg f u m q s :
 let h:=wideMarker d r u in let P:=dP d in
 (1<=mg)%Z -> u0<=u -> 0<h -> h<m -> pricesFit d r u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 (tollL P<=valueAt d r u h)%Z ->
 rowAt mg P f q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P false (q+P+3+(m-h)+(if f then 1 else 0)) 3 e /\
  forall B,den (paidRear d r u h (remainderAt d r u m h B)) 0inf=obj (den B 0inf).
Proof.
 intros h P R U H J G Q V Pay A.
 assert (L:128<=P) by exact Hreg.
 set (hs:=skipn h (passGaps d r u m)).
 destruct (row_remaining u m h G) as [Len T]. fold hs in Len,T.
 pose proof (Hpaid u (q+P+1) U H ltac:(fold P;lia) Pay) as E.
 destruct (lin3xs6_z_f17_item.paid_train mg _ _ R (rowK_ok f) P q s L Q ltac:(lia) A) as (a & Tr & Va).
 destruct (row_unit mg P f s a _ _ hs (q+P+1) R L ltac:(lia) ltac:(lia) ltac:(lia) T E Tr Va)
   as (v & e & O & X & M).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vtrainC_okL _ _ _ X)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+3+(m-h)+(if f then 1 else 0)) with (q+P+1+3+length hs-(if f then 0 else 1))
     by (destruct f;lia). exact M.
 - intro B. unfold paidRear,remainderAt. fold P hs.
   rewrite (view_unit [sixGap P] P _ (trailRuns hs B) ltac:(lia)),trailRuns_den,markers. reflexivity.
Qed.
Lemma row_lean_c mg f u q s p gs :
 let h:=wideMarker d r u in let P:=dP d in
 let x:=valueAt d r u h in
 (1<=mg)%Z -> u0<=u -> 0<length gs -> Forall (taggedGap P) gs ->
 64<=q -> q+P+5+length gs<=limit P ->
 (AP P<x<tollL P)%Z -> dropAt d x p ->
 rowAt mg P f q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P false (q+P+4+length gs+(if f then 1 else 0)) 3 e /\
  forall B,den (leanRear d r u h p (trailRuns gs B)) 0inf=obj (den B 0inf).
Proof.
 intros h P x R U J T Q V E D A.
 assert (L:128<=P) by exact Hreg.
 set (j:=P-p-1).
 assert (F:1<=p<P) by exact (proj1 D).
 pose proof (Hmid u (S (S q+j)) p U ltac:(fold P;unfold j;lia) (proj2 E) D) as G.
 destruct (Hend u (q+P+2) U ltac:(fold P;lia) E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(Z.of_N (t-2)%N<=64*p4 P)%Z).
 { unfold t. fold h P x in Z0. lia. }
 assert (Z4:(4<=Z.of_N (t-2)%N)%Z) by (unfold t;lia).
 destruct (lin3xs6_z_f17_item.lean_train mg _ _ R (rowK_ok f) P p q s t L F Q ltac:(lia) A Z4 Z1 G)
   as (a & Tr & Va).
 fold j in Tr.
 destruct (row_unit mg P f s a _ _ gs (q+P+2) R L ltac:(lia) ltac:(lia) J T Out Tr Va)
   as (v & e & O & X & M).
 pose proof (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ (lin3f79_base.full_motionL _ _ _ _ O) (lin3f79_base.vtrainC_okL _ _ _ X)) as Run.
 do 2 eexists. exists e. split;[exact Run|]. split.
 - replace (q+P+4+length gs+(if f then 1 else 0)) with (q+P+2+3+length gs-(if f then 0 else 1))
     by (destruct f;lia). exact M.
 - intro B.
   match type of Out with endBounds _ _ ?g =>
     change (leanRear d r u h p (trailRuns gs B)) with
       (trailRuns (sixGap P::leanGs p j t) (runsA p (Some g) (trailRuns gs B))) end.
   rewrite (view_unit (sixGap P::leanGs p j t) p _ (trailRuns gs B) ltac:(lia)),trailRuns_den,markers.
   reflexivity.
Qed.
Theorem row_turn_c mg f u m q s :
 let h:=wideMarker d r u in let P:=dP d in
 (1<=mg)%Z -> u0<=u -> 0<h -> h+2<=m ->
 canKeep d r u m -> pricesFit d r u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 rowAt mg P f q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P false (q+P+3+(m-h)+(if f then 1 else 0)) 3 e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros h P R U H J (_ & _ & F & X & _) G Q V A.
 destruct (Z.leb (tollL (dP d)) (valueAt d r u h)) eqn:Cost.
 - pose proof Cost as Cost2. apply Z.leb_le in Cost2.
   destruct (row_paid_c mg f u m q s R U H ltac:(fold h;lia) G Q V Cost2 A)
     as (obj & len & e & Run & M & I).
   exists obj,len,e. split;[exact Run|]. split;[exact M|].
   intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
 - pose proof Cost as Cost2. apply Z.leb_gt in Cost2.
   set (gs:=skipn (S h) (passGaps d r u m)).
   destruct (row_remaining u m (S h) G) as [Len T]. fold gs in Len,T.
   pose proof (proj2 (aligned_drop d _ (Hlined) X (conj F Cost2))) as D.
   destruct (row_lean_c mg f u q s (fall d (valueAt d r u h)) gs R U ltac:(lia) T Q
     ltac:(fold h P;lia) (conj F Cost2) D A) as (obj & len & e & Run & M & I).
   exists obj,len,e. split;[exact Run|]. split.
   + replace (q+P+3+(m-h)) with (q+P+4+length gs) by lia. exact M.
   + intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
Qed.
Theorem row_rewind_c mg u m t :
 let P:=dP d in
 (1<=mg)%Z -> u0<=u -> row_guards u m t ->
 forall (f:bool) w s,64<=w -> w+t*(P+3)+m+1+(if f then 1 else 0)<=limit P+savedCount d r u m t ->
 rowAt mg P f w 3 s ->
 exists obj len e y,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P (match t with 0=>f | S _=>false end) y 3 e /\
  y+savedCount d r u m t=w+t*(P+3)+m+(match t with 0=>0 | S _=>if f then 1 else 0 end) /\
  forall B,den (rearAfter d r u m t B) 0inf=obj (den B 0inf).
Proof.
 intros P R U. induction t as [|t IH];intros Can f w s Q L A.
 - pose proof (lin3f79_base.vtrainC_okL [] s s eq_refl) as Run0.
   do 2 eexists. exists s,w. split;[exact Run0|]. split;[exact A|].
   split;[cbn [Nat.mul savedCount];lia|]. intro B. reflexivity.
 - destruct (Can t (Nat.lt_succ_diag_r _)) as (H & J & Step & G).
     set (z:=savedCount d r u m t) in *. set (h:=wideMarker d r (u+t)) in *.
   assert (Z:z<=m).
   { unfold z. clear -Can. induction t as [|t IH0];[exact (le_n _)|].
     pose proof (proj1 (proj2 (Can t ltac:(lia)))) as V.
     specialize (IH0 (fun a X=>Can a ltac:(lia))). cbn [savedCount]. lia. }
   cbn [savedCount] in L. fold h in L.
   rewrite Nat.mul_succ_l in L |- *.
   destruct (row_turn_c mg f (u+t) z w s R ltac:(lia)
     H J Step G Q ltac:(fold h P;destruct f;lia) A) as (o1 & l1 & v & Run & D & I1).
   fold h P in D,I1.
   destruct (IH (fun a X=>Can a ltac:(lia)) false (w+P+3+(z-h)+(if f then 1 else 0)) v
      ltac:(lia) ltac:(fold z;destruct f;lia) D)
      as (o2 & l2 & e & y & Path & Rw & Y & I2).
   exists (fun x=>o1 (o2 x)),(l1+l2),e,y.
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|].
   split;[destruct t;exact Rw|].
   split.
   + cbn [savedCount]. fold h. fold z in Y. destruct t,f;lia.
   + intro B. cbn [rearAfter]. fold z. rewrite I1,I2. reflexivity.
Qed.
End Row.
