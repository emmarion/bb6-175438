(* lin3xs6_z_f80_f17_row: lin3f80_f17_row WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3f80_f17_row. *)
From BusyCoq Require Individual62.
From L3 Require lin3b2_rle lin3e108_l1 lin3e20_zone lin3e223_place lin3e227_upper lin3e257_measured lin3e331_unit lin3e38_lvl lin3e41_tow lin3e504_hist lin3e525_tick lin3e573_order lin3e594_prefix lin3e659_bound lin3e671_law lin3e675_drop lin3e695_base lin3e695_drop lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_iter lin3e716_rear lin3e717_lean lin3e717_paid lin3e718_object lin3e718_paid lin3e719_rewind lin3e93_sweep lin3e9_unit lin3f17_item lin3xs6_z_f17_item lin3f17_row lin3xs6_z_f17_row lin3f79_base.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3b2_rle lin3e9_unit lin3e20_zone lin3e38_lvl lin3e41_tow lin3e108_l1 lin3e223_place lin3e227_upper lin3e257_measured lin3e331_unit lin3e504_hist lin3e525_tick lin3e573_order lin3e659_bound lin3e671_law lin3e675_drop lin3e714_train lin3xs6_z_e714_train lin3e715_saved lin3e716_rear lin3e717_paid lin3e717_lean lin3e93_sweep.
Import ListNotations.
From L3 Require Import lin3e718_object lin3e594_prefix lin3e716_iter lin3e695_drop lin3e695_base lin3e718_paid lin3e93_sweep.
From L3 Require Import lin3e717_lean lin3e718_object lin3e718_paid lin3e719_rewind lin3f17_item lin3xs6_z_f17_item lin3e93_sweep.
From L3 Require Import lin3f17_row lin3xs6_z_f17_row.
From L3 Require Import lin3f80_f17_row.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate valueAt wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate valueAt wideMarker.
Lemma strip_paid_c mg f k u m q s :
 let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r u in let P:=upperP k in
 (1<=mg)%Z -> 7<=k -> rootDate k<=u -> 0<h -> h<m -> validMarks k u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 (tollL P<=valueAt d r u h)%Z ->
 rowAt mg P f q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P false (q+P+3+(m-h)+(if f then 1 else 0)) 3 e /\
  forall B,den (paidRear d r u h (remainderAt d r u m h B)) 0inf=obj (den B 0inf).
Proof.
 intros d r h P R K U H J G Q V Pay A.
 assert (L:128<=P) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F;change (976<=P) in F;lia).
 set (hs:=skipn h (passGaps d r u m)).
 destruct (remaining_marks k u m h G) as [Len T]. fold d r hs in Len,T.
 pose proof (paid_end k u (q+P+1) K U H ltac:(fold P;lia) Pay) as E.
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
Lemma strip_lean_c mg f k u q s p gs :
 let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r u in let P:=upperP k in
 let x:=valueAt d r u h in
 (1<=mg)%Z -> 7<=k -> rootDate k<=u -> 0<length gs -> Forall (taggedGap P) gs ->
 64<=q -> q+P+5+length gs<=limit P ->
 (AP P<x<tollL P)%Z -> dropAt d x p ->
 rowAt mg P f q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P false (q+P+4+length gs+(if f then 1 else 0)) 3 e /\
  forall B,den (leanRear d r u h p (trailRuns gs B)) 0inf=obj (den B 0inf).
Proof.
 intros d r h P x R K U J T Q V E D A.
 assert (L:128<=P) by (pose proof (proj1 (regPL k 1 ltac:(lia))) as F;change (976<=P) in F;lia).
 set (j:=P-p-1).
 assert (F:1<=p<P) by exact (proj1 D).
 pose proof (lean_middle k u (S (S q+j)) p K U ltac:(fold P;unfold j;lia) (proj2 E) D) as G.
 destruct (lean_end_bounds k u (q+P+2) K U ltac:(fold P;lia) E) as [Z0 Out].
 set (t:=Z.to_N (3*(tollL P-x)+14)).
 assert (Z1:(Z.of_N (t-2)%N<=64*p4 P)%Z).
 { unfold t. fold d r h P x in Z0. lia. }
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
Theorem strip_turn_c mg f k u m q s :
 let d:=lowD k 3 in let r:=due k 0 in let h:=wideMarker d r u in let P:=upperP k in
 (1<=mg)%Z -> 7<=k -> rootDate k<=u -> 0<h -> h+2<=m ->
 canKeep d r u m -> validMarks k u m ->
 64<=q -> q+P+4+(m-h)<=limit P ->
 rowAt mg P f q 3 s ->
 exists obj len e,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P false (q+P+3+(m-h)+(if f then 1 else 0)) 3 e /\
  forall B,den (putRear d r u m B) 0inf=obj (den B 0inf).
Proof.
 intros d r h P R K U H J (_ & _ & F & X & _) G Q V A.
 destruct (Z.leb (tollL (dP d)) (valueAt d r u h)) eqn:Cost.
 - pose proof Cost as Cost2. apply Z.leb_le in Cost2.
   destruct (strip_paid_c mg f k u m q s R K U H ltac:(fold d r h;lia) G Q V Cost2 A)
     as (obj & len & e & Run & M & I).
   exists obj,len,e. split;[exact Run|]. split;[exact M|].
   intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
 - pose proof Cost as Cost2. apply Z.leb_gt in Cost2.
   set (gs:=skipn (S h) (passGaps d r u m)).
   destruct (remaining_marks k u m (S h) G) as [Len T]. fold d r gs in Len,T.
   pose proof (proj2 (aligned_drop d _ (root_lined k K) X (conj F Cost2))) as D.
   destruct (strip_lean_c mg f k u q s (fall d (valueAt d r u h)) gs R K U ltac:(lia) T Q
     ltac:(fold h P;lia) (conj F Cost2) D A) as (obj & len & e & Run & M & I).
   exists obj,len,e. split;[exact Run|]. split.
   + replace (q+P+3+(m-h)) with (q+P+4+length gs) by lia. exact M.
   + intro B. unfold putRear. fold h. rewrite Cost. exact (I B).
Qed.
Theorem rewind_c mg k u m t :
 let d:=lowD k 3 in let r:=due k 0 in let P:=upperP k in
 (1<=mg)%Z -> 7<=k -> rootDate k<=u -> sweepable k u m t ->
 forall (f:bool) w s,64<=w -> w+t*(P+3)+m+1+(if f then 1 else 0)<=limit P+savedCount d r u m t ->
 rowAt mg P f w 3 s ->
 exists obj len e y,lin3f79_base.StepOKL s obj len e /\
  rowAt mg P (match t with 0=>f | S _=>false end) y 3 e /\
  y+savedCount d r u m t=w+t*(P+3)+m+(match t with 0=>0 | S _=>if f then 1 else 0 end) /\
  forall B,den (rearAfter d r u m t B) 0inf=obj (den B 0inf).
Proof.
 intros d r P R K U. induction t as [|t IH];intros Can f w s Q L A.
 - pose proof (lin3f79_base.vtrainC_okL [] s s eq_refl) as Run0.
   do 2 eexists. exists s,w. split;[exact Run0|]. split;[exact A|].
   split;[cbn [Nat.mul savedCount];lia|]. intro B. reflexivity.
 - destruct (Can t (Nat.lt_succ_diag_r _)) as (H & J & Step & G).
   fold d r in H,J,Step,G.
   set (z:=savedCount d r u m t) in *. set (h:=wideMarker d r (u+t)) in *.
   assert (Z:z<=m).
   { unfold z. clear -Can. induction t as [|t IH0];[exact (le_n _)|].
     pose proof (proj1 (proj2 (Can t ltac:(lia)))) as V. fold d r in V.
     specialize (IH0 (fun a X=>Can a ltac:(lia))). cbn [savedCount]. lia. }
   cbn [savedCount] in L. fold h in L.
   rewrite Nat.mul_succ_l in L |- *.
   destruct (strip_turn_c mg f k (u+t) z w s R K ltac:(lia)
     H J Step G Q ltac:(fold d r h P;destruct f;lia) A) as (o1 & l1 & v & Run & D & I1).
   fold d r h P in D,I1.
   destruct (IH (fun a X=>Can a ltac:(lia)) false (w+P+3+(z-h)+(if f then 1 else 0)) v
      ltac:(lia) ltac:(fold z;destruct f;lia) D)
      as (o2 & l2 & e & y & Path & Rw & Y & I2).
   exists (fun x=>o1 (o2 x)),(l1+l2),e,y.
   split;[exact (lin3f79_base.StepOKL_trans _ _ _ _ _ _ _ Run Path)|].
   split;[destruct t;exact Rw|].
   split.
   + cbn [savedCount]. fold h. fold z in Y. destruct t,f;lia.
   + intro B. cbn [rearAfter]. fold d r z. rewrite I1,I2. reflexivity.
Qed.
