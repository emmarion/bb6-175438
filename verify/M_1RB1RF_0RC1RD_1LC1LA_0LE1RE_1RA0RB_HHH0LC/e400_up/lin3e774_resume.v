From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e227_upper lin3e230_cost lin3e323_base lin3e41_tow lin3e525_tick lin3e551_read lin3e558_quiet lin3e570_row lin3e594_prefix lin3e659_bound lin3e664_prefix lin3e666_tail lin3e672_lean lin3e674_clock lin3e695_edge lin3e716_iter lin3e716_rear lin3e729_row lin3e732_parent lin3e766_growth lin3e768_pass lin3e769_ready lin3e771_resume lin3e774_inside lin3e774_pass lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e323_base lin3e525_tick lin3e570_row lin3e594_prefix lin3e659_bound lin3e664_prefix lin3e666_tail lin3e672_lean lin3e674_clock lin3e716_rear.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e230_cost lin3e551_read lin3e695_edge lin3e729_row lin3e716_iter lin3e732_parent.
Import ListNotations.
From L3 Require Import lin3e558_quiet.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque tollL lin3e9_unit.KR lin3e573_order.valueAt passGaps rowIn lin3e9_unit.AP.
From L3 Require Import lin3e766_growth.
Local Open Scope nat_scope.
Local Opaque rowPrice.
From L3 Require Import lin3e768_pass.
Local Open Scope nat_scope.
Local Opaque backGap placed further.
From L3 Require Import lin3e769_ready lin3e774_inside lin3e771_resume lin3e774_pass.
Local Open Scope nat_scope.
Theorem train_pair A d r i u m z R c j g gf U :
 let P:=dP d in let T:=runsZ (Pnx P) (tl z) R in let x:=rowPrice d r u in
 flexible P A -> walkingVisits P (rowIn d r) m A ->
 u<m -> readyRow d r i u m -> (dM d<x<tollL P)%Z ->
 trainPrice d x -> slotReady P x g -> (0<=thirdGap P gf)%Z ->
 tl z=[] -> walks (Pnx P) (further P x g gf) [] R [] U ->
 A R u z c -> present d r u z -> visible z=(j,sixGap P,Some g,Some gf) ->
 exists dst,c -[tm]->* dst /\ A (afterExtra d r u m g U) m [] dst.
Proof.
 intros P T x Flex Walk Lt Ready Price Band Check Room Empty Child Start Pres View.
 destruct (Ready Lt) as (V & L & Rap & Long & Line & Dig).
 pose proof (proj2 Pres) as Stock. unfold stocked in Stock. rewrite View in Stock.
 assert (W:(4100<=g)%N) by exact (proj2 Stock).
 pose proof (clock_keep d r u z R Pres) as Old. rewrite View in Old. fold P T in Old.
 assert (EqT:T=R) by (unfold T;now rewrite Empty).
 rewrite <-EqT in Child.
 pose proof (train_parent d r u z g gf T [] U V Long Dig Pres Band W Check Room Child) as Act.
 assert (Eq:runsZ P z R=runsZ P [(passGaps d r u (u/2)++[sixGap P],Some g,Some gf)] T).
 { unfold P at 1. rewrite (proj2 Old). cbn [runsZ]. rewrite split_trail. reflexivity. }
 destruct (Walk _ _ _ _ _ _ Lt (Flex _ _ _ _ _ _ Start Eq) Act) as (mid & Path & Next).
 pose proof (restart_visits d r i u V L Rap Long Dig (proj1 Price)) as Later.
 set (w:=backGap P x g).
 assert (Keep:kept d r (S u) (u/2) U
   ((passGaps d r (S u) (u/2)++[w],None,None)::[]) (runsZ P (([w],None,None)::[]) U)).
 { split.
   - destruct (lin3e664_prefix.usable d r u V) as (M & Good & _).
     destruct (lt_dec (wideMarker d r u) (u/2)) as [J|J].
     + pose proof (proj1 (first_iff d r u V Rap) (or_introl J)) as B.
       change (tollL P<=x)%Z in B. lia.
     + replace (u/2) with (wideMarker d r u) by lia. exact Good.
   - cbn [runsZ]. rewrite split_trail. reflexivity. }
 destruct (run_kept A d r (S u) (u/2) U _ mid _ m (m-S u)
    Flex Walk V Rap Line Later Next Keep ltac:(lia)) as (Z0 & post & dst & Run & End & I).
 replace (S u+(m-S u)) with m in End,I by lia.
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exact (Flex _ _ _ _ _ [] End (proj2 I)).
Qed.
