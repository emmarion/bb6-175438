From BusyCoq Require Individual62 TM.
From L3 Require lin3e20_zone lin3e227_upper lin3e257_budget lin3e323_base lin3e41_tow lin3e551_read lin3e570_row lin3e594_prefix lin3e647_price lin3e666_tail lin3e674_clock lin3e695_edge lin3e716_iter lin3e729_row lin3e729_slots lin3e732_parent lin3e766_growth lin3e766_turn lin3r_rules.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e323_base lin3e570_row lin3e594_prefix lin3e666_tail lin3e674_clock.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e551_read lin3e257_budget lin3e647_price lin3e695_edge lin3e729_slots lin3e729_row lin3e716_iter lin3e732_parent.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque tollL lin3e9_unit.KR lin3e573_order.valueAt passGaps rowIn lin3e9_unit.AP.
From L3 Require Import lin3e766_growth.
Local Open Scope nat_scope.
Local Opaque rowPrice.
From L3 Require Import lin3e766_turn.
Local Open Scope nat_scope.
Definition retryTest d r (_ m u:nat) :=
 u<m -> u mod 2=1 \/ (tollL (dP d)<=rowPrice d r u)%Z.
Definition afterPasses d r u h m B :=
 trailRuns (passGaps d r m (savedCount d r u h (m-u)))
   (rearAfter d r u h (m-u) B).
Definition returnedRuns d r u m (v:fields) T :=
 let P:=dP d in let x:=rowPrice d r u in
 let normal:=afterPasses d r u (u/2) m (slotRuns P v T) in
 if andb (u <? m) (x <? tollL P)%Z then
   let '(_,G,_,b):=v in
   afterPasses d r (S u) (u/2) m (spareRear d x G (runsB P b T))
 else normal.
Definition clearA u (v:fields) :=
 u mod 2=1 -> exists j G b,v=(j,G,None,b).
Lemma apply_spare A d r i u m z R c j G b :
 let P:=dP d in let T:=runsZ (Pnx P) (tl z) R in
 flexible P A -> walkingVisits P (rowIn d r) m A ->
 u<m -> readyRow d r i u m -> (dM d<rowPrice d r u<tollL P)%Z ->
 A R u z c -> present d r u z -> visible z=(j,G,None,b) ->
 exists dst,c -[tm]->* dst /\
 A (afterPasses d r (S u) (u/2) m (spareRear d (rowPrice d r u) G (runsB P b T))) m [] dst.
Proof.
 intros P T Flex Walk U Ready Price Start Pres View.
 destruct (Ready U) as (V & L & Rap & Long & Line & Dig).
 destruct (spare_room _ _ _ _ _ _ _ V Pres View) as [Min Room].
 pose proof (clock_keep d r u z R Pres) as Old. rewrite View in Old. fold P T in Old.
 set (Y:=runsB P b T).
 destruct (spare_turn d r u G Y V Rap Long Line Dig (proj1 Old) Min Room Price)
    as (w & tail & Act & Kept).
 assert (Eq:runsZ P z R=runsZ P [(passGaps d r u (u/2)++[G],None,None)] Y).
 { unfold P at 1. rewrite (proj2 Old). cbn [runsZ runsA runsB]. rewrite split_trail. reflexivity. }
 destruct (Walk _ _ _ _ _ _ U (Flex _ _ _ _ _ _ Start Eq) Act) as (mid & Path & Next).
 pose proof (restart_visits d r i u V L Rap Long Dig (proj1 Price)) as Later.
 destruct (run_kept A d r (S u) (u/2) tail w mid _ m (m-S u)
    Flex Walk V Rap Line Later Next Kept ltac:(lia)) as (Z0 & post & dst & Run & End & I).
 replace (S u+(m-S u)) with m in End,I by lia.
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exact (Flex _ _ _ _ _ [] End (proj2 I)).
Qed.
Theorem roll_retry A d r i u m z R c :
 let P:=dP d in let T:=runsZ (Pnx P) (tl z) R in
 flexible P A -> walkingVisits P (rowIn d r) m A ->
 priceStop d r m u -> readyRow d r i u m -> retryTest d r i m u ->
 A R u z c -> present d r u z -> clearA u (visible z) ->
 exists dst,c -[tm]->* dst /\ A (returnedRuns d r u m (visible z) T) m [] dst.
Proof.
 intros P T Flex Walk Stop Ready Pay Start Pres Clear.
 destruct Stop as (U & Loss & _). unfold returnedRuns. fold P.
 pose proof (clock_keep d r u z R Pres) as Keep. fold P T in Keep.
 destruct (Nat.ltb_spec u m) as [J|J];cbn [andb].
 - destruct (Z.ltb_spec (rowPrice d r u) (tollL P)) as [Short|Enough].
   + specialize (Pay J). fold P in Pay.
     destruct (Clear ltac:(lia)) as (j & G & b & View). rewrite View.
     exact (apply_spare A d r i u m z R c j G b Flex Walk J Ready ltac:(fold P;lia) Start Pres View).
   + destruct (Ready J) as (V & L & Rap & Long & Line & Dig).
     pose proof (proj2 (first_iff d r u V Rap) Enough) as Fit.
     pose proof (keep_later d r u (u/2) i V L Rap Long
       ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)
       Fit (forced_fit _ _ _ Rap Fit) Dig) as Next.
     destruct (run_kept A d r u (u/2) R z c _ m (m-u) Flex Walk V Rap Line Next Start Keep ltac:(lia))
       as (Y & post & dst & Run & End & I).
     replace (u+(m-u)) with m in End,I by lia.
     exists dst. exact (conj Run (Flex _ _ _ _ _ [] End (proj2 I))).
 - assert (u=m) by lia. subst m. unfold afterPasses. rewrite Nat.sub_diag.
   exists c. split;[apply evstep_refl|]. exact (Flex _ _ _ _ _ [] Start (proj2 Keep)).
Qed.
