From BusyCoq Require Individual62 TM.
From L3 Require lin3e766_view lin3e565_seed lin3e565_tail lin3e766_lean lin3xe3_num lin3xt2_walk lin3exi_walk lin3e20_zone lin3e227_upper lin3e257_budget lin3e323_base lin3e41_tow lin3e551_read lin3e570_row lin3e594_prefix lin3e647_price lin3e666_tail lin3e674_clock lin3e695_edge lin3e716_iter lin3e729_row lin3e729_slots lin3e766_growth lin3e766_turn lin3e766_roll lin3r_rules lin3e767_fund lin3e768_prior.
From Coq Require Import List Arith Lia NArith ZArith.
From L3 Require Import lin3e41_tow lin3e108_end lin3e318_three lin3e323_base lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound lin3e664_prefix lin3e672_lean lin3e695_drop lin3e695_turn lin3e716_rear lin3e665_align lin3e666_tail lin3e674_clock.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e34_tr lin3e732_parent.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e227_upper lin3e551_read lin3e9_unit lin3e567_order lin3e672_budget lin3e695_edge lin3e257_budget lin3e647_price lin3e729_slots lin3e729_row lin3e729_caller lin3e716_iter.
Import ListNotations.
From L3 Require Import lin3e558_quiet lin3e594_pass lin3e664_solid lin3e766_place lin3e766_growth lin3e766_turn lin3e766_roll.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xv4_visit (stage lin3xv4, CLASS A): A ROW VISITED AT A PRICE BETWEEN AP (8 X) AND THE TOLL (10.67 X), ANY ROW, ANY DATE.  No level and no base definition in any statement.
   At its date u the row asks a price x with AP < x < toll at its half marker u/2 : the climber leans there.  The bare gap of the slot becomes: the six gaps P .. K+1, the gap 3(toll-x)+12, a train of size
   K+1 and the rest; the fee and the word behind it are untouched, and so are the rows above.  K is the drop scale of x.
   leanSlot d x v T   : the slot v=(j,G,a,b) after the visit, over the runs T of the rows above
   leanRow d r u m T  : the row at its last date m (first later date S u, saved gaps in front, one paid unit per date)
   lean_room          : what the bare gap G must hold: KR+toll (a big gap: odd dates) or, for a six gap (even dates), no overrun
   lean_turn          : the visit of the date u (lin3xt2_walk.slot_leanG or lin3exi_walk.slot_leanU: one of the two rooms)
   lean_visit         : from the date u to the last date m, in any clock A *)
Local Opaque rowPrice.
Definition leanSlot (d:ldat) (x:Z) (v:fields) (T:list run) : list run := let P:=dP d in let '(_,G,a,b):=v in
 trailRuns [sixGap P] (lin3xt2_walk.leanRearG P x G (fall d x) a b T).
Definition leanRow d r u m T : list run := afterPasses d r (S u) (u/2) m (leanSlot d (rowPrice d r u) (returnFields d r u) T).
Definition lean_room P (x:Z) (G:N) : Prop := (4096<=G)%N /\ (KR P+tollL P<=Z.of_N G)%Z \/ G=sixGap P /\ 976<=P /\ (lin3xe3_num.overrun P x<=0)%Z.
(* at an odd date this is the rear of lin3e766_turn (level 221's row on the line) *)
Lemma spare_is_lean d x j G b T : (AP (dP d)<x)%Z -> spareRear d x G (runsB (dP d) b T)=leanSlot d x (j,G,None,b) T.
Proof. intro A. unfold spareRear,leanSlot. cbv zeta. rewrite (proj2 (Z.leb_gt _ _) A). reflexivity. Qed.
Local Transparent valueAt.
Theorem lean_turn d r u j G a b T :
 let P:=dP d in let h:=u/2 in let x:=valueAt d r u h in
 viable d r -> rapid d -> durable d r u -> linedUp d -> markedFrom d r u -> intact d r u h -> lean_room P x G -> (AP P<x<tollL P)%Z ->
 exists w Y,walks P (rowIn d r u) [(passGaps d r u h++[G],a,b)] T w Y /\ kept d r (S u) h Y w (leanSlot d x (j,G,a,b) T).
Proof.
 intros P h x V A Long Line Dig Old Room E.
 assert (U:h<=u) by (unfold h;pose proof (Nat.Div0.mul_div_le u 2);lia).
 destruct (lin3e664_prefix.usable d r u V) as (M & Next & Bounds).
 assert (Eq:wideMarker d r u=h).
 { destruct (lt_dec (wideMarker d r u) h) as [J|J];[|unfold h in *;lia].
   pose proof (proj1 (first_iff d r u V A) (or_introl J)) as W. change (tollL P<=x)%Z in W. lia. }
 rewrite Eq in Next,Bounds.
 assert (Paid:paidSteps d r u h).
 { intros i J. split.
   - exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (proj1 (Bounds i J))).
   - exact (Long u i (le_n _) (Nat.lt_le_incl _ _ J) (Bounds i J)). }
 pose proof (proj2 (aligned_drop d x Line (Dig u h (le_n _) (le_n _)) E)) as Drop.
 exists (afterLean d r u h),(lin3xt2_walk.leanRearG P x G (fall d x) a b T). split.
 - destruct Room as [(Mn & Rm)|(-> & Big & Ov)].
   + exact (lin3xt2_walk.slot_leanG d r u h (fall d x) G a b T V Mn Rm U Old Paid E Drop).
   + exact (lin3exi_walk.slot_leanU d r u h (fall d x) a b T V Big U Old Paid E Ov Drop).
 - split;[exact Next|]. unfold afterLean. cbn [runsZ runsA runsB]. rewrite split_trail. reflexivity.
Qed.
Theorem lean_visit A d r i u m R z c :
 let P:=dP d in let x:=rowPrice d r u in
 flexible P A -> walkingVisits P (rowIn d r) m A -> u<m -> readyRow d r i u m ->
 (dM d<x)%Z -> (AP P<x<tollL P)%Z -> (u mod 2=0 -> 976<=P /\ (lin3xe3_num.overrun P x<=0)%Z) -> 9<=u ->
 A R u z c -> returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (leanRow d r u m R) m [] dst.
Proof.
 intros P x Flex Walk U Ready Lo Price Ev U9 Start (Pres & View & Tail).
 destruct (Ready U) as (V & L & Rap & Long & Line & Dig).
 pose proof (clock_keep d r u z R Pres) as Old. rewrite View,Tail in Old. fold P in Old. change (runsZ (Pnx P) [] R) with R in Old.
 unfold leanRow. fold x. destruct (returnFields d r u) as [[[j G] a] b] eqn:F.
 assert (Room:lean_room P x G).
 { destruct (Nat.eq_dec (u mod 2) 0) as [E|O].
   - right. destruct (Ev E) as (Big & Ov). split;[|exact (conj Big Ov)].
     destruct (lin3e565_tail.third_tail u U9) as (T1 & T2).
     assert (Pu:u=S (lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)) \/ u=lin3e565_seed.thirdDate (lin3e565_tail.thirdLength u)+3).
     { pose proof (Nat.div_mod_eq u 2) as Du. unfold lin3e565_seed.thirdDate in *. lia. }
     destruct Pu as [Pu|Pu];[rewrite (lin3e767_fund.phase_one d r u Pu) in F|rewrite (lin3e768_prior.phase_three d r u Pu) in F];inversion F;reflexivity.
   - left. assert (O1:u mod 2=1) by (pose proof (Nat.mod_upper_bound u 2 ltac:(lia));lia).
     destruct (lin3e766_view.odd_base d r u U9 O1) as (j1 & G1 & b1 & E1). rewrite F in E1. inversion E1;subst.
     destruct (spare_room _ _ _ _ _ _ _ V Pres View) as [Mn Rm]. fold P in Rm. split;[exact Mn|lia]. }
 destruct (lean_turn d r u j G a b R V Rap Long Line Dig (proj1 Old) Room Price) as (w & tail & Act & Kept).
 assert (Eq:runsZ P z R=runsZ P [(passGaps d r u (u/2)++[G],a,b)] R).
 { unfold P at 1. rewrite (proj2 Old). cbn [lin3e729_slots.slotRuns runsZ]. rewrite split_trail. reflexivity. }
 destruct (Walk _ _ _ _ _ _ U (Flex _ _ _ _ _ _ Start Eq) Act) as (mid & Path & Next).
 pose proof (restart_visits d r i u V L Rap Long Dig Lo) as Later.
 destruct (run_kept A d r (S u) (u/2) tail w mid _ m (m-S u) Flex Walk V Rap Line Later Next Kept ltac:(lia)) as (Z0 & post & dst & Run & End & I).
 replace (S u+(m-S u)) with m in End,I by lia.
 exists dst. split;[exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ Path) Run)|].
 exact (Flex _ _ _ _ _ [] End (proj2 I)).
Qed.
