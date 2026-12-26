(* lin3yb1_carry (stage lin3yb1, by hand): ONE ROW LEFT UNPAID AT A DATE 0 MOD 4 (slot 3), any deck.  The visit at that date passes through the row and is one more ordinary visit of the row above it.
   Tape law: lin3e774_pass.train_parent.  carry_rowK: twin of lin3xf4_cut.spent_rowK; the word above the row changes by the walk Child, the row starts at S x with the bare gap (bareOf).
   carryEnd / carry_end: the same as a fact of a row, with the date after it kept.  No level, no step bound. *)
From L3 Require lin3xf4_cut lin3e774_pass lin3e769_ready lin3e768_pass lin3e230_cost lin3f34_rows lin3e594_prefix lin3e729_caller lin3e227_upper lin3e774_inside lin3e774_walk lin3e767_walk lin3e34_tr lin3e27_merge lin3e558_quiet lin3e732_parent lin3e695_edge lin3e323_base lin3i41_prices lin3e9_unit.
From BusyCoq Require TM.
From L3 Require lin3e257_budget lin3e288_reserve lin3e318_three lin3e323_base lin3e552_start lin3e558_quiet lin3e670_full lin3e716_empty lin3i36_visit lin3i38_kept lin3i49_form lin3v09_root lin3v18_second lin3w09_cut lin3w09_lean lin3w18_low lin3w36_row lin3x08_tick.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e39_inst lin3e41_tow lin3e42_fast lin3e551_read lin3e565_seed lin3e570_ready lin3e525_tick lin3e569_track lin3e570_row lin3e664_prefix lin3e664_head lin3e665_align lin3e672_lean lin3e675_zero lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_rear lin3e716_iter lin3e729_slots lin3f27_fold lin3e663_drift lin3e695_drop lin3e695_turn.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation visitsV := lin3i36_visit.visitsV.
Local Notation overV := lin3i36_visit.overV.
Local Notation stackV := lin3i36_visit.stackV.
Local Notation rapid := lin3e318_three.rapid.
From L3 Require Import lin3e9_unit lin3e9_inv.
Local Notation leanRoute := lin3w09_lean.leanRoute.
Local Notation routesTo := lin3w09_cut.routesTo.
Local Notation cutsL := lin3w09_cut.cutsL.
Local Notation crossOf := lin3w36_row.crossOf.
Local Notation layerOK := lin3v18_second.layerOK.
Local Notation residue d := (((dkap d+(dlam d-1)*dc d) mod mZ (dh d)=0)%Z).
Local Notation tollL := lin3e227_upper.tollL.
Local Notation trainPrice := lin3e774_inside.trainPrice.
Local Notation MRof := lin3e34_tr.MRof.

Definition bareOf (d:ldat) (r:Z) (x h:nat) : lin3e257_budget.fields := lin3f34_rows.extraFields (dP d) (rowPrice d r x) (lin3e570_slots.feeAt d r (thirdDate h)).
(* first date x = thirdDate h+3: the fee is there, the price is in the train band under the toll, the word above can take the visit, and what is handed up is the row's own call number h *)
Definition passOnce (d:ldat) (r:Z) (x h:nat) : Prop := let g:=lin3e570_slots.feeAt d r (thirdDate h) in exists gf,
 lin3i38_kept.cutFields d r h 3=((thirdDate h+3)/2,lin3e525_tick.sixGap (dP d),Some g,Some gf) /\
 trainPrice d (rowPrice d r x) /\ (rowPrice d r x<tollL (dP d))%Z /\ lin3e769_ready.slotReady (dP d) (rowPrice d r x) g /\
 (0<=lin3e230_cost.thirdGap (dP d) gf)%Z /\ lin3e525_tick.further (dP d) (rowPrice d r x) g gf=childClock d r h.
Theorem carry_visit d r x h z R v T' gf (g:=lin3e570_slots.feeAt d r (thirdDate h)) j :
 viable d r -> rapid d -> durable d r x -> markedFrom d r x -> 0<x -> x mod 2=0 ->
 trainPrice d (rowPrice d r x) -> (rowPrice d r x<tollL (dP d))%Z -> lin3e769_ready.slotReady (dP d) (rowPrice d r x) g -> (0<=lin3e230_cost.thirdGap (dP d) gf)%Z ->
 present d r x z -> visible z=(j,lin3e525_tick.sixGap (dP d),Some g,Some gf) ->
 walks (Pnx (dP d)) (lin3e525_tick.further (dP d) (rowPrice d r x) g gf) [] (runsZ (Pnx (dP d)) (List.tl z) R) v T' ->
 exists w,walks (dP d) (rowIn d r x) z R w T' /\ kept d r (S x) (S x/2) T' w (slotRuns (dP d) (bareOf d r x h) (runsZ (Pnx (dP d)) v T')).
Proof.
 intros V Rap Du Mk X0 Ev Band Lt Check Room Z0 View Child. set (T:=runsZ (Pnx (dP d)) (List.tl z) R) in *.
 pose proof (proj2 Z0) as Stock. unfold lin3e558_quiet.stocked in Stock. rewrite View in Stock.
 assert (W:(4100<=g)%N) by exact (proj2 Stock).
 pose proof (lin3e732_parent.clock_keep d r x z R Z0) as Old. rewrite View in Old. fold T in Old.
 pose proof (lin3e774_pass.train_parent d r x z g gf T v T' V Du Mk Z0 Band W Check Room Child) as Act. cbv zeta in Act.
 assert (Eq:runsZ (dP d) z R=runsZ (dP d) [(lin3e594_prefix.passGaps d r x (x/2)++[lin3e525_tick.sixGap (dP d)],Some g,Some gf)] T).
 { rewrite (proj2 Old). cbn [runsZ]. rewrite lin3e323_base.split_trail. reflexivity. }
 rewrite (lin3xf4_cut.half_even x Ev). eexists. split;[exact (lin3v09_root.walk_tail (dP d) _ z R _ T _ T' Eq Act)|]. split.
 - destruct (lin3e664_prefix.usable d r x V) as (M & Good & _).
   destruct (lt_dec (wideMarker d r x) (x/2)) as [J|J].
   + pose proof (proj1 (lin3e695_edge.first_iff d r x V Rap) (or_introl J)) as B. change (tollL (dP d)<=rowPrice d r x)%Z in B. lia.
   + replace (x/2) with (wideMarker d r x) by lia. exact Good.
 - cbn [runsZ]. rewrite lin3e323_base.split_trail. unfold bareOf,lin3f34_rows.extraFields. reflexivity.
Qed.
Theorem carry_rowK A d r i m h R t c v T' :
 let x:=thirdDate h+3 in
 visitsV (dP d) (rowIn d r) m A ->
 (forall v,thirdDate h<=v<x -> rowFund d r v) ->
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> durable d r x -> durable d r (S x) -> S x<m ->
 passOnce d r x h -> (tollL (dP d)<=rowPrice d r (S x))%Z -> fitsRow d r (S x) (S x/2) -> forced d r (S x) -> markedFrom d r x ->
 overV A d r R h t c -> walks (Pnx (dP d)) (childClock d r h) [] (runsZ (Pnx (dP d)) t R) v T' ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r (S x) (S x/2) (m-S x) (slotRuns (dP d) (bareOf d r x h) (runsZ (Pnx (dP d)) v T'))).
Proof.
 intros x V Fu Vi L Ra Li Du Du1 Hm Cap Tl Fi Fo Mk (z & O & Start) Child.
 assert (Od:x mod 2=0) by (unfold x,thirdDate;replace (9+4*h+3) with (0+(6+2*h)*2) by lia;rewrite Nat.Div0.mod_add;reflexivity).
 destruct O as (Pz & Ez & Et).
 destruct (lin3i38_kept.risesK d r (thirdDate h) _ z 3 false 0 (le_n _) Fu Pz Ez) as (w & Act & Pw & Tw & Vw).
 fold x in Act,Pw.
 destruct (proj1 (proj2 V) R (thirdDate h) z c 3 false 0 w ltac:(fold x;lia) ltac:(lia) Start Act) as (c1 & Run1 & Start1). fold x in Start1.
 assert (X0:0<x) by (unfold x,thirdDate;lia).
 destruct Cap as (gf & Efs & Band & Lt & Check & Room & Sent).
 rewrite <-Sent in Child.
 assert (Child2:walks (Pnx (dP d)) (lin3e525_tick.further (dP d) (rowPrice d r x) (lin3e570_slots.feeAt d r (thirdDate h)) gf) [] (runsZ (Pnx (dP d)) (List.tl w) R) v T') by (rewrite Tw,Et;exact Child).
 destruct (carry_visit d r x h w R v T' gf _ Vi Ra Du Mk X0 Od Band Lt Check Room Pw (eq_trans Vw Efs) Child2) as (w2 & Act2 & Kp2).
 destruct V as (F & Flat & Walk).
 destruct (Walk R x _ _ _ _ (Nat.lt_le_incl _ _ Hm) Start1 Act2) as (c2 & Run2 & Start2).
 pose proof (lin3xf4_cut.marked_even d r x Od Mk) as Mk1.
 pose proof (keep_later d r (S x) (S x/2) i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) Fi Fo Mk1) as Next.
 remember (m-S x-1) as s eqn:Es1. assert (Em:m=S x+S s) by (clear - Es1 Hm;lia). clear Es1. subst m.
 destruct (lin3i38_kept.run_keptP A d r (S x) (S x/2) _ w2 c2 _ (S x+S s) s F Walk Vi Ra Li Next Start2 Kp2 (le_n _)) as (T & post & dst & Run3 & End & Kp).
 exists T,post,dst. split;[exact (progress_trans _ _ _ _ Run1 (progress_trans _ _ _ _ Run2 Run3))|]. split;[exact End|].
 replace (S x+S s-1) with (S x+s) by (clear;lia). replace (S x+S s-S x) with (S s) by (clear;lia). exact Kp.
Qed.
(* the same as a fact of the row: v, T' = what the extra visit makes of the word above *)
Definition carryEnd (d:ldat) (r:Z) (h u m:nat) (fv:lin3e257_budget.fields) : Prop := forall A R t c v T',
 visitsV (dP d) (rowIn d r) m A -> overV A d r R h t c -> walks (Pnx (dP d)) (childClock d r h) [] (runsZ (Pnx (dP d)) t R) v T' ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) fv (runsZ (Pnx (dP d)) v T'))) /\
  (u<m /\ viable d r /\ rapid d /\ linedUp d) /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Theorem carry_end d r i m h (x:=thirdDate h+3) :
 (forall v,thirdDate h<=v<x -> rowFund d r v) -> viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> durable d r x -> durable d r (S x) -> S x<m ->
 passOnce d r x h -> (tollL (dP d)<=rowPrice d r (S x))%Z -> fitsRow d r (S x) (S x/2) -> forced d r (S x) -> markedFrom d r x ->
 carryEnd d r h (S x) m (bareOf d r x h).
Proof.
 intros Fu Vi L Ra Li Du Du1 Hm Cap Tl Fi Fo Mk A R t c v T' V O Child.
 destruct (carry_rowK A d r i m h R t c v T' V Fu Vi L Ra Li Du Du1 Hm Cap Tl Fi Fo Mk O Child) as (T & post & dst & Run & End & Kp).
 exists T,post,dst. split;[exact Run|]. split;[exact End|]. split;[exact Kp|]. split;[exact (conj Hm (conj Vi (conj Ra Li)))|].
 assert (Od:x mod 2=0) by (unfold x,thirdDate;replace (9+4*h+3) with (0+(6+2*h)*2) by lia;rewrite Nat.Div0.mod_add;reflexivity).
 exact (keep_later d r (S x) _ i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) Fi Fo (lin3xf4_cut.marked_even d r x Od Mk)).
Qed.
