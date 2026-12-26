(* lin3xk6_cut: ONE ROW LEANED (price above the band edge, below the toll) AT AN ODD FIRST DATE WITH A BARE GAP: the visit, the row carried to its last date, the cascade with a leaned bottom row. *)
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
From L3 Require lin3e566_stream lin3i41_prices lin3e227_upper lin3e766_turn lin3e766_growth lin3e573_order lin3e729_caller lin3e664_solid.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation valueAt := lin3e573_order.valueAt.
(* the price asked at the slot marker of date x, the slot gap, and what the visit leaves behind the saved gaps *)
Definition price (d:ldat) (r:Z) (x:nat) : Z := valueAt d r x (x/2).
Definition slotGap (d:ldat) (r:Z) (x:nat) : N := let '(_,G,_,_):=lin3e729_caller.returnFields d r x in G.
Definition leanTail (d:ldat) (r:Z) (x:nat) (T:list lin3b2_rle.run) : list lin3b2_rle.run :=
 lin3e766_turn.spareRear d (price d r x) (slotGap d r x) T.
(* the visit at an odd date whose price is above the band edge and below the toll *)
Theorem lean_visit d r x z R j G :
 viable d r -> rapid d -> linedUp d -> durable d r x -> markedFrom d r x ->
 (dM d<price d r x<tollL (dP d))%Z -> present d r x z -> visible z=(j,G,None,None) ->
 exists w Y,walks (dP d) (rowIn d r x) z R w Y /\
  kept d r (S x) (x/2) Y w (lin3e766_turn.spareRear d (price d r x) G (runsZ (Pnx (dP d)) (List.tl z) R)).
Proof.
 intros V Ra Li Du Mk Pr Z0 View. set (R1:=runsZ (Pnx (dP d)) (List.tl z) R).
 pose proof (lin3i38_kept.present_kept d r x z R Z0) as Kp. fold R1 in Kp. rewrite View in Kp.
 destruct (lin3e766_turn.spare_room d r x z j G None V Z0 View) as [Mn Rm].
 destruct (lin3e766_turn.spare_turn d r x G R1 V Ra Du Li Mk (proj1 Kp) Mn Rm Pr) as (w & Y & Act & Kp2).
 exists w,Y. split;[|exact Kp2].
 refine (lin3v09_root.walk_tail (dP d) _ _ R [_] R1 w Y _ Act).
 destruct Kp as [_ Eq]. cbn [slotRuns] in Eq. rewrite Eq. cbn [runsZ]. rewrite lin3e323_base.split_trail. reflexivity.
Qed.
Theorem lean_rowK A d r i m h R t c :
 let x:=thirdDate h in
 visitsV (dP d) (rowIn d r) m A ->
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> durable d r x -> S x<m ->
 (dM d<price d r x<tollL (dP d))%Z -> markedFrom d r x ->
 overV A d r R h t c ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r (S x) (x/2) (m-S x) (leanTail d r x (runsZ (Pnx (dP d)) t R))).
Proof.
 intros x V Vi L Ra Li Du Hm Pr Mk (z & O & Start).
 destruct O as (Pz & Ez & Et). fold x in Pz.
 destruct (lean_visit d r x z R _ _ Vi Ra Li Du Mk Pr Pz Ez) as (w2 & Y2 & Act2 & Kp2).
 destruct V as (F & Flat & Walk).
 destruct (Walk R x _ _ _ _ (Nat.lt_le_incl _ _ Hm) Start Act2) as (c2 & Run2 & Start2).
 assert (Es:slotGap d r x=lin3e566_stream.rowGap d r h).
 { unfold slotGap. pose proof (lin3i49_form.ret_cut d r h 0 ltac:(lia)) as E. rewrite Nat.add_0_r in E. fold x in E. rewrite E,lin3i41_prices.fields_none. reflexivity. }
 rewrite <-Es,Et in Kp2. fold (leanTail d r x (runsZ (Pnx (dP d)) t R)) in Kp2.
 pose proof (lin3e766_growth.restart_visits d r i x Vi L Ra Du Mk (proj1 Pr)) as Next.
 remember (m-S x-1) as s eqn:Es1. assert (Em:m=S x+S s) by (clear - Es1 Hm;lia). clear Es1. subst m.
 destruct (lin3i38_kept.run_keptP A d r (S x) (x/2) _ w2 c2 _ (S x+S s) s F Walk Vi Ra Li Next Start2 Kp2 (le_n _)) as (T & post & dst & Run3 & End & Kp).
 exists T,post,dst. split;[exact (progress_trans _ _ _ _ Run2 Run3)|]. split;[exact End|].
 replace (S x+S s-1) with (S x+s) by (clear;lia). replace (S x+S s-S x) with (S s) by (clear;lia). exact Kp.
Qed.
(* the cascade of cut rows with a leaned bottom row; the leaned row is no rowD, so it is named by (d,r,first date) and stays out of the list *)
Inductive cutsN : nat -> (nat->Z) -> list (ldat*Z) -> nat -> nat -> nat -> (ldat*Z*nat) -> list rowD -> Prop :=
| cn_lean P g d r l h h1 m mA i ws :
   P=dP d -> (forall u,u<mA -> g u=rowIn d r u) -> RegA (dP d) -> routesTo d r h1 ->
   cutsL (Pnx (dP d)) (childClock d r) l h h1 h1 ws ->
   viable d r -> dlam d=lamT i -> rapid d -> linedUp d ->
   durable d r (thirdDate h1) -> S (thirdDate h1)<m -> m<=mA ->
   (dM d<price d r (thirdDate h1)<tollL (dP d))%Z -> markedFrom d r (thirdDate h1) ->
   cutsN P g ((d,r)::l) h m mA (d,r,thirdDate h1) ws.
Theorem lean_bottomL d r l P g h m mA y ws A R t c :
 cutsN P g ((d,r)::l) h m mA y ws -> visitsV P g mA A -> stackV A ((d,r)::l) R h t c ->
 exists x T post dst,y=(d,r,x) /\ S x<m /\ c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r (S x) (x/2) (m-S x) (leanTail d r x (rowsRuns ws (runsZ (lin3i38_kept.topP P ((d,r)::l)) t R)))) /\
  P=dP d /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (S x+a) (savedCount d r (S x) (x/2) a)).
Proof.
 intros C V S0.
 inversion C as [P0 g0 d0 r0 l0 h0 h1 m0 mA0 i ws0 EP Eg Rg Pay C' Vi L Ra Li Du Hu Hm Pr Mk];subst.
 cbn [lin3i36_visit.stackV] in S0.
 pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
 pose proof (lin3w09_cut.over_visitsL A d r mA h1 Rg ltac:(lia) Pay V1) as V2.
 destruct (lin3w09_cut.cascadeL l _ _ _ _ _ _ _ _ _ _ C' V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (lean_rowK A d r i m h1 T1 post1 c1 (lin3i36_visit.visits_less _ _ _ _ _ Hm V1) Vi L Ra Li Du Hu Pr Mk O1)
   as (T & post & dst & Run2 & End & Kp).
 exists (thirdDate h1),T,post,dst. split;[reflexivity|]. split;[exact Hu|].
 split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[cbn [lin3i38_kept.topP];rewrite <-W1;exact Kp|].
 split;[reflexivity|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|].
 exact (lin3e766_growth.restart_visits d r i _ Vi L Ra Du Mk (proj1 Pr)).
Qed.
Lemma lean_ten P g y l h m mA o ws : cutsN P g (y::l) h m mA o ws -> 10<=m.
Proof. intro C. inversion C;subst. unfold thirdDate in *. lia. Qed.
