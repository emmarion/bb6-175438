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
Lemma fits_low d r x : x mod 2=1 -> layerOK d r (S x) (x/2) -> fitsRow d r (S x) (S x/2).
Proof.
 intros Od Lay. rewrite (lin3w18_low.half_odd x Od). unfold lin3v18_second.layerOK in Lay. unfold fitsRow,pays.
 destruct Lay as [Ly|[Ly P]];[left;lia|right;split;[lia|exact P]].
Qed.
Definition crossSlot (d:ldat) (y:Z) (v:lin3e257_budget.fields) : lin3e257_budget.fields :=
 let '(n,G,_,b):=v in (S n,lin3e525_tick.sixGap (dP d),Some (lin3e288_reserve.hold (dP d) G y),b).
Theorem cross_visit d r x z R :
 viable d r -> durable d r x -> 0<x -> x mod 2=1 -> (rowPrice d r x<=AP (dP d))%Z -> present d r x z ->
 exists w,walks (dP d) (rowIn d r x) z R w (runsZ (Pnx (dP d)) (List.tl z) R) /\
  kept d r (S x) (S x/2) (runsZ (Pnx (dP d)) (List.tl z) R) w
   (slotRuns (dP d) (crossSlot d (rowPrice d r x) (visible z)) (runsZ (Pnx (dP d)) (List.tl z) R)).
Proof.
 intros V Du X0 Od Cap Z0. set (R1:=runsZ (Pnx (dP d)) (List.tl z) R).
 pose proof (lin3i38_kept.present_kept d r x z R Z0) as Kp. fold R1 in Kp.
 destruct (ledger_shape _ _ _ _ _ _ (proj1 Z0)) as (G & a & b & t & E & Sp).
 assert (Ea:a=None).
 { destruct a as [a|];[|reflexivity]. exfalso. change (lin3e552_start.spare (Some a)) with 0 in Sp. pose proof (Nat.div_mod x 2 ltac:(discriminate)) as D. lia. }
 subst a z. cbn [List.tl] in *. rewrite visible_row in Kp |- *.
 pose proof (proj2 Z0) as St. rewrite lin3e558_quiet.read_stock in St.
 assert (Hx:x/2<=x) by (apply Nat.Div0.div_le_upper_bound;lia).
 destruct (lin3e670_full.full_price d r x (x/2) V Hx Cap (fun i I=>Du x i (le_n _) I)) as [Pay Next].
 destruct (lin3e716_empty.extra_kept d r x (x/2) G b R1 (proj1 V) (proj1 Kp) Hx Pay
   ltac:(apply lin3e558_quiet.give_stock;exact St) Next) as (w & Act & Kp2).
 exists w. split.
 - refine (lin3v09_root.walk_tail (dP d) _ _ R [_] R1 w R1 _ (lin3x08_tick.goes_walk _ _ _ _ _ Act)).
   destruct Kp as [_ Eq]. cbn [slotRuns] in Eq. rewrite Eq. rewrite <-lin3e323_base.split_trail. reflexivity.
 - rewrite (lin3w18_low.half_odd x Od). exact Kp2.
Qed.
Theorem cross_rowK A d r i m h q R t c :
 let x:=thirdDate h+q in
 visitsV (dP d) (rowIn d r) m A ->
 q<=3 -> (forall v,thirdDate h<=v<x -> rowFund d r v) ->
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> residue d -> durable d r x -> durable d r (S x) -> x mod 2=1 -> S x<m ->
 (rowPrice d r x<=AP (dP d))%Z -> layerOK d r (S x) (x/2) -> forced d r (S x) -> markedFrom d r x ->
 overV A d r R h t c ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r (S x) (S x/2) (m-S x) (slotRuns (dP d) (crossOf d r x) (runsZ (Pnx (dP d)) t R))).
Proof.
 intros x V Hq Fu Vi L Ra Li Hr Du Du1 Od Hm Cap Lay Fo Mk (z & O & Start).
 destruct O as (Pz & Ez & Et).
 destruct (lin3i38_kept.risesK d r (thirdDate h) _ z q false 0 Hq Fu Pz Ez) as (w & Act & Pw & Tw & Vw).
 fold x in Act,Pw.
 assert (Mid:exists c1,c -[tm]->* c1 /\ A R x w c1).
 { destruct q as [|q].
   - destruct Act as (_ & _ & <-). exists c. split;[constructor|].
     unfold x. rewrite Nat.add_0_r. exact Start.
   - destruct (proj1 (proj2 V) R (thirdDate h) z c (S q) false 0 w ltac:(fold x;lia) ltac:(lia) Start Act) as (c1 & Run & Next).
     exists c1. split;[exact (progress_evstep _ _ _ Run)|exact Next]. }
 destruct Mid as (c1 & Run1 & Start1).
 assert (X0:0<x) by (unfold x,thirdDate;lia).
 destruct (cross_visit d r x w R Vi Du X0 Od Cap Pw) as (w2 & Act2 & Kp2).
 destruct V as (F & Flat & Walk).
 destruct (Walk R x _ _ _ _ (Nat.lt_le_incl _ _ Hm) Start1 Act2) as (c2 & Run2 & Start2).
 assert (Es:crossSlot d (rowPrice d r x) (visible w)=crossOf d r x).
 { rewrite Vw. unfold crossOf,crossSlot. unfold x at 2. rewrite (lin3i49_form.ret_cut d r h q ltac:(lia)). reflexivity. }
 rewrite Es,Tw,Et in Kp2. rewrite Tw,Et in Start2.
 pose proof (lin3w18_low.aligned_next d r x (proj1 Vi) X0 Od Mk) as Al.
 pose proof (marked_later d r (S x) (proj1 Vi) Hr Al) as Mk1.
 pose proof (keep_later d r (S x) (S x/2) i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) (fits_low d r x Od Lay) Fo Mk1) as Next.
 remember (m-S x-1) as s eqn:Es1. assert (Em:m=S x+S s) by (clear - Es1 Hm;lia). clear Es1. subst m.
 destruct (lin3i38_kept.run_keptP A d r (S x) (S x/2) _ w2 c2 _ (S x+S s) s F Walk Vi Ra Li Next Start2 Kp2 (le_n _)) as (T & post & dst & Run3 & End & Kp).
 exists T,post,dst. split;[exact (evstep_progress_trans _ _ _ _ Run1 (progress_trans _ _ _ _ Run2 Run3))|]. split;[exact End|].
 replace (S x+S s-1) with (S x+s) by (clear;lia). replace (S x+S s-S x) with (S s) by (clear;lia). exact Kp.
Qed.
Inductive cutsX : nat -> (nat->Z) -> list (ldat*Z) -> nat -> nat -> nat -> list rowD -> Prop :=
| cx_cross P g d r l h h1 m mA i q ws :
   P=dP d -> (forall u,u<mA -> g u=rowIn d r u) -> RegA (dP d) -> routesTo d r h1 ->
   cutsL (Pnx (dP d)) (childClock d r) l h h1 h1 ws ->
   q<=3 -> (forall v,thirdDate h1<=v<thirdDate h1+q -> rowFund d r v) ->
   viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> residue d ->
   durable d r (thirdDate h1+q) -> durable d r (S (thirdDate h1+q)) -> (thirdDate h1+q) mod 2=1 ->
   S (thirdDate h1+q)<m -> m<=mA ->
   (rowPrice d r (thirdDate h1+q)<=AP (dP d))%Z -> layerOK d r (S (thirdDate h1+q)) ((thirdDate h1+q)/2) ->
   forced d r (S (thirdDate h1+q)) -> markedFrom d r (thirdDate h1+q) ->
   cutsX P g ((d,r)::l) h m mA ((d,r,S (thirdDate h1+q),m,crossOf d r (thirdDate h1+q))::ws).
Theorem cross_bottomL d r l P g h m mA ws A R t c :
 cutsX P g ((d,r)::l) h m mA ws -> visitsV P g mA A -> stackV A ((d,r)::l) R h t c ->
 exists u fv ws' T post dst,ws=(d,r,u,m,fv)::ws' /\ u<m /\ c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) fv (rowsRuns ws' (runsZ (lin3i38_kept.topP P ((d,r)::l)) t R)))) /\
  P=dP d /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Proof.
 intros C V S0.
 inversion C as [P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Hr Du Du1 Od Hu Hm Cap Lay Fo Mk];subst.
 cbn [lin3i36_visit.stackV] in S0.
 pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
 pose proof (lin3w09_cut.over_visitsL A d r mA h1 Rg ltac:(lia) Pay V1) as V2.
 destruct (lin3w09_cut.cascadeL l _ _ _ _ _ _ _ _ _ _ C' V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (cross_rowK A d r i m h1 q T1 post1 c1 (lin3i36_visit.visits_less _ _ _ _ _ Hm V1) Hq Fu Vi L Ra Li Hr Du Du1 Od Hu Cap Lay Fo Mk O1)
   as (T & post & dst & Run2 & End & Kp).
 set (x:=thirdDate h1+q) in *. assert (X0:1<=x) by (unfold x,thirdDate;clear;lia).
 exists (S x),(crossOf d r x),ws0,T,post,dst. split;[reflexivity|]. split;[exact Hu|].
 split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[cbn [lin3i38_kept.topP];rewrite <-W1;exact Kp|].
 split;[reflexivity|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|].
 exact (keep_later d r (S x) _ i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) (fits_low d r x Od Lay) Fo
  (marked_later d r (S x) (proj1 Vi) Hr (lin3w18_low.aligned_next d r x (proj1 Vi) X0 Od Mk))).
Qed.
Lemma cross_ten P g y l h m mA ws : cutsX P g (y::l) h m mA ws -> 10<=m.
Proof. intro C. inversion C;subst. unfold thirdDate in *. lia. Qed.
