(* lin3xf4_cut (written by work/lin3xf4/gen_cut.py): ONE ROW LEFT UNPAID AT AN EVEN FIRST DATE.
   spent_visit: price below the toll and in the train band (15*charge<=352*4^P), at an even date with a fee slot: the visit sells the gap and lowers the fee
   (lin3e774_walk.train_walk), and leaves the row ready for the next date.  spent_rowK / cutsU / spent_bottomL: twins of lin3xb7_cut.cross_rowK / cutsX / cross_bottomL. *)
From L3 Require lin3e594_prefix lin3e729_caller lin3e227_upper lin3e774_inside lin3e774_walk lin3e767_walk lin3e34_tr lin3e27_merge lin3e558_quiet lin3e732_parent lin3e695_edge lin3e323_base lin3i41_prices lin3e9_unit.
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
Lemma half_even y : y mod 2=0 -> S y/2=y/2.
Proof. intro E. pose proof (Nat.div_mod y 2 ltac:(lia)). pose proof (Nat.div_mod (S y) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S y) 2 ltac:(lia)). lia. Qed.
Lemma marked_even d r x : x mod 2=0 -> markedFrom d r x -> markedFrom d r (S x).
Proof. intros E M v j Hv Hj. rewrite (half_even x E) in Hj. exact (M v j ltac:(lia) Hj). Qed.
(* the slot after one spent visit: the gap is sold for the fee word, the fee is lowered *)
Definition spendSlot (d:ldat) (y:Z) (v:lin3e257_budget.fields) : lin3e257_budget.fields :=
 let '(n,_,a,_):=v in
 (n,Z.to_N ((128*4^Z.of_nat (dP d)+1)*y+lin3e27_merge.OGc (S (dP d)) (lin3e9_unit.KR (dP d)) true),None,
  match a with Some g => Some (Z.to_N (Z.of_N g-4-MRof (dP d) y)) | None => None end).
Definition spentOf (d:ldat) (r:Z) (x:nat) : lin3e257_budget.fields := spendSlot d (rowPrice d r x) (lin3e729_caller.returnFields d r x).
(* first date x: the fee slot is there, the price is in the train band, below the toll, and the fee covers it *)
Definition paidOnce (d:ldat) (r:Z) (x h q:nat) : Prop := exists g,
 lin3i38_kept.cutFields d r h q=(S (thirdDate h/2),lin3e525_tick.sixGap (dP d),Some g,None) /\
 trainPrice d (rowPrice d r x) /\ (rowPrice d r x<tollL (dP d))%Z /\ (MRof (dP d) (rowPrice d r x)<=Z.of_N g-4)%Z.
Theorem spent_visit d r x z R j g :
 viable d r -> rapid d -> durable d r x -> markedFrom d r x -> 0<x -> x mod 2=0 ->
 trainPrice d (rowPrice d r x) -> (rowPrice d r x<tollL (dP d))%Z -> (MRof (dP d) (rowPrice d r x)<=Z.of_N g-4)%Z ->
 present d r x z -> visible z=(j,lin3e525_tick.sixGap (dP d),Some g,None) ->
 exists w,walks (dP d) (rowIn d r x) z R w (runsZ (Pnx (dP d)) (List.tl z) R) /\
  kept d r (S x) (S x/2) (runsZ (Pnx (dP d)) (List.tl z) R) w
   (slotRuns (dP d) (spendSlot d (rowPrice d r x) (visible z)) (runsZ (Pnx (dP d)) (List.tl z) R)).
Proof.
 intros V Rap Du Mk X0 Ev Band Lt Room Z0 View. set (T:=runsZ (Pnx (dP d)) (List.tl z) R).
 pose proof (proj2 Z0) as Stock. unfold lin3e558_quiet.stocked in Stock. rewrite View in Stock.
 assert (W:(4100<=g)%N) by exact (proj1 (proj2 Stock)).
 pose proof (lin3e732_parent.clock_keep d r x z R Z0) as Old. rewrite View in Old. fold T in Old.
 pose proof (lin3e774_walk.train_walk d r x z g T V Du Mk Z0 Band W Room) as Act. cbv zeta in Act.
 assert (Eq:runsZ (dP d) z R=runsZ (dP d) [(lin3e594_prefix.passGaps d r x (x/2)++[lin3e525_tick.sixGap (dP d)],Some g,None)] T).
 { rewrite (proj2 Old). cbn [runsZ]. rewrite lin3e323_base.split_trail. reflexivity. }
 rewrite View,(half_even x Ev). eexists. split;[exact (lin3v09_root.walk_tail (dP d) _ z R _ T _ T Eq Act)|]. split.
 - destruct (lin3e664_prefix.usable d r x V) as (M & Good & _).
   destruct (lt_dec (wideMarker d r x) (x/2)) as [J|J].
   + pose proof (proj1 (lin3e695_edge.first_iff d r x V Rap) (or_introl J)) as B. change (tollL (dP d)<=rowPrice d r x)%Z in B. lia.
   + replace (x/2) with (wideMarker d r x) by lia. exact Good.
 - cbn [runsZ]. rewrite lin3e323_base.split_trail. unfold lin3e767_walk.spentSlot,spendSlot. reflexivity.
Qed.
Theorem spent_rowK A d r i m h q R t c :
 let x:=thirdDate h+q in
 visitsV (dP d) (rowIn d r) m A ->
 q<=3 -> (forall v,thirdDate h<=v<x -> rowFund d r v) ->
 viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> residue d -> durable d r x -> durable d r (S x) -> x mod 2=0 -> S x<m ->
 paidOnce d r x h q -> (tollL (dP d)<=rowPrice d r (S x))%Z -> fitsRow d r (S x) (S x/2) -> forced d r (S x) -> markedFrom d r x ->
 overV A d r R h t c ->
 exists T post dst,c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r (S x) (S x/2) (m-S x) (slotRuns (dP d) (spentOf d r x) (runsZ (Pnx (dP d)) t R))).
Proof.
 intros x V Hq Fu Vi L Ra Li Hr Du Du1 Od Hm Cap Tl Fi Fo Mk (z & O & Start).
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
 destruct Cap as (g & Efs & Band & Lt & Room). fold x in Band,Lt,Room.
 destruct (spent_visit d r x w R (S (thirdDate h/2)) g Vi Ra Du Mk X0 Od Band Lt Room Pw (eq_trans Vw Efs)) as (w2 & Act2 & Kp2).
 destruct V as (F & Flat & Walk).
 destruct (Walk R x _ _ _ _ (Nat.lt_le_incl _ _ Hm) Start1 Act2) as (c2 & Run2 & Start2).
 assert (Es:spendSlot d (rowPrice d r x) (visible w)=spentOf d r x).
 { rewrite Vw. unfold spentOf. unfold x at 3. rewrite (lin3i49_form.ret_cut d r h q ltac:(lia)). reflexivity. }
 rewrite Es,Tw,Et in Kp2. rewrite Tw,Et in Start2.
 pose proof (marked_even d r x Od Mk) as Mk1.
 pose proof (keep_later d r (S x) (S x/2) i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) Fi Fo Mk1) as Next.
 remember (m-S x-1) as s eqn:Es1. assert (Em:m=S x+S s) by (clear - Es1 Hm;lia). clear Es1. subst m.
 destruct (lin3i38_kept.run_keptP A d r (S x) (S x/2) _ w2 c2 _ (S x+S s) s F Walk Vi Ra Li Next Start2 Kp2 (le_n _)) as (T & post & dst & Run3 & End & Kp).
 exists T,post,dst. split;[exact (evstep_progress_trans _ _ _ _ Run1 (progress_trans _ _ _ _ Run2 Run3))|]. split;[exact End|].
 replace (S x+S s-1) with (S x+s) by (clear;lia). replace (S x+S s-S x) with (S s) by (clear;lia). exact Kp.
Qed.
Inductive cutsU : nat -> (nat->Z) -> list (ldat*Z) -> nat -> nat -> nat -> list rowD -> Prop :=
| cu_spent P g d r l h h1 m mA i q ws :
   P=dP d -> (forall u,u<mA -> g u=rowIn d r u) -> RegA (dP d) -> routesTo d r h1 ->
   cutsL (Pnx (dP d)) (childClock d r) l h h1 h1 ws ->
   q<=3 -> (forall v,thirdDate h1<=v<thirdDate h1+q -> rowFund d r v) ->
   viable d r -> dlam d=lamT i -> rapid d -> linedUp d -> residue d ->
   durable d r (thirdDate h1+q) -> durable d r (S (thirdDate h1+q)) -> (thirdDate h1+q) mod 2=0 ->
   S (thirdDate h1+q)<m -> m<=mA ->
   paidOnce d r (thirdDate h1+q) h1 q -> (tollL (dP d)<=rowPrice d r (S (thirdDate h1+q)))%Z -> fitsRow d r (S (thirdDate h1+q)) (S (thirdDate h1+q)/2) ->
   forced d r (S (thirdDate h1+q)) -> markedFrom d r (thirdDate h1+q) ->
   cutsU P g ((d,r)::l) h m mA ((d,r,S (thirdDate h1+q),m,spentOf d r (thirdDate h1+q))::ws).
Theorem spent_bottomL d r l P g h m mA ws A R t c :
 cutsU P g ((d,r)::l) h m mA ws -> visitsV P g mA A -> stackV A ((d,r)::l) R h t c ->
 exists u fv ws' T post dst,ws=(d,r,u,m,fv)::ws' /\ u<m /\ c -[tm]->+ dst /\ A T m post dst /\
  kept d r m (wideMarker d r (m-1)) T post
   (rearAfter d r u (u/2) (m-u) (slotRuns (dP d) fv (rowsRuns ws' (runsZ (lin3i38_kept.topP P ((d,r)::l)) t R)))) /\
  P=dP d /\ viable d r /\ rapid d /\ linedUp d /\ (forall a,canKeep d r (u+a) (savedCount d r u (u/2) a)).
Proof.
 intros C V S0.
 inversion C as [P0 g0 d0 r0 l0 h0 h1 m0 mA0 i q ws0 EP Eg Rg Pay C' Hq Fu Vi L Ra Li Hr Du Du1 Od Hu Hm Cap Tl Fi Fo Mk];subst.
 cbn [lin3i36_visit.stackV] in S0.
 pose proof (lin3i36_visit.visits_ext _ _ _ _ _ Eg V) as V1.
 pose proof (lin3w09_cut.over_visitsL A d r mA h1 Rg ltac:(lia) Pay V1) as V2.
 destruct (lin3w09_cut.cascadeL l _ _ _ _ _ _ _ _ _ _ C' V2 S0) as (T1 & post1 & c1 & Run1 & O1 & W1).
 destruct (spent_rowK A d r i m h1 q T1 post1 c1 (lin3i36_visit.visits_less _ _ _ _ _ Hm V1) Hq Fu Vi L Ra Li Hr Du Du1 Od Hu Cap Tl Fi Fo Mk O1)
   as (T & post & dst & Run2 & End & Kp).
 set (x:=thirdDate h1+q) in *. assert (X0:1<=x) by (unfold x,thirdDate;clear;lia).
 exists (S x),(spentOf d r x),ws0,T,post,dst. split;[reflexivity|]. split;[exact Hu|].
 split;[exact (evstep_progress_trans _ _ _ _ Run1 Run2)|]. split;[exact End|].
 split;[cbn [lin3i38_kept.topP];rewrite <-W1;exact Kp|].
 split;[reflexivity|]. split;[exact Vi|]. split;[exact Ra|]. split;[exact Li|].
 exact (keep_later d r (S x) _ i Vi L Ra Du1 (Nat.Div0.div_le_upper_bound (S x) 2 (S x) ltac:(clear;lia)) Fi Fo
  (marked_even d r x Od Mk)).
Qed.
Lemma spent_ten P g y l h m mA ws : cutsU P g (y::l) h m mA ws -> 10<=m.
Proof. intro C. inversion C;subst. unfold thirdDate in *. lia. Qed.
