(* 5 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require TM.
From L3 Require Import e110_to_h08_path e17_to_f74_low e184_to_e227_upper e221_to_e613_wide e227_to_e335_child e229_to_e549_four e239_to_e506_start
 e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e259_to_i38_budget e267_to_e581_range e27_to_e38_up e27_to_xv8_fall e313_to_e593_input
 e318_to_e675_turn e343_to_e695_law e38_to_e579_speed e39_to_w08_pow e409_to_h50_bridge e445_to_i49_final e491_to_e706_join e522_to_e566_weight
 e570_to_e617_path e645_to_x17_dig e674_to_i47_put e678_to_e716_rear e766_to_xt2_walk h32_to_x21_row.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e652_bound.
Import lin3e530_ledger lin3e573_order lin3e41_tow.
Lemma adjacent d r u j :
 LvD d -> j<u ->
 (valueAt d r u (S j)=4*valueAt d r u j-3*valueAt d r (u-1) j)%Z.
Proof.
 intros D J. pose proof (advance_tagged (dlam d) (dkap d) r (proj1 (proj2 D)) u j J) as H.
 unfold tagged in H. replace (S u-1) with u in H by lia. exact H.
Qed.
End lin3e652_bound.

Module lin3e695_edge.
Import lin3e227_upper lin3e9_unit lin3e41_tow lin3e672_budget lin3e573_order lin3e318_three lin3e653_find lin3e659_bound lin3e663_drift lin3e664_head
 lin3e664_prefix lin3e665_align lin3e675_turn lin3e675_zero lin3e652_bound lin3e570_row.
Local Opaque lin3e108_end.UKg AP lin3b1_jump.LpN lin3e9_inv.kap lin3e15_cross.WokG lin3e9_inv.mZ lin3e675_drop.dropAt valueAt capital.
Lemma forced_fit d r u :
 rapid d -> fitsRow d r u (u/2) -> forced d r u.
Proof.
 intros A [J|[_ P]];[|exact (turn_forces _ _ _ A (or_introl P))].
 unfold forced.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2))
   as (_ & [E|E] & _);fold (wideMarker d r u) in E;[lia|apply Z.leb_gt;exact E].
Qed.
Lemma neighbor_pays d r u j :
 viable d r -> rapid d -> j<u -> (AP (dP d)<valueAt d r u j)%Z ->
 (tollL (dP d)<=valueAt d r u (S j))%Z.
Proof.
 intros (V & R & _) (L & K & _) J A. rewrite adjacent by assumption.
 pose proof (aged_mark d r (u-1) j V ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia.
 destruct (two_landings _ R). nia.
Qed.
Theorem first_iff d r u :
 viable d r -> rapid d ->
 (fitsRow d r u (u/2) <-> (tollL (dP d)<=rowPrice d r u)%Z).
Proof.
 intros V R. pose proof (proj1 (usable d r u V)) as M.
 pose proof (Nat.Div0.mul_div_le u 2).
 change (fitsRow d r u (u/2) <-> (tollL (dP d)<=valueAt d r u (u/2))%Z).
 split.
 - intro F. pose proof (forced_fit d r u R F) as T.
   destruct F as [J|[_ P]].
   + refine (Z.le_trans _ _ _ (neighbor_pays d r u _ V R _ T) _);[lia|].
     apply mark_order;try lia;[exact (proj1 V)|exact (proj1 (proj2 (proj2 V)))].
   + refine (Z.le_trans _ _ _ P _). apply mark_order;try lia;[exact (proj1 V)|exact (proj1 (proj2 (proj2 V)))].
 - intro A. unfold fitsRow,pays. destruct (lt_dec (wideMarker d r u) (u/2));[auto|].
   replace (wideMarker d r u) with (u/2) by lia. auto.
Qed.
End lin3e695_edge.

Module lin3e729_row.
Import lin3r_rules lin3e20_zone lin3e39_inst lin3e41_tow lin3e318_three lin3e570_row lin3e594_prefix lin3e664_prefix lin3e666_tail lin3e674_clock
 lin3e695_drop lin3e695_turn lin3e665_align lin3e716_iter lin3e695_edge lin3e729_caller lin3e729_slots.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL lin3e544_head.rootShape
 lin3e558_idle.rootStock lin3e525_bridge.freeAt lin3h17_e546_gate.rootLimit lin3e653_start.horizonX lin3e668_law.finalCall rearAfter returnFields.
Definition readyRow d r i u m :=
 u<m -> viable d r /\ dlam d=lamT i /\ rapid d /\ durable d r u /\
 linedUp d /\ markedFrom d r u.
End lin3e729_row.

Module lin3e766_turn.
Import List lin3e41_tow lin3e108_end lin3e318_three lin3e323_base lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix
 lin3e659_bound lin3e664_prefix lin3e672_lean lin3e695_drop lin3e695_turn lin3e716_rear lin3e665_align lin3e20_zone lin3e34_tr lin3e227_upper
 lin3e551_read lin3e9_unit lin3e567_order lin3e672_budget lin3e695_edge lin3e558_quiet lin3e594_pass lin3e664_solid lin3e766_place lin3e766_lean.
Local Opaque tollL KR valueAt passGaps rowIn AP rowPrice.
Definition spareRear d x G T :=
 let P:=dP d in
 if (x<=?AP P)%Z then crossedRear P x G T
 else trailRuns [sixGap P] (slotChild P x G (fall d x) T).
Lemma spare_room d r u z j G b :
 viable d r -> present d r u z -> visible z=(j,G,None,b) ->
 (4096<=G)%N /\ (KR (dP d)+tollL (dP d)+4<=Z.of_N G)%Z.
Proof.
 intros V [_ Stock] View. unfold stocked in Stock. rewrite View in Stock.
 cbn [pocket lin3e34_tr.GI] in Stock.
 assert (K:1<=dP d) by (pose proof (proj1 (proj1 (proj2 V)));lia).
 pose proof (KR_UKg _ K). pose proof (AP_UKg _ K).
 pose proof (proj1 (two_landings _ (proj1 (proj2 V)))).
 assert (U:UKg (dP d)=tollL (dP d)) by exact (UKg_C _).
 pose proof (UKg_C (dP d)) as Un. destruct b;unfold B0of in *;lia.
Qed.
Local Transparent valueAt.
Theorem spare_turn d r u G T :
 let P:=dP d in let h:=u/2 in let x:=valueAt d r u h in
 viable d r -> rapid d -> durable d r u -> linedUp d -> markedFrom d r u ->
 intact d r u h -> (4096<=G)%N -> (KR P+tollL P+4<=Z.of_N G)%Z ->
 (dM d<x<tollL P)%Z ->
 exists w Y,walks P (rowIn d r u) [(passGaps d r u h++[G],None,None)] T w Y /\
 kept d r (S u) h Y w (spareRear d x G T).
Proof.
 intros P h x V A Long Line Dig Old Min Room E.
 assert (U:h<=u) by (unfold h;pose proof (Nat.Div0.mul_div_le u 2);lia).
 destruct (lin3e664_prefix.usable d r u V) as (M & Next & Bounds).
 assert (Eq:wideMarker d r u=h).
 { destruct (lt_dec (wideMarker d r u) h) as [J|J];[|unfold h in *;lia].
   pose proof (proj1 (first_iff d r u V A) (or_introl J)) as W.
   change (tollL P<=x)%Z in W. lia. }
 rewrite Eq in Next,Bounds.
 assert (Paid:paidSteps d r u h).
 { intros i J. split.
   - exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (proj1 (Bounds i J))).
   - exact (Long u i (le_n _) (Nat.lt_le_incl _ _ J) (Bounds i J)). }
 unfold spareRear. fold P. destruct (x<=?AP P)%Z eqn:Test.
 - apply Z.leb_le in Test.
   assert (Steps:paidSteps d r u (S h)).
   { intros i J. destruct (Nat.eq_dec i h) as [->|N];[|exact (Paid i ltac:(lia))].
     pose proof (proj1 V) as D. destruct A as (_ & _ & Cost & _).
     assert (B:(dlo d<=x)%Z).
     { pose proof (mark_order d r 0 0 u h D (proj1 (proj2 (proj2 V))) (le_n _) U ltac:(lia) ltac:(lia)) as F.
       change (valueAt d r 0 0<=x)%Z in F.
       assert (Q:valueAt d r 0 0=r).
       { unfold valueAt,passAt. rewrite marker_zero by exact (proj1 (proj2 D)). reflexivity. }
       rewrite Q in F. pose proof (proj2 (proj2 (proj2 V))). lia. }
     split;[fold x;lia|exact (Long u h (le_n _) (le_n _) (conj B Test))]. }
   destruct (slot_walk d r u h G T V Old U Steps Min Room) as (w & W & R).
   exists w,T. exact (conj W (conj Next R)).
 - apply Z.leb_gt in Test.
   pose proof (proj2 (aligned_drop d x Line (Dig u h (le_n _) (le_n _)) (conj Test (proj2 E)))) as Drop.
   exists (afterLean d r u h),(slotChild P x G (fall d x) T). split.
   + exact (slot_lean d r u h (fall d x) T G V Min ltac:(fold P;lia) U Old Paid (conj Test (proj2 E)) Drop).
   + split;[exact Next|]. unfold afterLean. cbn [runsZ runsA runsB]. rewrite split_trail. reflexivity.
Qed.
End lin3e766_turn.

Module lin3i37_row.
Import List Znumtheory Zpow_facts lin3e27_geo lin3e41_tow lin3e20_zone.
Local Open Scope nat_scope.
Local Notation lamT := lin3e39_inst.lamT.
Local Notation tollL := lin3e227_upper.tollL.
Local Notation viable := lin3e664_prefix.viable.
Local Notation durable := lin3e665_align.durable.
Local Notation markedFrom := lin3e695_turn.markedFrom.
Local Notation linedUp := lin3e695_drop.linedUp.
Local Notation forced := lin3e663_drift.forced.
Local Notation fitsRow := lin3e675_zero.fitsRow.
Local Notation turnWindow := lin3e675_zero.turnWindow.
Local Notation rapid := lin3e318_three.rapid.
Local Notation compatible := lin3e579_class.compatible.
Local Notation rowPrice := lin3e570_row.rowPrice.
Local Opaque lin3e227_relay.balanceAt.
Theorem durable_marked d r u : LvD d -> lin3e316_wide.wide d -> markedFrom d r u -> durable d r u.
Proof.
 intros D Wd M v i Hv Hi B. destruct (lin3e316_wide.wide_properties d D Wd) as (_ & L & _).
 exact (L _ (M v i Hv Hi) B).
Qed.
Theorem marked_age d r u i : LvD d -> compatible d -> dlam d=lamT i ->
 (S (dh d)<=lin3e579_speed.speed i*(u-u/2))%nat -> markedFrom d r u.
Proof.
 intros D C L A. apply (lin3e695_turn.marked_later d r u D).
 - destruct C as (_ & _ & C). unfold lin3e573_order.capital,lin3e27_geo.vL in C. rewrite Z.add_comm. exact C.
 - apply (proj2 (lin3e579_age.youngest d r u D C)). unfold lin3e579_age.enoughAge. rewrite L.
   exact (lin3e579_speed.scale_age i (u-u/2) (dh d) (lin3e573_order.capital d r) A).
Qed.
Theorem turn_atoms d r u i : viable d r -> rapid d -> dlam d=lamT i -> linedUp d -> markedFrom d r u ->
 (tollL (dP d)<=rowPrice d r u)%Z ->
 fitsRow d r u (u/2) /\ forced d r u /\ durable d r u /\ forall m, turnWindow d r i u m.
Proof.
 intros V Ra L Li M T.
 pose proof (proj2 (lin3e695_edge.first_iff d r u V Ra) T) as F.
 pose proof (lin3e695_edge.forced_fit d r u Ra F) as Fo.
 split;[exact F|]. split;[exact Fo|]. split;[exact (durable_marked d r u (proj1 V) (proj1 Li) M)|].
 intros m v [H _] _. exact (lin3e695_turn.automatic_turns d r i u V L Li M Fo v H).
Qed.
Import Znumtheory Zpow_facts lin3e221_loop lin3e93_sweep lin3e34_tr lin3e41_fin lin3e288_reserve lin3e525_tick lin3h36_four lin3h51_adm lin3h40_route.
Local Open Scope nat_scope.
Local Notation rowRect := lin3x17_row.rowRect.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation rowIn := lin3e570_row.rowIn.
Local Notation childClock := lin3e570_ready.childClock.
Local Notation towerV := lin3i36_visit.towerV.
Theorem rect_viable e W x U K : rowRect e W x U K -> viable e (x 0%nat).
Proof.
 intro R. pose proof R as (D & RA & _ & Hl & HW & Hin & Hok & _).
 split;[exact D|]. split;[exact (proj1 RA)|]. split.
 - unfold lin3e573_order.capital. rewrite (lin3ex6u_c_h50_bridge.base_mass e W x U K R). exact HW.
 - pose proof (Hin 0%nat (Nat.le_0_l _)) as M.
   assert (M':lin3h32_line.massG e W (lin3h32_line.cfL (dlam e) 0 0) (x 0%nat)) by (rewrite lin3h32_line.cf_zero;exact M).
   exact (proj1 (proj1 (Hok 0%nat 0%nat (x 0%nat) ltac:(lia) (Nat.le_0_l _) (Nat.le_0_l _) M'))).
Qed.
Theorem tv_rect d W x U K l P g m M1 P' g' M :
 rowRect d W x U K -> P=dP d -> (forall v,(v<m)%nat -> g v=rowIn d (x 0%nat) v) -> (thirdDate M1<=m)%nat ->
 (8+4*M1<=U)%nat -> (4+2*M1<=K)%nat ->
 towerV l (Pnx (dP d)) (childClock d (x 0%nat)) M1 P' g' M -> towerV ((d,x 0%nat)::l) P g m P' g' M.
Proof.
 intros R EP Eg HM HU HK T.
 apply (lin3i36_visit.tv_cons d (x 0%nat) l P g m M1 P' g' M EP Eg (proj1 (proj2 R)) HM);[|exact T].
 intros j Hj. apply (lin3ex6u_c_h50_bridge.rect_paid d W x U K R j);clear - Hj HU HK;lia.
Qed.
End lin3i37_row.
