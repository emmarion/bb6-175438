(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import b2_to_s3_walk d0_to_e18_cycle e108_to_xv8_fall e15_to_e17_bval e221_to_e308_gate e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up
 e311_to_e525_entry e318_to_i23_rows e33_to_e108_tow e35_to_e702_origin e37_to_e127_toti e39_to_w48_pow e494_to_h10_route e495_to_e498_short e516_to_e581_gate e678_to_e695_band e9_to_e16_pi.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e695_drop.
Import Individual62 lin3e227_upper lin3e9_unit lin3e9_inv lin3e15_ucls lin3e15_cross lin3e108_end lin3e41_tow lin3e316_wide lin3e675_drop
 lin3e678_scale lin3e269_middle lin3e270_range lin3e695_band.
Local Opaque UKg AP mZ dropScale dropAt.
Definition linedUp d :=
 let P:=dP d in let h:=dh d in
 wide d /\ 1<=h /\ exists T q,
 room P h T /\ (AP P-(dc d-3)=T+q*mZ h)%Z.
Lemma digit_bound d :
 wide d -> (Z.of_N (ub (dcl d))<=3)%Z.
Proof.
 intros (_ & _ & W).
 unfold WokG in W. cbv zeta in W.
 do 3 (apply andb_prop in W as [W _]).
 apply andb_prop in W as [_ W]. apply Z.eqb_eq in W.
 pose proof (Z.mod_pos_bound (dc d) 4 ltac:(lia)). lia.
Qed.
Local Opaque WokG.
Lemma lined_residue d x :
 let P:=dP d in let cl:=dcl d in let h:=dh d in
 linedUp d -> (x mod mZ h=dc d)%Z -> (AP P<x)%Z ->
 clearDigit cl P h x /\ (AP P+uD cl+Z.of_N (ub cl)<x)%Z.
Proof.
 intros P cl h (W & B & T & q & (S0 & Z0 & L & U) & E) X G.
 pose proof (digit_bound d W) as F. destruct W as [R [A _]].
 pose proof (proj1 R) as N. fold P cl h in S0,Z0,L,U,E,F,A,N.
 pose proof (mZ_4 h) as M. unfold powZ in Z0,U.
 set (c:=(q-x/mZ h)%Z).
 assert (J:(AP P+uD cl-(x-Z.of_N (ub cl))=
    T-3+uD cl+Z.of_N (ub cl)+c*mZ h)%Z).
 { unfold c. rewrite Z.mul_sub_distr_r, (Z.mul_comm (_ / _)). lia. }
 split.
 - unfold clearDigit. rewrite J,Z_mod_plus_full,Z.mod_small by lia. lia.
 - destruct (Z_lt_ge_dec c 0) as [Q|Q].
   + pose proof (Z.mul_le_mono_nonneg_r c (-1) (mZ h) ltac:(lia) ltac:(lia)). lia.
   + pose proof (Z.mul_nonneg_nonneg c (mZ h) ltac:(lia) ltac:(lia)). lia.
Qed.
Theorem aligned_drop d x :
 let P:=dP d in let K:=dropScale (dcl d) (UKg P-x) in
 linedUp d -> (x mod mZ (dh d)=dc d)%Z ->
 (AP P<x<tollL P)%Z -> dh d<=K<P /\ dropAt d x K.
Proof.
 intros P K L X [A B]. destruct (lined_residue d x L X A) as [C Q].
 destruct L as [W [H [T [q [[J _] _]]]]].
 unfold tollL in B. rewrite <-UKg_C in B. fold P in C,Q,J.
 destruct (clear_landing (dcl d) P (dh d) x ltac:(lia)
    (proj1 (proj1 (proj2 W))) C (conj Q B)) as [U E].
 fold K in U,E. split;[exact U|]. apply wide_drop;[exact W|].
 split;[fold P;lia|]. split;[lia|]. split;[exact X|].
 unfold tollL. rewrite <-!UKg_C. fold P.
 replace (x-UKg P+UKg K)%Z with (UKg K-(UKg P-x))%Z by lia. exact E.
Qed.
End lin3e695_drop.

Module lin3e695_turn.
Import List Arith Lia ZArith NArith Individual62 ES_v3 lin3e227_upper lin3e9_inv lin3e41_tow lin3e695_drop lin3e39_inst lin3e573_order lin3e579_speed lin3e555_order
 lin3e659_bound lin3e663_drift lin3e664_prefix lin3e665_align ListNotations.
Local Open Scope nat_scope.
Local Opaque mZ valueAt linedUp.
Definition markedFrom d r u :=
 forall v j,u<=v -> j<=u/2 -> (valueAt d r v j mod mZ (dh d)=dc d)%Z.
Definition compatible d :=
 forall x,(mZ (dh d) | capital d x)%Z -> (x mod mZ (dh d)=dc d)%Z.
(* A retained marker j at a later visit v has at least u-u/2 plain
   steps. Their power of the row multiplier alone fills the window. *)
Lemma marked_age d r u i : LvD d -> compatible d -> dlam d=lamT i ->
 S (dh d)<=speed i*(u-u/2) -> markedFrom d r u.
Proof.
 intros D C L A v j U J. pose proof (Nat.Div0.mul_div_le u 2).
 apply C. rewrite mass_mark by (assumption || lia). unfold gainAt. rewrite L.
 apply Z.divide_mul_l,Z.divide_mul_r,scale_age.
 eapply Nat.le_trans;[exact A|apply Nat.mul_le_mono_l;lia].
Qed.
Theorem durable_marked d r u : LvD d -> lin3e316_wide.wide d -> markedFrom d r u -> durable d r u.
Proof.
 intros D Wd M v i Hv Hi B. destruct (lin3e316_wide.wide_properties d D Wd) as (_ & L & _).
 exact (L _ (M v i Hv Hi) B).
Qed.
End lin3e695_turn.

Module lin3e695_edge.
Import Individual62 lin3e227_upper lin3e9_unit lin3e41_tow lin3e672_budget lin3e573_order lin3e318_three lin3e653_find lin3e659_bound lin3e663_drift
 lin3e664_head lin3e664_prefix lin3e665_align lin3e675_zero lin3e652_bound lin3e570_row.
Local Opaque AP valueAt.
Lemma forced_fit d r u :
 rapid d -> fitsRow d r u (u/2) -> forced d r u.
Proof.
 intros (_ & _ & _ & _ & T & _) [J|[_ P]];[|exact (Z.lt_le_trans _ _ _ T P)].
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
(* If an earlier price exceeded AP, its successor would already
   pay the toll. This works for every marker on every viable row. *)
Lemma before_toll d r u h :
 viable d r -> rapid d -> h<=u -> (valueAt d r u h<tollL (dP d))%Z ->
 forall i,i<h -> (dlo d<=valueAt d r u i<=AP (dP d))%Z.
Proof.
 intros V A H X i I. split;[exact (floor_at d r u i V ltac:(lia))|].
 apply Z.nlt_ge. intro Past.
 pose proof (neighbor_pays d r u i V A ltac:(lia) Past) as N.
 pose proof (mark_order d r u (S i) u h (proj1 V) (proj1 (proj2 (proj2 V))) ltac:(lia) H (le_n _) I).
 lia.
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

Module lin3xt2_walk.
(* The descent consumes exactly four times the deficit plus twelve.
   The same walk works on a plain gap, a held fee or a saved word. *)
Import lin3e41_tow lin3e108_end lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e672_lean lin3e675_drop lin3r_rules lin3b2_rle
 lin3e9_inv lin3e227_upper lin3e9_unit lin3e15_ucls lin3e20_zone lin3e108_tow lin3e108_l1 lin3e672_budget lin3e594_pass lin3e664_solid.
Local Opaque tollL KR rowIn AP.
Definition leanRearG P (x:Z) H K (a b:option N) (R:list run) : list run := lin3e766_lean.slotChild P x H K (runsA P a (runsB P b R)).
Definition lean_room P x G :=
 (4096<=G)%N /\ (4*(tollL P-x)+12<=Z.of_N G)%Z.
Lemma wide_room P x G : lin3e38_sz.RegSz P -> (AP P<x)%Z ->
 (4096<=G)%N -> (KR P+tollL P<=Z.of_N G)%Z -> lean_room P x G.
Proof.
 intros Size High Min Bound. split;[exact Min|].
 pose proof (two_landings P Size). pose proof (KR_UKg P ltac:(pose proof (proj1 Size);lia)).
 assert (UKg P=tollL P) by exact (UKg_C P). lia.
Qed.
Theorem slot_leanG d r u h K H0 a b R :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> lean_room P x H0 -> h<=u -> intact d r u h -> paidSteps d r u h ->
 (AP P<x<tollL P)%Z -> dropAt d x K ->
 walks P (rowIn d r u) [(passGaps d r u h++[H0],a,b)] R
    (afterLean d r u h) (leanRearG P x H0 K a b R).
Proof.
 intros P x V [H Bound] J Old Pay B Band X G.
 destruct Band as (M & Y & Land). fold P in M. pose proof (proj1 V) as D.
 pose proof (solid_pass d r u h D Old ltac:(lia) Pay) as Cross.
 destruct (solid_record d r u h D Old ltac:(lia)) as [L T].
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (S0:(ue (dcl d)<=4096)%N) by lia.
 pose proof (ascW_lean _ _ P K (P-K-1) X _ G _ (H0) [] a b [] R
    Ok Step S0 Ok Step S0 (proj1 M) ltac:(lia) Cross) as W.
 cbv zeta in W. fold P in L,T. rewrite L,T in W. fold x in W.
 assert (Z0:(0<x)%Z) by (pose proof (two_landings _ (proj1 (proj2 V))) as Pos;fold P in Pos;lia).
 assert (U:UKg P=tollL P) by exact (UKg_C P).
 specialize (W (Z.lt_le_incl _ _ Z0) Land Y H ltac:(lia) ltac:(lia)).
 rewrite <-(KR_KU P ltac:(lia)),U in W.
 unfold afterLean,leanRearG,lin3e766_lean.slotChild,passGaps,lin3e594_prefix.saved,ledger,tagged. replace (S u-1) with u by lia.
 exact W.
Qed.
End lin3xt2_walk.

Module lin3e766_turn.
Import lin3e41_tow lin3e108_end lin3e318_three lin3e323_base lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e659_bound
 lin3e664_prefix lin3e672_lean lin3e695_drop lin3e695_turn lin3e716_rear lin3e665_align lin3e20_zone lin3e34_tr lin3e227_upper lin3e551_read
 lin3e9_unit lin3e567_order lin3e672_budget lin3e695_edge lin3e558_quiet lin3e594_pass lin3e664_solid lin3e766_place lin3e766_lean.
Local Opaque tollL KR valueAt passGaps rowIn AP.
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
 destruct (landed_prefix d r u h V (before_toll d r u h V A U (proj2 E))
   (fun i I=>Long u i (le_n _) (Nat.lt_le_incl _ _ I))) as (Paid & Next).
 unfold spareRear. fold P. destruct (x<=?AP P)%Z eqn:Test.
 - apply Z.leb_le in Test.
   assert (Steps:paidSteps d r u (S h)).
   { intros i J. destruct (Nat.eq_dec i h) as [->|N];[|exact (Paid i ltac:(lia))].
     pose proof (floor_at d r u h V U) as B. fold x in B.
     split;[exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) B)|
       exact (Long u h (le_n _) (le_n _) (conj B Test))]. }
   destruct (slot_walk d r u h G T V Old U Steps Min Room) as (w & W & R).
   exists w,T. exact (conj W (conj Next R)).
 - apply Z.leb_gt in Test.
   pose proof (proj2 (aligned_drop d x Line (Dig u h (le_n _) (le_n _)) (conj Test (proj2 E)))) as Drop.
   exists (afterLean d r u h),(slotChild P x G (fall d x) T). split.
   + exact (lin3xt2_walk.slot_leanG d r u h (fall d x) G None None T V
       (lin3xt2_walk.wide_room P x G (proj1 (proj2 V)) Test Min ltac:(lia)) U Old Paid (conj Test (proj2 E)) Drop).
   + split;[exact Next|]. unfold afterLean. cbn [runsZ runsA runsB]. rewrite split_trail. reflexivity.
Qed.
End lin3e766_turn.
