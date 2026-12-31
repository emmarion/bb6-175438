(* 25 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d0_to_e18_cycle e108_to_xv8_fall e221_to_e308_gate e225_to_e226_exit e237_to_xx0_contact e270_to_e615_leaf e27_to_e38_up
 e305_to_e311_small e311_to_e525_entry e33_to_e108_tow e37_to_e127_toti e39_to_e311_floor e39_to_w48_pow e40_to_e273_merge e495_to_e498_short
 e516_to_e581_gate e53_to_e231_rear e558_to_e583_call e678_to_e695_band e9_to_e16_pi landing.
From L3 Require e137_to_e293_walk lin3e27_geo lin3e323_base lin3e8_arith lin3e93_sweep lin3e94_trunc lin3e9_inv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e567_order.
Import lin3e257_exit lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Transparent exitR.
Lemma marker_zero l c r : 2<=l -> exitR l c r 0=r.
Proof.
 intro L. unfold exitR. change (Z.of_nat 0%nat) with 0. rewrite !Z.pow_0_r,Z.mul_1_l,Z.div_1_r.
 apply exact_quotient;[lia|]. unfold vL. ring.
Qed.
End lin3e567_order.

Module lin3e573_order.
Import lin3e41_tow lin3e530_ledger lin3e570_row lin3e27_geo lin3e523_paid lin3e524_update lin3e555_order.
Local Open Scope nat_scope.
Definition valueAt d r := passAt (dlam d) (dkap d) r.
Definition capital d r := vL (dlam d) (dkap d) r.
Lemma mass_mark d r h j :
 LvD d -> j<=h ->
 (capital d (valueAt d r h j)=gainAt (dlam d) h j*capital d r)%Z.
Proof.
 intros D J. unfold capital,valueAt,passAt,inputAt,gainAt.
 rewrite exit_mass,scaled_mass by (exact (proj1 (proj2 D)) || lia). ring.
Qed.
Theorem mark_order d r u j v m :
 LvD d -> (0<=capital d r)%Z -> j<=u -> m<=v -> u<=v -> j<=m ->
 (valueAt d r u j<=valueAt d r v m)%Z.
Proof.
 intros D B J M H A. pose proof (proj1 (proj2 D)) as L.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ B (gain_order (dlam d) u j v m L H A)) as E.
 rewrite <-(mass_mark d r u j D J),<-(mass_mark d r v m D M) in E.
 unfold capital,vL in E. apply (proj2 (Z.mul_le_mono_pos_l _ _ (dlam d-1) ltac:(lia))).
 exact (proj2 (Z.add_le_mono_r _ _ _) E).
Qed.
Lemma row_order d r u v :
 LvD d -> (0<=capital d r)%Z -> u<=v -> (rowPrice d r u<=rowPrice d r v)%Z.
Proof.
 intros D B H. apply mark_order;try assumption;
   [pose proof (Nat.Div0.mul_div_le u 2)|pose proof (Nat.Div0.mul_div_le v 2)|apply Nat.div_le_mono];lia.
Qed.
End lin3e573_order.

Module lin3e573_land.
Import lin3e229_hit lin3e41_tow lin3e42_fast lin3e570_row lin3e570_block lin3e271_full.
Local Open Scope nat_scope.
(* Consecutive prices in one column determine the fee, starting
   at date zero for the first pair. The next price may be higher. *)
Lemma price_hit d r i x :
 let P:=dP d in let b:=rowPrice d r i in let c:=rowPrice d r (S i) in
 RegA P -> rowFund d r i -> rowFund d r (S i) ->
 hitValue P x (Z.of_N (train_cost P b c))=hitY P b c x.
Proof.
 intros P b c R F G. unfold b,c,P.
 rewrite (train_price d _ _ (proj1 F) (proj1 (price_bounds _ _ _ F))
   (proj1 (price_bounds _ _ _ G))). exact (hit_closed _ _ _ _ (proj1 R)).
Qed.
End lin3e573_land.

Module lin3e583_nine.
Import lin3e227_upper lin3e299_loose lin3e230_cost lin3e288_reserve lin3e297_threshold lin3e525_tick lin3e20_zone lin3e41_tow lin3e42_fast
 lin3e560_gap lin3e570_row lin3e570_slots lin3e570_block lin3e570_chain lin3e572_start lin3e572_short lin3e572_nine lin3e583_pass lin3e583_lift
 lin3e583_four lin3e93_sweep.
Local Open Scope nat_scope.
(* What a row of width C receives as its first balance u when the amount v
   comes back to its parent: v, less at most 9*4^(C+1). It pays the toll. *)
Definition seeds C v u :=
 (p4 C<=u-tollL C<=Z.of_nat v /\ Z.of_nat v-9*p4 (S C)<=u<Z.of_nat v)%Z.
(* Every amount from 4^(C+4) on opens the gate to the next row. *)
Lemma gate d r h v : let P:=dP d in let C:=Pnx P in
 RegA P -> fourFund d r h -> (64*p4 (S C)<=Z.of_nat (v+2))%Z ->
 routeGate d r h (N.of_nat v) /\ seeds C v (sentAt d r h (N.of_nat v)).
Proof.
 intros P C R [F L] V.
 pose proof (saved_interval P (rowPrice d r (h+3)) (feeAt d r h) _ _ (N.of_nat v) R
    (price_cap d r h (F h ltac:(lia))) (price_cap d r (S h) (F (S h) ltac:(lia))) L) as M.
 cbv zeta in M. fold C in M. change (further P (rowPrice d r (h+3)) (feeAt d r h) (save P (N.of_nat v) (rowPrice d r h) (rowPrice d r (S h)))) with (sentAt d r h (N.of_nat v)) in M.
 pose proof (toll_room C (proj2 (proj2 R))). pose proof (proj2 (costs_positive C (proj2 (proj2 R)))).
 pose proof (fourS C). pose proof (four_pos C).
 rewrite nat_N_Z in M. split;[split;[exact (four_calls _ _ _ R (conj F L))|]|unfold seeds;lia].
 change (4*Z.of_nat (S (Pnx P))<=thirdGap P (save P (N.of_nat v) (rowPrice d r h) (rowPrice d r (S h))))%Z.
 fold C. pose proof (e137_to_e293_walk.lin3e137_cnt.pow4_lin (S C)) as W. rewrite <-p4_eq in W. lia.
Qed.
(* The amount v returns into the row at its date five. Four more visits start
   the next row, whatever the amount came from. *)
Theorem birth d r row v : let P:=dP d in let C:=Pnx P in
 RegA P -> fourFund d r 5 ->
 lin3e38_up.rsOf row=rowList d r 4 -> lin3e526_stop.shortPath d row (rowIn d r 4) -> (64*p4 (S C)<=Z.of_nat (v+2))%Z ->
 exists z u,seeds C v u /\ climbs P (rowIn d r) 5 4 [lin3e34_tr.lvOf P (lin3e281_clear.empty_row d (rowIn d r 4) row (N.of_nat (v+2)))] z /\
   overRow d r 0 z (singleton C u).
Proof.
 intros P C R Pay L Sh V. destruct (gate d r 5 v R Pay V) as (Gate & Seed).
 pose proof (short_slots d r 4 row (N.of_nat (v+2)) (3+S C) R eq_refl L Sh
    ltac:(unfold C,Pnx;fold P;lia) ltac:(rewrite p4plus,nat_N_Z;exact V)) as E.
 replace (N.of_nat (v+2)-2)%N with (N.of_nat v) in E by lia.
 destruct (route_four d r 5 _ _ [] _ R eq_refl Gate E (new_rise P _ (Z.le_trans _ _ _ (Z.lt_le_incl _ _ (four_pos _)) (proj1 (proj1 Seed))))) as (z & Climb & Over).
 exists z,(sentAt d r 5 (N.of_nat v)). split;[exact Seed|]. split;[exact Climb|].
 unfold overRow. rewrite <-kept_gap by exact (proj1 (proj2 (proj1 (proj1 Pay 5 ltac:(lia))))). exact Over.
Qed.
End lin3e583_nine.

Module lin3e594_prefix.
Import lin3e11_inv lin3e41_tow lin3e530_ledger.
Local Open Scope nat_scope.
Definition saved d r u j := ledger (dlam d) (dkap d) r u j.
Definition passGaps d r u j := gapsOf (dP d) (saved d r u j).
End lin3e594_prefix.

Module lin3e659_bound.
Import lin3e41_tow lin3e573_order lin3e9_unit lin3e653_find.
Local Open Scope nat_scope.
Definition wideMarker d r u :=
 boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2).
End lin3e659_bound.

Module lin3e664_solid.
Import lin3e530_ledger lin3e594_prefix lin3e94_trunc.
Local Open Scope nat_scope.
Lemma saved_first d r u m j : j<=m -> firstn j (saved d r u m)=saved d r u j.
Proof. intro J. unfold saved,ledger. rewrite firstn_map,firstn_seq94 by exact J. reflexivity. Qed.
End lin3e664_solid.

Module lin3e664_prefix.
Import lin3e9_unit lin3e41_tow lin3e530_ledger lin3e573_order lin3e653_find lin3e659_bound lin3e38_sz lin3e567_order.
Local Open Scope nat_scope.
Definition viable d r :=
 LvD d /\ RegSz (dP d) /\ (0<=capital d r /\ dlo d<=r)%Z.
Lemma floor_at d r C i :
 viable d r -> i<=C -> (dlo d<=valueAt d r C i)%Z.
Proof.
 intros (D & A & B & R) L.
 pose proof (mark_order d r 0 0 C i D B ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as V.
 unfold valueAt,passAt in V. rewrite marker_zero in V by exact (proj1 (proj2 D)).
 exact (Z.le_trans _ _ _ R V).
Qed.
Lemma usable d r u :
 let h:=wideMarker d r u in
 viable d r -> h<=u/2 /\
 (forall i,i<h -> (dlo d<=valueAt d r u i<=AP (dP d))%Z).
Proof.
 intros h V.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (J & _ & G).
 fold (wideMarker d r u) in J,G. fold h in J,G.
 assert (Offer:forall i,i<h -> (dlo d<=valueAt d r u i<=AP (dP d))%Z).
 { intros i I. split;[|apply Z.leb_le,G,I].
   exact (floor_at d r u i V ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)). }
 exact (conj J Offer).
Qed.
Definition permit d r u :=
 forall i,i<wideMarker d r u -> Lands (dP d) (valueAt d r u i).
End lin3e664_prefix.

Module lin3e318_ratio.
Import lin3e9_unit lin3e38_sz lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma toll_ratio P :
 RegSz P ->
 let M:=(4^Z.of_nat P-(12*Z.of_nat P+16))/4 in
 0<=M /\ M<=AP P /\ AP P<tollL P /\ tollL P<=50*M.
Proof.
 intros R M. pose proof (proj1 R) as H.
 pose proof (lin3e38_lvk.p4_lin P ltac:(lia)).
 pose proof (L_A P R). unfold M. rewrite (AP_R P R),(UK_R P R). lia.
Qed.
End lin3e318_ratio.

Module lin3e318_three.
Import lin3e41_tow lin3e9_unit lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition rapid d :=
 16<=dlam d /\ 0<=dkap d /\ 0<=dM d /\ dM d<=AP (dP d) /\
 AP (dP d)<tollL (dP d) /\ tollL (dP d)<=50*dM d.
End lin3e318_three.

Module lin3e586_gain.
Import lin3e27_geo.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition ceiling P := (4^Z.of_nat P-(12*Z.of_nat P+16))/4.
Lemma price_order l c x y :
 2<=l -> (x<=y <-> vL l c x<=vL l c y).
Proof.
 intro H. unfold vL. rewrite <-Z.add_le_mono_r,<-Z.mul_le_mono_pos_l by lia. reflexivity.
Qed.
Lemma price_strict l c x y :
 2<=l -> (x<=y <-> vL l c x<vL l c (y+1)).
Proof.
 intro H. unfold vL. rewrite <-Z.add_lt_mono_r,<-Z.mul_lt_mono_pos_l by lia. lia.
Qed.
End lin3e586_gain.

Module lin3e598_upper.
Import lin3e27_geo lin3e302_positive lin3e566_weight.
Local Open Scope Z_scope.
Lemma child_positive P l V : 2<=l -> 0<V -> 0<childWeight P l V.
Proof.
 intros L B. unfold childWeight. apply Z.mul_pos_pos;[apply factor_pos;lia|].
 apply Z.mul_pos_pos;[unfold muL;lia|]. apply Z.mul_pos_pos;[apply Z.pow_pos_nonneg;lia|exact B].
Qed.
End lin3e598_upper.

Module lin3e657_gap.
Import lin3e41_tow lin3e573_order lin3e9_unit.
Local Open Scope nat_scope.
Local Opaque valueAt KR.
Definition gapAt d r u i := Z.to_N (KR (dP d)+4-3*valueAt d r (u-1) i).
End lin3e657_gap.

Module lin3e672_lean.
Import lin3e525_tick.
Local Open Scope nat_scope.
Definition walks := lin3e673_carry.walks.
End lin3e672_lean.

Module lin3e665_align.
Import lin3e9_unit lin3e41_tow lin3e573_order lin3e27_geo lin3e555_order.
Local Open Scope nat_scope.
Definition durable d r u :=
 forall v i,u<=v -> i<=u/2 -> (dlo d<=valueAt d r v i<=AP (dP d))%Z ->
 Lands (dP d) (valueAt d r v i).
Lemma aged_mark d r v i :
 LvD d -> i<=v ->
 (valueAt d r (S v) i=dlam d*valueAt d r v i+dkap d)%Z.
Proof.
 intros D I.
 assert (E:(capital d (valueAt d r (S v) i)=dlam d*capital d (valueAt d r v i))%Z).
 { rewrite !mass_mark by (exact D || lia). unfold gainAt.
   replace (S v-i) with (S (v-i)) by lia.
   rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring. }
 pose proof (proj1 (proj2 D)) as L. unfold capital,vL in E.
 apply (Z.mul_reg_l _ _ (dlam d-1) ltac:(lia)). nia.
Qed.
End lin3e665_align.

Module lin3e672_budget.
Import lin3e9_unit lin3e227_upper lin3e38_sz.
Local Open Scope nat_scope.
Lemma two_landings P :
 RegSz P -> (0<AP P /\ tollL P<=2*AP P)%Z.
Proof.
 intro A. pose proof (L_A P A). pose proof (n_A P A). pose proof (proj1 A).
 rewrite (AP_R P A),(UK_R P A). lia.
Qed.
End lin3e672_budget.

Module lin3e729_slots.
Import List lin3e20_zone lin3e257_budget.
Definition slotRuns P (v:slot) T :=
 let '(G,a,b):=v in trailRuns [G] (runsA P a (runsB P b T)).
End lin3e729_slots.

Module lin3e675_drop.
Import lin3e9_unit lin3e9_inv lin3e227_upper lin3e41_tow lin3e570_row lin3e530_ledger lin3e573_order lin3e594_prefix lin3e108_end lin3e108_tow
 lin3e672_lean lin3e729_slots lin3e544_head lin3e8_arith lin3e11_inv lin3e40_cross lin3e103_asc lin3e30_carry lin3e34_tr lin3e525_tick lin3e20_zone
 lin3e323_base.
Local Open Scope nat_scope.
Local Opaque UKg AP.
Local Transparent passGaps.
(* One visit of a row of size P that reads r and keeps the prices rs. The
   visit asks for solid gaps and for a landing at every price but the
   last. No table, no window and no residue enters. *)
Definition walked P r rs := solid P rs /\ Forall (Lands P) (removelast (newL P r rs)).
(* The visit turns the tape A behind the old markers into the tape B
   behind the rewritten ones. *)
Definition rowTurn P r rs A B :=
 walks P r [] (trailRuns (gapsOf P rs) A) [] (trailRuns (gapsOf P (removelast (newL P r rs))) B).
Lemma walked_cross P r rs : walked P r rs ->
 CrossG P r (gapsOf P rs) /\ trR (KR P) r (map gz (gapsOf P rs))=newL P r rs.
Proof.
 intros [S0 L]. destruct (lin3e525_pass.gap_data P rs S0) as [E Big].
 unfold CrossG. rewrite E. split;[split;[exact Big|exact L]|reflexivity].
Qed.
(* A visit found with other cuts of the two tapes. *)
Lemma flat_turn P r rs G a b T w Y B :
 walks P r [(gapsOf P rs++[G],a,b)] T w Y ->
 runsZ P w Y=trailRuns (gapsOf P (removelast (newL P r rs))) B ->
 rowTurn P r rs (slotRuns P (G,a,b) T) B.
Proof.
 intros H E. unfold rowTurn. rewrite <-E. intros X Y0. specialize (H X Y0).
 unfold AscW,AscWR,WalkResult,denZ in *. cbn [runsZ slotRuns] in *. rewrite split_trail in H. exact H.
Qed.
(* A price from the toll on leaves the rest of the price as a fee. *)
Theorem toll_turn P r rs T : let x:=lastPaid P r rs in
 2<=P -> walked P r rs -> (0<=tollL P<=x)%Z ->
 rowTurn P r rs T (trailRuns [sixGap P] (runsA P (Some (Z.to_N (x-tollL P))) T)).
Proof.
 intros x HP W Pay X Y. destruct (walked_cross _ _ _ W) as [C E].
 pose proof (ascV_placeG P X r _ None [] HP C) as A. cbv zeta in A.
 rewrite <-trR_last,E,<-(KR_KU P ltac:(lia)) in A. change (last (newL P r rs) 0%Z) with x in A.
 specialize (A ltac:(lia) ltac:(lia)).
 pose proof (ascV_W _ _ _ _ _ _ A Y T) as B.
 unfold AscW,AscWR,WalkResult,denZ in *. cbn [runsZ] in *. rewrite !split_trail in B. exact B.
Qed.
(* Below the toll the train may land at a smaller size K. The descent
   consumes exactly four times the deficit plus twelve. The same walk
   works on a plain gap, a held fee or a saved word. *)
Definition dropAt P x K := 2<=K<P /\ Lands K (UKg K-(UKg P-x)).
Definition leanRearG P (x:Z) H K a b R :=
 let D:=(tollL P-x)%Z in
 lin3e108_l1.leanRuns K (P-K-1) (Z.to_N (3*D+14)) (Z.to_N (Z.of_N H-4*D-12)) (runsA P a (runsB P b R)).
Definition lean_room P x G :=
 (4*(tollL P-x)+12<=Z.of_N G)%Z.
Theorem lean_turn P r rs K G a b T : let x:=lastPaid P r rs in
 walked P r rs -> (0<=x)%Z -> dropAt P x K -> lean_room P x G ->
 rowTurn P r rs (slotRuns P (G,a,b) T) (trailRuns [sixGap P] (leanRearG P x G K a b T)).
Proof.
 intros x W X0 [KP Land] Room. destruct (walked_cross _ _ _ W) as [C E].
 apply (flat_turn P r rs G a b T [(gapsOf P (removelast (newL P r rs))++[sixGap P],None,None)] (leanRearG P x G K a b T)).
 - intros X Y. pose proof (ascW_lean P K (P-K-1) X r Y _ G [] a b [] T (proj1 KP) ltac:(lia) C) as A. cbv zeta in A.
   rewrite <-trR_last,E in A. change (last (newL P r rs) 0%Z) with x in A.
   unfold lean_room in Room. specialize (A X0 Land ltac:(lia)).
   rewrite <-(KR_KU P ltac:(lia)) in A. exact A.
 - cbn [runsZ]. rewrite split_trail. reflexivity.
Qed.
(* With room in the slot the last price merges into it, and the slot
   passes to its next phase. At a bare gap the visit saves one more
   marker first. *)
Theorem quiet_turn P lo r rs G a b T : let x:=lastPaid P r rs in
 shortScan P lo r rs -> slotRoom P x G a b ->
 rowTurn P r rs (slotRuns P (G,a,b) T)
  (trailRuns (match a with None=>[Z.to_N (KR P+4-3*x)] | Some _=>[] end) (slotRuns P (nextSlot P x (G,a,b)) T)).
Proof.
 intros x Scan Room. eapply (flat_turn P r rs G a b T _ T).
 - intros X Y. exact (ascV_W _ _ _ _ _ _ (row_step P lo r rs G a b [] Scan Room X) Y T).
 - unfold visitSlot. fold x. destruct a as [g|];[destruct Room as (-> & _)|];
     cbn [nextSlot nextList lin3e34_tr.lvOf runsZ trailRuns slotRuns].
   + rewrite split_trail. reflexivity.
   + rewrite (app_removelast_last 0%Z (l:=newL P r rs)) at 1 by apply lin3e9_inv.trR_ne.
     unfold gapsOf. rewrite map_app,!split_trail. reflexivity.
Qed.
(* The row of an entry d at the date u, cut at its marker h. *)
Lemma saved_next d r u h : let P:=dP d in let a:=rowIn d r u in let rs:=saved d r u h in
 LvD d -> h<=u -> lastPaid P a rs=valueAt d r u h /\ removelast (newL P a rs)=saved d r (S u) h.
Proof.
 intros P a rs D H. pose proof (proj1 (proj2 D)) as L.
 exact (conj (last_ledger _ _ _ L u h P H) (drop_ledger _ _ _ L u h P H)).
Qed.
End lin3e675_drop.

Module lin3e652_bound.
Import lin3e530_ledger lin3e573_order lin3e41_tow lin3e664_prefix lin3e665_align lin3e318_three.
Local Open Scope nat_scope.
Lemma adjacent d r u j :
 LvD d -> j<u ->
 (valueAt d r u (S j)=4*valueAt d r u j-3*valueAt d r (u-1) j)%Z.
Proof.
 intros D J. pose proof (advance_tagged (dlam d) (dkap d) r (proj1 (proj2 D)) u j J) as H.
 unfold tagged in H. replace (S u-1) with u in H by lia. exact H.
Qed.
(* One visit multiplies every old price by at least sixteen.
   Each move to the preceding marker costs at most a factor of four. *)
Lemma advance_money d r u h :
 viable d r -> rapid d -> h<=u ->
 (valueAt d r u h<=valueAt d r (S u) (h-2))%Z.
Proof.
 intros V (G & K & _) H. pose proof (proj1 V) as D.
 assert (Pos:forall v i,i<=v -> (0<=valueAt d r v i)%Z).
 { intros v i I. exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 D))) (floor_at d r v i V I)). }
 assert (Step:forall j,j<=u -> (valueAt d r u j<=4*valueAt d r u (j-1))%Z).
 { intros [|j] J.
   - pose proof (Pos u 0 J). change (0-1) with 0. lia.
   - rewrite adjacent by assumption. replace (S j-1) with j by lia.
     pose proof (Pos (u-1) j ltac:(lia)). lia. }
 pose proof (Step h H). pose proof (Step (h-1) ltac:(lia)) as Twice.
 replace (h-1-1) with (h-2) in Twice by lia.
 rewrite aged_mark by (exact D||lia). pose proof (Pos u (h-2) ltac:(lia)). nia.
Qed.
End lin3e652_bound.

Module lin3e663_drift.
Import lin3e41_tow lin3e573_order lin3e9_unit lin3e653_find lin3e659_bound lin3e652_bound lin3e664_prefix lin3e318_three.
Local Open Scope nat_scope.
Definition forced d r u :=
 (AP (dP d)<valueAt d r u (wideMarker d r u))%Z.
Lemma reached_bar d r u j :
 j<=u/2 -> (AP (dP d)<valueAt d r u j)%Z ->
 forced d r u /\ wideMarker d r u<=j.
Proof.
 intros J X. destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2))
  as (L & E & Good). fold (wideMarker d r u) in L,E,Good.
 assert (M:wideMarker d r u<=j).
 { destruct (le_dec (wideMarker d r u) j);[assumption|].
   pose proof (Good j ltac:(lia)) as H. apply Z.leb_le in H. lia. }
 split;[|exact M]. unfold forced.
 destruct E as [E|E];[replace (wideMarker d r u) with j by lia;exact X|apply Z.leb_gt;exact E].
Qed.
Theorem next_bar d r u :
 viable d r -> rapid d -> forced d r u ->
 forced d r (S u) /\ wideMarker d r (S u)<=wideMarker d r u-2.
Proof.
 intros V A X. pose proof (proj1 (usable d r u V)) as M.
 pose proof (Nat.Div0.mul_div_le u 2).
 apply reached_bar;[pose proof (Nat.Div0.div_le_mono u (S u) 2 ltac:(lia));lia|].
 exact (Z.lt_le_trans _ _ _ X (advance_money d r u (wideMarker d r u) V A ltac:(lia))).
Qed.
Theorem drift d r u t :
 viable d r -> rapid d -> forced d r u ->
 forced d r (u+t) /\ wideMarker d r (u+t)<=wideMarker d r u-2*t.
Proof.
 intros V A X. induction t as [|t [F T]].
 - rewrite Nat.add_0_r,Nat.mul_0_r,Nat.sub_0_r. exact (conj X (le_n _)).
 - rewrite Nat.add_succ_r. destruct (next_bar _ _ _ V A F) as [G B]. split;[exact G|lia].
Qed.
End lin3e663_drift.

Module lin3e664_head.
Import lin3e41_tow lin3e573_order lin3e659_bound lin3e227_upper.
Local Open Scope nat_scope.
Definition pays d r u := (tollL (dP d)<=valueAt d r u (wideMarker d r u))%Z.
End lin3e664_head.

Module lin3e675_zero.
Import lin3e664_prefix lin3e664_head lin3e665_align lin3e659_bound lin3e318_three lin3e663_drift lin3e672_budget.
Local Open Scope nat_scope.
Local Transparent pays.
Definition fitsRow d r u a :=
 let h:=wideMarker d r u in h<a \/ (h<=a /\ pays d r u).
Lemma next_fits d r u :
 viable d r -> rapid d -> forced d r u ->
 fitsRow d r (S u) (wideMarker d r u).
Proof.
 intros V A F. pose proof (proj2 (next_bar d r u V A F)) as J.
 unfold fitsRow. destruct (Nat.eq_dec (wideMarker d r u) 0) as [E|N];[|left;lia].
 right. split;[lia|]. assert (Z0:wideMarker d r (S u)=0) by lia.
 unfold forced in F. rewrite E in F. unfold pays. rewrite Z0.
 rewrite (aged_mark d r u 0 (proj1 V) ltac:(lia)).
 pose proof (two_landings _ (proj1 (proj2 V))). destruct A as (G & K & _). nia.
Qed.
End lin3e675_zero.

Module lin3e716_rear.
Import lin3e20_zone lin3e41_tow lin3e108_end lin3e227_upper lin3e323_base lin3e525_tick lin3e573_order lin3e594_prefix lin3e11_inv lin3e659_bound
 lin3e664_solid lin3e675_drop lin3e657_gap lin3e678_scale.
Local Open Scope nat_scope.
Local Opaque wideMarker valueAt dropScale tollL.
Definition remainderAt d r u m j B :=
 trailRuns (skipn j (passGaps d r u m)) B.
Lemma cut_row d r u m j B : j<=m ->
 trailRuns (passGaps d r u m) B=trailRuns (passGaps d r u j) (remainderAt d r u m j B).
Proof.
 intro J. unfold remainderAt,passGaps. rewrite <-split_trail,<-(saved_first d r u m j J).
 unfold gapsOf. rewrite <-firstn_map,firstn_skipn. reflexivity.
Qed.
Definition fall d x := dropScale (UKg (dP d)-x).
Definition putRear d r u m B :=
 let h:=wideMarker d r u in let x:=valueAt d r u h in
  trailRuns [sixGap (dP d)]
   (if Z.leb (tollL (dP d)) x then runsA (dP d) (Some (Z.to_N (x-tollL (dP d)))) (remainderAt d r u m h B)
    else leanRearG (dP d) x (gapAt d r u h) (fall d x) None None (remainderAt d r u m (S h) B)).
End lin3e716_rear.

Module lin3e672_return.
Import lin3e530_ledger lin3e594_prefix lin3e11_inv lin3e657_gap.
Local Open Scope nat_scope.
Lemma pass_more d r u h :
 passGaps d r u (S h)=passGaps d r u h++[gapAt d r u h].
Proof.
 unfold passGaps,saved,ledger,tagged,gapsOf.
 rewrite seq_S,!map_app. reflexivity.
Qed.
End lin3e672_return.



Module lin3i23_rows.
Import lin3e39_inst lin3e311_kappa lin3e550_scale lin3e305_room.
Local Open Scope Z_scope.
(* The offset costs at most a sixteenth of a scale. This one
   induction covers both the price test and the jump between rows. *)
Lemma small_offset k i : (4<=k)%nat -> 16*kapT k i<=row_scale k i.
Proof.
 intro K. induction i as [|i IH];[exact (root_constant k ltac:(lia))|].
 apply next_constant;[lia|]. pose proof (kap_all k i ltac:(lia)). lia.
Qed.
Lemma all_constant k i : (4<=k)%nat -> kapT k i<=row_scale k i.
Proof.
 intro K. pose proof (small_offset k i K). pose proof (kap_all k i ltac:(lia)). lia.
Qed.
End lin3i23_rows.
