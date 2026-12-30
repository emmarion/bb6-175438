(* 39 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory.
From L3 Require Import c7_to_e531_head d0_to_e18_cycle e0_to_e0_fastphi e108_to_xv8_fall e15_to_e17_bval e206_to_e482_bill e210_to_e690_price
 e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e237_to_xx0_contact e252_to_e620_drop e270_to_e615_leaf e272_to_e424_suffix e27_to_e38_up
 e305_to_e311_small e306_to_e534_residue e311_to_e525_entry e33_to_e108_tow e33_to_e509_amount e37_to_e127_toti e38_to_e239_charge e39_to_e311_floor
 e39_to_w48_pow e40_to_e273_merge e481_to_e597_fixed e482_to_e575_prices e494_to_h10_route e495_to_e498_short e508_to_e510_size e516_to_e581_gate
 e53_to_e231_rear e540_to_e559_prefix e558_to_e583_call e678_to_e695_band e83_to_e105_model e89_to_e493_accept e9_to_e16_pi.
From L3 Require lin3e323_base lin3e476_step.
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
Import lin3e229_hit lin3e41_tow lin3e42_fast lin3e570_row lin3e570_block lin3e271_full lin3e581_paid.
Local Open Scope nat_scope.
(* Consecutive prices in one column determine the fee, starting
   at date zero for the first pair. The next price may be higher. *)
Definition priceAccepts d r i x :=
 let P:=dP d in let y:=hitY P (rowPrice d r i) (rowPrice d r (S i)) x in
 (0<=y)%Z -> accepts P y.
Lemma price_hit d r i x :
 let P:=dP d in let b:=rowPrice d r i in let c:=rowPrice d r (S i) in
 RegA P -> rowFund d r i -> rowFund d r (S i) ->
 hitValue P x (Z.of_N (train_cost P b c))=hitY P b c x.
Proof.
 intros P b c R F G. unfold b,c,P.
 rewrite (train_price d _ _ (proj1 (proj1 F)) (proj1 (price_bounds _ _ _ F))
   (proj1 (price_bounds _ _ _ G))). exact (hit_closed _ _ _ _ (proj1 R)).
Qed.
End lin3e573_land.

Module lin3e583_five.
Import lin3e20_zone lin3e34_tr lin3e536_flow lin3e41_tow lin3e42_fast lin3e537_cross lin3e521_scale lin3e558_quiet lin3e560_gap lin3e570_row
 lin3e570_lift lin3e572_start lin3e583_pass lin3e583_four lin3e526_stop lin3e529_rows lin3e529_join lin3e564_small lin3e582_cap lin3e582_flow.
Local Open Scope nat_scope.
Lemma route_first fees d r p v :
 let P:=dP d in let u:=contactHeight fees p in let t:=dbHeight P u in
 RegA P -> spacing P p -> loneAdmission d r -> initialBill d r -> narrowSeed P v ->
 lin3e560_bank.contactReady fees P p r v ->
 exists row,rowPlan fees P (rowIn d r) 0 4 false u (singleton P v) true t [lvOf P row] /\
   lin3e38_up.rsOf row=rowList d r 4 /\ shortPath d [] row [] (rowIn d r 4).
Proof.
 intros P u t R S0 A F N C.
 destruct (row_contact fees d r p v R S0 A N C) as [B Pr].
 set (y:=Z.to_nat (contactFee fees P p r v)) in *.
 destruct (first_exit fees d r p y t R S0 F (proj2 C) Pr) as [W T].
 exists (fourthRow d r y). split;[|exact (conj eq_refl T)].
 exact (plan_join fees _ _ 0 1 3 _ _ _ _ _ _ _ _ _ B W).
Qed.
End lin3e583_five.

Module lin3e583_nine.
Import lin3e20_zone lin3e213_train lin3e229_hit lin3e230_cost lin3e536_flow lin3e41_tow lin3e42_fast lin3e537_cross lin3e521_scale lin3e560_gap
 lin3e570_row lin3e570_slots lin3e570_block lin3e570_chain lin3e572_start lin3e572_short lin3e566_core lin3e572_nine lin3e582_flow lin3e583_pass
 lin3e583_lift lin3e583_block lin3e583_four lin3e583_five lin3e93_sweep.
Local Open Scope nat_scope.
(* The short exit and the direct payment at date three both open
   the same child. Only their proofs of the input band differ. *)
Lemma narrow_gate d r h G :
 let P:=dP d in let C:=Pnx P in let u:=sentAt d r h G in
 RegA P -> fourFund d r h -> seedBand C G ->
 routeGate d r h G /\ narrowSeed C u /\ (p4 C<=u-lin3e227_upper.tollL C)%Z.
Proof.
 intros P C u R [F L] T.
 destruct (narrow_return P (rowPrice d r (h+3)) (feeAt d r h) _ _ G R
    (price_cap d r h (F h ltac:(lia))) (price_cap d r (S h) (F (S h) ltac:(lia))) L T) as [Low Band].
 exact (conj (conj (conj F L) Low) Band).
Qed.
Theorem birth_four fees d r G w a p :
 let P:=dP d in let u:=sentAt d r 5 G in
 RegA P -> routePaid d r 0 -> routeGate d r 5 G ->
 (4100<=u-lin3e227_upper.tollL (Pnx P))%Z -> lin3e570_lift.emptySlots d r 5 G w [] ->
 exists z,rowPlan fees P (rowIn d r) 5 4 a p w a p z /\
   overRow d r 0 z (singleton (Pnx P) u).
Proof.
 intros P u R Pay G0 Toll E.
 unfold overRow. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv d r 0 Pay))).
 exact (route_four fees d r 5 G w a p [] a p _ R eq_refl G0 E
   (ascendAt fees _ _ _ _ _ _ (new_rise P u R Toll))).
Qed.

(* A larger token takes the same four visits, with a different
   interval for the child’s first balance. *)
Import lin3e614_save lin3e34_tr.
Theorem birth_large fees d r row a b :
 let P:=dP d in let u:=sentAt d r 5 (a-2) in
 let w:=[lvOf P (lin3e281_clear.empty_row d (rowIn d r 4) row a)] in
 RegA P -> routePaid d r 0 ->
 lin3e38_up.rsOf row=rowList d r 4 -> lin3e526_stop.shortPath d [] row [] (rowIn d r 4) ->
 largeToken P a ->
 largeEntry (Pnx P) u /\
 exists z,rowPlan fees P (rowIn d r) 5 4 b 0 w b 0 z /\
   overRow d r 0 z (singleton (Pnx P) u).
Proof.
 intros P u w R Pay L Sh T.
 pose proof (short_slots d r 4 row a (Pnx P+Pnx P+7) R eq_refl L Sh
    ltac:(unfold P,Pnx;lia) (proj1 T)) as E.
 destruct (long_gate d r a R Pay T) as (Gate & Toll & Band).
 split;[exact Band|]. exact (birth_four fees d r (a-2) w b 0 R Pay Gate Toll E).
Qed.

End lin3e583_nine.

Module lin3e584_row.
Import lin3e42_fast lin3e267_class lin3e38_lvl lin3e270_range lin3e35_kap lin3e40_w3 lin3e40_x lin3e39_ncfz.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition rowIndex z := S (S z).
Definition profile k z := descriptor k (rowIndex z).
End lin3e584_row.

Module lin3e584_plan.
Import lin3e41_tow lin3e267_class lin3e521_scale lin3e584_row.
Local Open Scope nat_scope.
(* Heights start at the first child. The contact is two rows higher. *)
Fixpoint ordinaryHeight k j :=
 match j with
 | 0=>lin3e476_step.jump_at k
 | S i=>dvHeight (dP (descriptor k i)) (ordinaryHeight k i)
 end.
Definition altitude k z := ordinaryHeight k (rowIndex z).
End lin3e584_plan.

Module lin3e594_prefix.
Import lin3e11_inv lin3e41_tow lin3e530_ledger.
Local Open Scope nat_scope.
Definition saved d r u j := ledger (dlam d) (dkap d) r u j.
Definition passGaps d r u j := gapsOf (dP d) (saved d r u j).
End lin3e594_prefix.

Module lin3e594_pass.
Import lin3e15_ucls lin3e41_tow lin3e573_order.
Local Open Scope nat_scope.
Definition paidSteps d r u j :=
 forall i,i<j -> let x:=valueAt d r u i in
 (0<=x)%Z /\ LandG (dcl d) (dP d) (Z.to_N x).
End lin3e594_pass.

Module lin3e659_bound.
Import lin3e41_tow lin3e573_order lin3e9_unit lin3e653_find.
Local Open Scope nat_scope.
Definition wideMarker d r u :=
 boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2).
End lin3e659_bound.

Module lin3e661_place.
Import lin3e41_tow lin3e34_tr lin3e573_order lin3e525_tick lin3e227_upper.
Local Open Scope nat_scope.
Definition installed d r u j :=
 let P:=dP d in let x:=valueAt d r u j in
 lvOf P (map (valueAt d r u) (seq 0 j),sixGap P,Some (Z.to_N (x-tollL P)),None).
End lin3e661_place.

Module lin3e664_solid.
Import lin3e8_arith lin3e9_unit lin3e9_inv lin3e11_inv lin3e15_cross lin3e34_tr lin3e41_tow lin3e530_ledger lin3e570_row lin3e573_order
 lin3e594_prefix lin3e594_pass lin3e544_head lin3e94_trunc.
Local Open Scope nat_scope.
Definition intact d r u j := solid (dP d) (saved d r u j).
Lemma take_intact d r u m j :
 j<=m -> intact d r u m ->
 intact d r u j /\ firstn j (passGaps d r u m)=passGaps d r u j.
Proof.
 intros J X. assert (E:firstn j (saved d r u m)=saved d r u j).
 { unfold saved,ledger. rewrite firstn_map,firstn_seq94 by exact J. reflexivity. }
 split.
 - unfold intact,solid in *. rewrite <-E. rewrite <-(firstn_skipn j _) in X.
   exact (proj1 (proj1 (Forall_app _ _ _) X)).
 - unfold passGaps,gapsOf. rewrite firstn_map,E. reflexivity.
Qed.
Lemma solid_gaps d r u j :
 LvD d -> intact d r u j ->
 map gz (passGaps d r u j)=map (gOut (KR (dP d))) (saved d r u j) /\
 Forall (fun g=>(4096<=g)%N) (passGaps d r u j).
Proof.
 intros _ W. exact (lin3e525_pass.gap_data _ _ W).
Qed.
Lemma solid_record d r u j :
 LvD d -> intact d r u j -> j<=u ->
 let P:=dP d in let a:=rowIn d r u in let gs:=map gz (passGaps d r u j) in
 rAt (KR P) a gs=valueAt d r u j /\
 removelast (trR (KR P) a gs)=map (valueAt d r u) (seq 0 j).
Proof.
 intros D R H P a gs. unfold gs. rewrite (proj1 (solid_gaps _ _ _ _ D R)).
 change (rAt (KR P) a (map (gOut (KR P)) (saved d r u j))=valueAt d r u j /\
  removelast (newL P a (saved d r u j))=map (valueAt d r u) (seq 0 j)).
 rewrite <-(trR_last (KR P) _ _). unfold a,saved,rowIn.
 split.
 - exact (last_ledger _ _ _ (proj1 (proj2 D)) u j P H).
 - rewrite drop_ledger by (exact (proj1 (proj2 D)) || exact H).
   unfold ledger,tagged. replace (S u-1) with u by lia. reflexivity.
Qed.
Theorem solid_pass d r u j :
 LvD d -> intact d r u j -> j<=u -> paidSteps d r u j ->
 CrossG (dcl d) (dP d) (rowIn d r u) (passGaps d r u j).
Proof.
 intros D R H W. split;[exact (proj2 (solid_gaps _ _ _ _ D R))|].
 rewrite (proj2 (solid_record _ _ _ _ D R H)).
 rewrite Forall_map,Forall_forall. intros i J. apply in_seq in J. apply W. lia.
Qed.
End lin3e664_solid.

Module lin3e664_prefix.
Import lin3e9_unit lin3e9_inv lin3e15_ucls lin3e41_tow lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e594_pass lin3e544_head
 lin3e653_find lin3e659_bound lin3e316_wide lin3e38_sz lin3e577_tick lin3e40_cross lin3e227_upper lin3e661_place lin3e664_solid lin3e567_order.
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
(* Prices for a saved prefix have two uses. They bound every rewritten
   gap and, with a landing law, give the walk through the prefix. *)
Lemma intact_prefix d r u h :
 viable d r -> (forall i,i<h -> (dlo d<=valueAt d r u i<=AP (dP d))%Z) ->
 intact d r (S u) h.
Proof.
 intros (_ & A & _) Offer.
 unfold intact,solid,saved,ledger,tagged. replace (S u-1) with u by lia.
 rewrite Forall_map,Forall_forall. intros i I. apply in_seq in I.
 pose proof (proj2 (proj2 (wide_bounds _ A))).
 pose proof (Offer i ltac:(lia)) as L. unfold valueAt in L. lia.
Qed.
Lemma landed_prefix d r u h :
 viable d r -> (forall i,i<h -> (dlo d<=valueAt d r u i<=AP (dP d))%Z) ->
 (forall i,i<h -> (dlo d<=valueAt d r u i<=AP (dP d))%Z ->
    LandG (dcl d) (dP d) (Z.to_N (valueAt d r u i))) ->
 paidSteps d r u h /\ intact d r (S u) h.
Proof.
 intros V Offer Land. split;[|exact (intact_prefix d r u h V Offer)].
 intros i I. split;[|exact (Land i I (Offer i I))].
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (proj1 (Offer i I))).
Qed.
Lemma usable d r u :
 let h:=wideMarker d r u in
 viable d r -> h<=u/2 /\ intact d r (S u) h /\
 (forall i,i<h -> (dlo d<=valueAt d r u i<=AP (dP d))%Z).
Proof.
 intros h V.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (J & _ & G).
 fold (wideMarker d r u) in J,G. fold h in J,G.
 assert (Offer:forall i,i<h -> (dlo d<=valueAt d r u i<=AP (dP d))%Z).
 { intros i I. split;[|apply Z.leb_le,G,I].
   exact (floor_at d r u i V ltac:(pose proof (Nat.Div0.mul_div_le u 2);lia)). }
 exact (conj J (conj (intact_prefix d r u h V Offer) Offer)).
Qed.
Definition permit d r u :=
 forall i,i<wideMarker d r u -> LandG (dcl d) (dP d) (Z.to_N (valueAt d r u i)).
Theorem place_again d r u m :
 let h:=wideMarker d r u in let P:=dP d in
 viable d r -> permit d r u -> intact d r u m -> h<=m ->
 (tollL P<=valueAt d r u h)%Z ->
 intact d r (S u) h /\
 goesUp P (rowIn d r u) [(firstn h (passGaps d r u m),None,None)] [installed d r u h].
Proof.
 intros h P V Test Old B Pay.
 destruct (usable _ _ u V) as (J & New & L). fold h in J,New,L.
 split;[exact New|]. destruct (take_intact _ _ _ _ _ B Old) as [R E].
 rewrite E. intro X. pose proof (Nat.Div0.mul_div_le u 2).
 destruct V as (D & A & _).
 assert (Steps:paidSteps d r u h).
 { intros i I. split;[|exact (Test _ I)].
   exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (proj1 (L i I))). }
 pose proof (solid_pass d r u h D R ltac:(lia) Steps) as Cross.
 destruct (solid_record d r u h D R ltac:(lia)) as [V W].
 destruct D as (Bound & _ & (Ok & Run & Small) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (H0:1<=P) by (unfold P;lia).
 pose proof (ascV_placeG _ _ X _ _ None [] Ok Run ltac:(lia) H0 Cross) as Act.
 cbv zeta in Act. fold P in V,W,Pos. rewrite V,W,<- (KR_KU _ H0) in Act.
 unfold tollL in Pay. exact (Act ltac:(lia) ltac:(lia)).
Qed.
End lin3e664_prefix.

Module lin3e318_ratio.
Import lin3e9_unit lin3e38_sz lin3e38_lvk lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma toll_ratio P :
 RegSz P ->
 let M:=(4^Z.of_nat P-(12*Z.of_nat P+16))/4 in
 0<=M /\ M<=AP P /\ AP P<tollL P /\ tollL P<=50*M.
Proof.
 intros R M. pose proof (proj1 R) as H.
 pose proof (lin3e38_lvk.p4_lin P ltac:(lia)).
 pose proof (L_A P R). unfold M,tollL. rewrite (AP_R P R),(UK_R P R). lia.
Qed.
End lin3e318_ratio.

Module lin3e318_three.
Import lin3e41_tow lin3e9_unit lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition rapid d :=
 16<=dlam d /\ 0<=dkap d /\ 0<=dM d /\ dM d<=AP (dP d) /\
 AP (dP d)<tollL (dP d) /\ tollL (dP d)<=50*dM d.
End lin3e318_three.

Module lin3e323_land.
Import lin3e15_cross lin3e15_ucls lin3e41_tow lin3e38_lvl lin3e9_unit lin3e15_inst lin3e40_lvg lin3e38_sz lin3e316_wide lin3e255_tick lin3e38_win lin3e38_k2
 lin3e39_inst lin3e257_measured lin3e258_scale lin3e318_ratio.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma bottom_ledger ka v : (3<=ka)%nat ->
 let d:=lowD ka v in let P:=dP d in
 LvD d /\ fixedClass d /\ dM d<=AP P /\
 LandOb (dcl d) P (dh d) (dc d) (dlo d) (AP P) /\
 (forall r,dlo d<=r<=AP P -> 4100<=KR P+4-3*r).
Proof.
 intros K d P.
 assert (R:RegSz P) by exact (regPL ka 1 K).
 destruct (wide_bounds _ R) as (A & B & H).
 split;[exact (root_ok ka K)|].
 split;[exact (hres2_K ka K)|].
 split;[exact (proj1 (proj2 (toll_ratio P R)))|].
 split;[|intros r W;lia].
 intros r E [L U].
 change (Z.of_N (RloG ucfz P)<=r) in L.
 refine (WokG_land ucfz P (ka+5) (c2K ka) _ (wok2_K ka K) _ _).
 - rewrite Z2N.id by lia. exact E.
 - unfold RangeZG. rewrite Z2N.id by lia.
   change (uD ucfz) with 4. change (Z.of_N (ub ucfz)) with 3. lia.
Qed.
End lin3e323_land.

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
Import lin3e41_tow lin3e594_prefix lin3e227_upper lin3e573_order lin3e108_l1 lin3e103_asc lin3e657_gap lin3e525_tick.
Local Open Scope nat_scope.
Definition afterLean d r u h :=
 [(passGaps d r (S u) h++[sixGap (dP d)],@None N,@None N)].
Definition behindLean d r u h K R :=
 let D:=(tollL (dP d)-valueAt d r u h)%Z in
 leanRuns K (dP d-K-1) (Z.to_N (3*D+14)) (Z.to_N (Z.of_N (gapAt d r u h)-4*D-12)) R.
Definition walks := lin3e673_carry.walks.
End lin3e672_lean.

Module lin3e665_align.
Import lin3e9_unit lin3e15_ucls lin3e41_tow lin3e573_order lin3e27_geo lin3e555_order.
Local Open Scope nat_scope.
Definition durable d r u :=
 forall v i,u<=v -> i<=u/2 -> (dlo d<=valueAt d r v i<=AP (dP d))%Z ->
 LandG (dcl d) (dP d) (Z.to_N (valueAt d r v i)).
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
Import Individual62 lin3e9_unit lin3e9_inv lin3e227_upper lin3e41_tow lin3e573_order lin3e38_sz lin3e664_prefix lin3e665_align lin3e318_three
 lin3e15_ucls lin3e316_wide lin3e108_end lin3e108_tow lin3e15_cross lin3e657_gap.
Local Open Scope nat_scope.
Local Opaque UKg AP valueAt.
Lemma two_landings P :
 RegSz P -> (0<AP P /\ tollL P<=2*AP P)%Z.
Proof.
 intro A. pose proof (L_A P A). pose proof (n_A P A). pose proof (proj1 A).
 unfold tollL. rewrite (AP_R P A),(UK_R P A). lia.
Qed.
Lemma short_gap d r u h :
 let P:=dP d in let x:=valueAt d r u h in let g:=gapAt d r u h in
 viable d r -> rapid d -> h<u -> (AP P<x<tollL P)%Z ->
 (4096<=g)%N /\ (0<=Z.of_N g-4*(tollL P-x)-12)%Z.
Proof.
 intros P x g [D [A _]] (L & B & _) J X.
 pose proof (proj1 D). fold P in A,H.
 pose proof (two_landings _ A).
 pose proof (aged_mark d r (u-1) h D ltac:(lia)) as E.
 replace (S (u-1)) with u in E by lia. fold x in E.
 assert (Y:(3*valueAt d r (u-1) h<=x)%Z).
 { destruct (Z_le_dec 0 (valueAt d r (u-1) h));nia. }
 pose proof (KR_R P A) as F. pose proof (AP_R P A) as V.
 pose proof (L_A P A). pose proof (n_A P A). pose proof (proj1 A).
 unfold g,gapAt. fold P. unfold tollL in X |- *. rewrite (UK_R P A) in X |- *.
 split;lia.
Qed.
Definition leanAt d x K :=
 let P:=dP d in let y:=(x-tollL P+tollL K)%Z in
 1<=K<P /\ dh d<=K /\ (x mod mZ (dh d)=dc d)%Z /\ RangeZG (dcl d) K y.
Lemma lower_landing d x K :
 wide d -> leanAt d x K ->
 let y:=(UKg K-(UKg (dP d)-x))%Z in
 (0<=y)%Z /\ LandG (dcl d) K (Z.to_N y).
Proof.
 intros (_ & _ & Win) (J & L & X & R) y.
 assert (E:y=(x-UKg (dP d)+UKg K)%Z) by (unfold y;lia).
 rewrite E. unfold tollL in R. rewrite <-!UKg_C in R.
 split;[exact (Z.le_trans _ _ _ (N2Z.is_nonneg _) (proj1 R))|].
 exact (landG_down _ _ _ _ _ _ (proj1 J) Win L ltac:(lia) X R).
Qed.
End lin3e672_budget.

Module lin3e675_drop.
Import Individual62 lin3e9_unit lin3e9_inv lin3e227_upper lin3e41_tow lin3e570_row lin3e530_ledger lin3e573_order lin3e664_prefix lin3e318_three
 lin3e594_prefix lin3e664_solid lin3e15_ucls lin3e594_pass lin3e316_wide lin3e108_end lin3e108_tow lin3e657_gap lin3e672_budget lin3e672_lean.
Local Open Scope nat_scope.
Local Opaque UKg AP.
Local Transparent passGaps.
Definition dropAt d x K :=
 let P:=dP d in let y:=(UKg K-(UKg P-x))%Z in
 1<=K<P /\ (0<=y)%Z /\ LandG (dcl d) K (Z.to_N y).
Lemma wide_drop d x K : wide d -> leanAt d x K -> dropAt d x K.
Proof. intros W A. exact (conj (proj1 A) (lower_landing _ _ _ W A)). Qed.
Theorem drop_walk d r u h K R :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> rapid d -> h<u -> intact d r u h -> paidSteps d r u h ->
 (AP P<x<tollL P)%Z -> dropAt d x K ->
 walks P (rowIn d r u) [(passGaps d r u h++[gapAt d r u h],None,None)] R
    (afterLean d r u h) (behindLean d r u h K R).
Proof.
 intros P x V A J Old Pay B Band X G.
 destruct (short_gap d r u h V A J B) as [H F].
 destruct Band as (M & Y & Land). fold P in M. pose proof (proj1 V) as D.
 pose proof (solid_pass d r u h D Old ltac:(lia) Pay) as Cross.
 destruct (solid_record d r u h D Old ltac:(lia)) as [L T].
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (S0:(ue (dcl d)<=4096)%N) by lia.
 pose proof (ascW_lean _ _ P K (P-K-1) X _ G _ (gapAt d r u h) [] None None [] R
    Ok Step S0 Ok Step S0 (proj1 M) ltac:(lia) Cross) as W.
 cbv zeta in W. fold P in L,T,F. rewrite L,T in W. fold x in W,F.
 assert (Z0:(0<=x)%Z) by (pose proof (two_landings _ (proj1 (proj2 V))) as Pos;fold P in Pos;lia).
 assert (U:UKg P=tollL P) by exact (UKg_C P).
 specialize (W Z0 Land Y H ltac:(lia) ltac:(lia)).
 rewrite <-(KR_KU P ltac:(lia)),U in W.
 unfold afterLean,behindLean,passGaps,saved,ledger,tagged. replace (S u-1) with u by lia.
 exact W.
Qed.
End lin3e675_drop.

Module lin3e652_bound.
Import Individual62 lin3e530_ledger lin3e573_order lin3e41_tow lin3e664_prefix lin3e665_align lin3e318_three.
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
 { intros v i I. exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 D)))) (floor_at d r v i V I)). }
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
Import lin3e41_tow lin3e39_inst lin3e573_order lin3e9_unit lin3e653_find lin3e659_bound lin3e652_bound lin3e664_prefix lin3e318_three.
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
Import lin3e41_tow lin3e573_order lin3e594_prefix lin3e659_bound lin3e20_zone lin3e227_upper lin3e664_solid.
Local Open Scope nat_scope.
Definition prefixAt d r u m R w :=
 intact d r u m /\ exists T,
 runsZ (dP d) w R=trailRuns (passGaps d r u m) T.
Definition pays d r u := (tollL (dP d)<=valueAt d r u (wideMarker d r u))%Z.
End lin3e664_head.

Module lin3e675_zero.
Import Individual62 lin3e39_inst lin3e41_tow lin3e664_prefix lin3e664_head lin3e665_align lin3e659_bound lin3e318_three lin3e663_drift
 lin3e672_budget.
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
Import Individual62 lin3e20_zone lin3e34_tr lin3e41_tow lin3e108_end lin3e227_upper lin3e323_base lin3e525_tick lin3e530_ledger lin3e573_order
 lin3e594_prefix lin3e659_bound lin3e661_place lin3e664_solid lin3e672_lean lin3e678_scale.
Local Open Scope nat_scope.
Local Opaque wideMarker valueAt dropScale tollL.
Definition kept d r u m R w B :=
 intact d r u m /\ runsZ (dP d) w R=trailRuns (passGaps d r u m) B.
Definition remainderAt d r u m j B :=
 trailRuns (skipn j (passGaps d r u m)) B.
Lemma cut_kept d r u m R w B j :
 kept d r u m R w B -> j<=m ->
 runsZ (dP d) w R=runsZ (dP d) [(passGaps d r u j,None,None)]
   (remainderAt d r u m j B).
Proof.
 intros [I E] J. unfold remainderAt. rewrite E. cbn [runsZ runsA runsB].
 rewrite <-(proj2 (take_intact _ _ _ _ _ J I)),<-split_trail,firstn_skipn. reflexivity.
Qed.
Definition paidRear d r u h B :=
 let P:=dP d in
 trailRuns [sixGap P] (runsA P (Some (Z.to_N (valueAt d r u h-tollL P))) B).
Definition leanRear d r u h K B :=
 trailRuns [sixGap (dP d)] (behindLean d r u h K B).
Local Transparent valueAt.
Lemma keep_paid d r u h R :
 intact d r (S u) h ->
 kept d r (S u) h R [installed d r u h] (paidRear d r u h R).
Proof.
 intro I. split;[exact I|]. unfold installed,passGaps,saved,ledger,tagged,paidRear.
 replace (S u-1) with u by lia. cbn [lvOf runsZ]. rewrite split_trail. reflexivity.
Qed.
Lemma keep_lean d r u h K R :
 intact d r (S u) h ->
 kept d r (S u) h (behindLean d r u h K R) (afterLean d r u h)
   (leanRear d r u h K R).
Proof.
 intro I. split;[exact I|]. unfold afterLean. cbn [runsZ]. rewrite split_trail. reflexivity.
Qed.
Definition fall d x := dropScale (dcl d) (UKg (dP d)-x).
Definition putRear d r u m B :=
 let h:=wideMarker d r u in let x:=valueAt d r u h in
 if Z.leb (tollL (dP d)) x then paidRear d r u h (remainderAt d r u m h B)
 else leanRear d r u h (fall d x) (remainderAt d r u m (S h) B).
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

Module lin3e675_close.
Import Individual62 lin3e34_tr lin3e20_zone lin3e41_tow lin3e570_row lin3e530_ledger lin3e551_read lin3e569_track lin3e664_head lin3e594_prefix
 lin3e664_solid lin3e323_base.
Local Open Scope nat_scope.
Local Transparent passGaps.
Lemma whole_prefix d r u z R :
 present d r u z -> prefixAt d r u (u/2) R z.
Proof.
 intros [(Solid & G & a & b & t & -> & _) _]. split;[exact Solid|].
 - change (exists T,runsZ (dP d) (lvOf (dP d) (saved d r u (u/2),G,a,b)::t) R=
      trailRuns (passGaps d r u (u/2)) T).
   cbn [runsZ lvOf]. rewrite split_trail. eexists. reflexivity.
Qed.
End lin3e675_close.

Module lin3e766_lean.
Import lin3e41_tow lin3e108_end lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e672_lean lin3e675_drop lin3e9_inv
 lin3e227_upper lin3e9_unit lin3e15_ucls lin3e108_tow lin3e108_l1 lin3e672_budget lin3e594_pass lin3e664_solid.
Local Open Scope nat_scope.
Local Opaque tollL KR rowIn AP.
Definition slotChild P x H K R :=
 let D:=(tollL P-x)%Z in
 leanRuns K (P-K-1) (Z.to_N (3*D+14)) (Z.to_N (Z.of_N H-4*D-12)) R.
End lin3e766_lean.

Module lin3e670_gap.
Import Individual62 lin3e227_upper lin3e41_tow lin3e570_row lin3e573_order lin3e594_pass lin3e594_prefix lin3e664_solid lin3e9_inv lin3e34_tr
 lin3e530_ledger lin3e9_unit lin3e11_inv lin3e32_lv2 lin3e8_arith lin3e15_cross lin3e558_quiet.
Local Open Scope nat_scope.
Local Opaque KR.
Lemma empty_stock d G b rs t :
 let P:=dP d in
 LvD d -> stocked P (dM d) (lvOf P (rs,G,None,b)::t) ->
 (4096<=G)%N /\ (KR P+tollL P+4104<=Z.of_N G)%Z.
Proof.
 intros P D H. apply read_stock in H.
 destruct D as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & K & _).
 change (0<=KR P+tollL P)%Z in K.
 destruct b.
 - change (KR P+tollL P+4104<=Z.of_N G)%Z in H. lia.
 - change (B0of P (dM d)<=Z.of_N G)%Z in H.
   unfold B0of in H. fold (tollL P) in H. lia.
Qed.
Lemma cross_extra d r u m G :
 let P:=dP d in let a:=rowIn d r u in let gs:=passGaps d r u m in
 LvD d -> intact d r u m -> m<=u -> paidSteps d r u (S m) -> (4096<=G)%N ->
 CrossG (dcl d) P a (gs++[G]) /\
 rAt (KR P) a (List.map gz (gs++[G]))=(gz G+4*valueAt d r u m-KR P)%Z /\
 removelast (trR (KR P) a (List.map gz (gs++[G])))=saved d r (S u) (S m).
Proof.
 intros P a gs D I H Pay G0.
 destruct (solid_record d r u m D I H) as [V W]. fold P a gs in V,W.
 destruct (Pay m (le_n _)) as [X Test].
 split.
 - split.
   + apply Forall_app. split;[exact (proj2 (solid_gaps _ _ _ _ D I))|].
     constructor;[exact G0|constructor].
   + rewrite map_app. cbn [List.map]. rewrite lin3e11_inv.trR_snoc,lin3e32_lv2.trR_split,W,V.
     apply Forall_app. split.
     * rewrite Forall_map,Forall_forall. intros i J. apply in_seq in J. apply Pay. lia.
     * constructor;[exact (conj X Test)|constructor].
 - rewrite map_app. cbn [List.map]. rewrite lin3e32_lv2.rAt_snoc,lin3e11_inv.trR_snoc.
   split;[now rewrite V|].
   rewrite lin3e32_lv2.trR_split,W,V. unfold saved,ledger,tagged.
   rewrite seq_S,map_app. replace (S u-1) with u by lia. reflexivity.
Qed.
Local Transparent tollL.
End lin3e670_gap.

Module lin3e766_place.
Import lin3e41_tow lin3e108_end lin3e323_base lin3e525_tick lin3e530_ledger lin3e570_row lin3e573_order lin3e594_prefix lin3e664_prefix lin3e672_lean
 lin3e103_asc lin3e9_inv lin3e20_zone lin3e227_upper lin3e9_unit lin3e8_arith lin3e11_inv lin3e40_cross lin3e672_budget lin3e32_lv2 lin3e594_pass
 lin3e664_solid.
Local Open Scope nat_scope.
Local Opaque tollL KR valueAt passGaps rowIn.
Definition crossed P x G :=
 let g:=Z.to_N (Z.of_N G-4+4*x-KR P-tollL P) in
 ([Z.to_N (KR P+4-3*x);sixGap P],Some g,@None N).
Definition crossedRear P x G T := runsZ P [crossed P x G] T.
Lemma full_record d r u h :
 LvD d -> intact d r u h -> h<=u ->
 trR (KR (dP d)) (rowIn d r u) (map gz (passGaps d r u h)) =
   map (valueAt d r u) (seq 0 h) ++ [valueAt d r u h].
Proof.
 intros D I L. rewrite lin3e32_lv2.trR_split.
 destruct (solid_record d r u h D I L) as [A B]. rewrite A,B. reflexivity.
Qed.
Local Transparent tollL passGaps valueAt.
Lemma slot_walk d r u h G T :
 let P:=dP d in let x:=valueAt d r u h in
 viable d r -> intact d r u h -> h<=u -> paidSteps d r u (S h) ->
 (4096<=G)%N -> (KR P+tollL P+4<=Z.of_N G)%Z ->
 exists w,walks P (rowIn d r u) [(passGaps d r u h++[G],None,None)] T w T /\
 runsZ P w T=trailRuns (passGaps d r (S u) h) (crossedRear P x G T).
Proof.
 intros P x V I L Steps Y Bound.
 destruct V as (D & Sz & _). pose proof (proj1 (lin3e670_gap.cross_extra _ _ _ _ _ D I L Steps Y)) as C.
 pose proof (full_record _ _ _ _ D I L) as Rec. fold P x in Rec.
 pose proof (proj1 (solid_record _ _ _ _ D I L)) as Last. fold P x in Last.
 destruct (proj1 (proj2 (proj2 D))) as (Ok & Step & Small).
 assert (H:1<=P) by (pose proof (proj1 Sz);unfold P;lia).
 pose proof (proj1 (Steps h (le_n _))) as Pos. fold x in Pos.
 assert (Cost:(0<=tollL P)%Z).
 { assert (E:UKg P=tollL P) by exact (UKg_C P). rewrite <- E. pose proof (AP_UKg P H). pose proof (proj1 (two_landings P Sz)). lia. }
 destruct (crossed P x G) as [[gs a] b] eqn:E.
 exists [(passGaps d r (S u) h++gs,a,b)]. split.
 - unfold crossed in E. injection E as <- <- <-.
   intros X B. apply ascV_W.
   pose proof (ascV_placeG _ _ X _ _ None [] Ok Step ltac:(lia) H C) as A.
   cbv zeta in A. fold P in A. rewrite !map_app in A. cbn [map] in A. rewrite lin3e11_inv.trR_snoc,lin3e32_lv2.rAt_snoc,Rec,Last,
      <- (KR_KU P H),map_app in A. cbn [map] in A.
   fold (tollL P) in A. rewrite <-app_assoc in A.
   unfold passGaps,gapsOf,lin3e594_prefix.saved,ledger,tagged. replace (S u-1) with u by lia.
   unfold gz in A. exact (A ltac:(lia) ltac:(lia)).
 - unfold crossedRear. rewrite E. cbn [runsZ]. rewrite split_trail. reflexivity.
Qed.
End lin3e766_place.

Module lin3e768_pass.
Import lin3e257_div.
Local Open Scope nat_scope.
Local Opaque token.
Definition backGap P x g := (Z.to_N (token P x g)-2)%N.
End lin3e768_pass.

Module lin3e445_end.
Import lin3e9_unit lin3e9_inv lin3e227_upper.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma gap_paid P G x :
 0<=tollL P -> KR P+tollL P+4104<=Z.of_N G -> 0<=x ->
 0<=gz G+4*x-KR P /\ 0<=gz G+4*x-KR P-tollL P.
Proof. unfold gz. intros. lia. Qed.
End lin3e445_end.

Module lin3e716_empty.
Import Individual62 lin3e227_upper lin3e40_cross lin3e41_tow lin3e570_row lin3e573_order lin3e577_tick lin3e594_pass lin3e594_prefix lin3e664_solid
 lin3e9_inv lin3e20_zone lin3e34_tr lin3e445_end lin3e9_unit lin3e11_inv lin3e558_quiet lin3e323_base lin3e670_gap lin3e716_rear lin3e525_tick.
Local Open Scope nat_scope.
Local Opaque KR.
Definition extraPay d r u m G :=
 let P:=dP d in Z.to_N (gz G+4*valueAt d r u m-KR P-tollL P).
Definition extraRear d r u m G b R :=
 let P:=dP d in
 trailRuns [sixGap P] (runsA P (Some (extraPay d r u m G)) (runsB P b R)).
Theorem extra_kept d r u m G b R :
 let P:=dP d in let row:=lvOf P (saved d r u m,G,None,b) in
 LvD d -> intact d r u m -> m<=u -> paidSteps d r u (S m) ->
 stocked P (dM d) ([row]) -> intact d r (S u) (S m) ->
 exists w, goesUp P (rowIn d r u) ([row]) w /\ kept d r (S u) (S m) R w (extraRear d r u m G b R).
Proof.
 intros P row D I H Pay Stock Next.
 destruct (empty_stock d G b _ _ D Stock) as [L A].
 destruct (cross_extra d r u m G D I H Pay L) as (Run & V & W).
 destruct (Pay m (le_n _)) as [X _].
 destruct D as (Bound & _ & (Ok & Step & Small) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (H0:1<=P) by (unfold P;lia).
 fold P in A,Pos,V,W,Run. destruct (gap_paid P G _ Pos A X) as [N B].
 exists ((gapsOf P (saved d r (S u) (S m))++[(6*lin3e0_fastphi.LpF P)%N],
    Some (Z.to_N (gz G+4*valueAt d r u m-KR P-tollL P)),b)::[]).
 split.
 - intro Y. pose proof (ascV_placeG _ _ Y _ _ b [] Ok Step ltac:(lia) H0 Run) as Act.
   cbv zeta in Act. rewrite V,W,<-(KR_KU _ H0) in Act. exact (Act N B).
 - split;[exact Next|]. cbn [runsZ]. rewrite split_trail. reflexivity.
Qed.
End lin3e716_empty.

Module lin3e669_place.
Import Individual62 lin3e227_upper lin3e40_cross lin3e41_tow lin3e570_row lin3e573_order lin3e577_tick lin3e594_pass lin3e594_prefix lin3e661_place
 lin3e664_solid lin3e9_inv.
Local Open Scope nat_scope.
Lemma install_any d r u h :
 let P:=dP d in
 LvD d -> intact d r u h -> h<=u -> paidSteps d r u h ->
 (tollL P<=valueAt d r u h)%Z ->
 goesUp P (rowIn d r u) [(passGaps d r u h,None,None)] [installed d r u h].
Proof.
 intros P D R H Steps Pay X.
 pose proof (solid_pass d r u h D R H Steps) as Cross.
 destruct (solid_record d r u h D R H) as [V W].
 destruct D as (Bound & _ & (Ok & Run & Small) & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Pos & _).
 assert (H0:1<=P) by (unfold P;lia).
 pose proof (ascV_placeG _ _ X _ _ None [] Ok Run ltac:(lia) H0 Cross) as Act.
 cbv zeta in Act. fold P in V,W,Pos. rewrite V,W,<- (KR_KU _ H0) in Act.
 unfold tollL in Pay. exact (Act ltac:(lia) ltac:(lia)).
Qed.
End lin3e669_place.

Module lin3f68_mark.
Import lin3e41_tow lin3e653_find lin3e659_bound lin3e573_order lin3e9_unit.
Local Open Scope Z_scope.
Lemma marker_pos d r u : (0<u/2)%nat -> valueAt d r u 0<=AP (dP d) -> (0<wideMarker d r u)%nat.
Proof.
 intros U V. unfold wideMarker.
 destruct (boundary_spec (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as (L & E & Good).
 destruct (boundary_at (fun i=>(valueAt d r u i<=?AP (dP d))%Z) (u/2)) as [|w];[exfalso|lia].
 destruct E as [E|E];[lia|]. apply Z.leb_gt in E. lia.
Qed.
End lin3f68_mark.

Module lin3i23_rows.
Import lin3e39_inst lin3e311_kappa lin3e550_scale lin3e305_room.
Local Open Scope Z_scope.
(* The offset costs at most a sixteenth of a scale. This one
   induction covers both the price test and the jump between rows. *)
Lemma small_offset k i : (4<=k)%nat -> 16*kapT k i<=row_scale k i.
Proof.
 intro K. induction i as [|i IH];[exact (root_constant k K)|].
 apply next_constant;[lia|]. pose proof (kap_all k i ltac:(lia)). lia.
Qed.
Lemma all_constant k i : (4<=k)%nat -> kapT k i<=row_scale k i.
Proof.
 intro K. pose proof (small_offset k i K). pose proof (kap_all k i ltac:(lia)). lia.
Qed.
End lin3i23_rows.
