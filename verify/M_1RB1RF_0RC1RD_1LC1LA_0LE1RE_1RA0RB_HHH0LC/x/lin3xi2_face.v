From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xi2_visit lin3xi2_seed lin3xi2_rear lin3xi2_shift lin3xi2_site lin3xi2_spent lin3xi2_num lin3xi2_link lin3xi2_gone lin3xb7_link lin3v18_facew lin3w03_size lin3w11_size lin3w12_guards lin3w12_rowg lin3w48_c_w12_level lin3w48_c_w17_rest lin3ex4_root lin3ex4_pass lin3f34_rows lin3i49_final lin3i49_form lin3v05_step lin3v06_coarse lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e504_hist lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e670_initial lin3e671_law lin3e690_price lin3e695_law lin3e699_guard lin3e705_end lin3e714_train lin3e716_iter lin3e720_land lin3e756_wide lin3e769_width lin3e785_join lin3e786_switch lin3e787_site lin3f27_fold lin3f27_link lin3f49_tail lin3i08_join lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3i21_kind lin3i22_rear lin3i42_link lin3i42_low lin3i44_tape lin3i48_level lin3i48_shape lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v06_grow lin3v08_fold lin3v10_fold lin3v11_rear lin3v11_tielevel lin3v13_link lin3v13_scan lin3v14_face lin3v15_empty lin3v15_faceg lin3v15_root lin3v18_second.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial lin3e695_law.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end lin3e787_site.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e787_site lin3e716_iter.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation lastPass := lin3v15_faceg.lastPass.
Local Notation secondLow := lin3v18_second.secondLow.
(* lin3xi2_face (gen_face.py): THE STEP of a regular level whose ROW TWO is unpaid at 0 mod 4.  Rows after the turn: secondZ (marker and one bare gap), thirdG (limit raised by one), then as before.
   The band lemma is lin3v18_facew.front_bandW with row growth allowed T/16 more. *)
Local Notation FE := lin3f27_link.FE.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation secondZ := lin3xi2_spent.secondZ.
Local Notation zeroTwo := lin3xi2_spent.zeroTwo.
Local Notation rowsRuns := lin3f27_fold.rowsRuns.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation savedCount := lin3e716_iter.savedCount.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation restT := lin3w48_c_w17_rest.restT.
Local Notation fronts := lin3w48_c_w12_level.fronts.
Local Notation slotOf := lin3w48_c_w12_level.slotOf.
Local Notation frontOf := lin3w12_rowg.frontOf.
Definition rowsZ k z : list lin3f27_fold.rowD := secondZ k::lin3xi2_spent.thirdZ k::lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z.
Lemma rowsZ_len k z : length (rowsZ k z)=3+z.
Proof. unfold rowsZ. cbn [length]. rewrite lin3i48_shape.above_len. reflexivity. Qed.
(* what the visit leaves is these rows *)
Theorem extra_rows k z X w (R:list run) : zeroTwo k -> lin3i48_shape.cutOK (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) (S (thirdLength (horizonX k))) ->
 lin3xi2_visit.extraTwo k (S (finalK k)) (rowsRuns (lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z) (runsZ X w R))=rowsRuns (rowsZ k z) (runsZ X w R).
Proof.
 intros E C. unfold lin3xi2_visit.extraTwo. cbv zeta. rewrite (lin3i48_shape.retry_row _ _ _ _ _ C).
 rewrite (lin3f34_rows.extra_row _ _ _ _ _ _ (lin3xi2_spent.mod40 _ (proj1 E))). reflexivity.
Qed.
(* THE LINK through all the rows *)
Definition threeOK k (U2 X:Z) : bool := if lin3xi2_gone.goneT k ((U2-9)/4)%Z X then true else lin3w48_c_w11_tests.zeroT k 1 ((U2-9)/4)%Z X.
Lemma third_same k : 7<=k -> lin3xi2_spent.thirdZ k=(lin3e41_fin.d4K k 0 0 0,lin3e566_law.thirdValue k 0,horizonY k,S (thirdLength (horizonX k)),lin3e729_caller.returnFields (lin3e41_fin.d4K k 0 0 0) (lin3e566_law.thirdValue k 0) (horizonY k)).
Proof. intro K. unfold lin3xi2_spent.thirdZ. cbv zeta. rewrite (lin3i49_final.third_base k K). reflexivity. Qed.
Theorem third_cut k z X U2 U3 U4 us : 7<=k -> k=z+7 -> lin3e83_law.pK k=X -> Z.of_nat (horizonX k)=U2 -> restT k z X U2 U3 U4 us=true ->
 horizonY k<thirdLength (horizonX k) /\ lin3i48_shape.cutOK (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) (lin3e572_depth.base (lin3e572_real.thirdData k 0)) (horizonY k) (S (thirdLength (horizonX k))).
Proof.
 intros K Kz EX E2 T. pose proof (lin3w48_c_w17_rest.third_facts k z X U2 U3 U4 us) as TF.
 repeat match type of TF with ?A -> _ => specialize (TF ltac:(assumption)) end. destruct TF as (_ & J & _ & _ & Pd & _).
 split;[exact J|]. unfold lin3i48_shape.cutOK. right. rewrite (lin3i49_final.third_base k K). exact Pd.
Qed.
Theorem link_rowsZ k z X U2 U3 U4 us fr lo hi : 7<=k -> k=z+7 -> lin3e83_law.pK k=X -> Z.of_nat (horizonX k)=U2 -> zeroTwo k -> restT k z X U2 U3 U4 us=true -> threeOK k U2 X=true ->
 fronts U4 us z=F1 -> dP (profile k (S z))+39<=lo -> hi+2*rowsGrow (rowsZ k z)+4<=lin3e714_train.limit (Pnx (upperP k)) ->
 lin3xb7_link.linkOK 10 (Pnx (upperP k)) (fr,3) (F1,3) lo hi (rowsZ k z).
Proof.
 intros K Kz EX E2 Sp T Th Fl Lo Hi.
 pose proof (lin3xi2_spent.zero_free2 k K Sp 10 fr ltac:(unfold lin3f10_guard.rOK;lia) ltac:(unfold lin3f10_guard.rOK;lia)) as A.
 destruct (lin3w48_c_w17_rest.row4 k z X U2 U3 U4 us K Kz EX E2 T) as (_ & _ & C). specialize (C (frontOf (slotOf U3))).
 pose proof (lin3w12_guards.above_all k (fun i=>(fronts U4 us i,3)) z 13
   (fun i Hi=>proj2 (proj2 (lin3w48_c_w17_rest.above_at k z X U2 U3 U4 us K Kz EX E2 T i Hi)))) as Ab.
 pose proof (lin3i48_shape.scale_top k 0) as S0. cbn [Nat.add lin3f27_fold.liftP] in S0. rewrite <-S0 in Ab.
 pose proof (lin3i49_rows.dp4 k (k-7) ltac:(clear - K;lia)) as E4.
 pose proof (lin3w12_guards.aboveF_last (fun i=>(fronts U4 us i,3)) z) as La. cbv beta in La. rewrite Fl in La.
 pose proof (lin3i48_shape.scale_top k z) as St. rewrite <-St in Lo. clear St.
 pose proof (lin3i48_shape.above_len k z) as Al.
 unfold rowsZ in Hi|-*. rewrite (third_same k K) in Hi|-*. unfold secondZ,lin3xi2_spent.secondZ,lin3w12_guards.freeAt in *. cbv zeta in *.
 change (Pnx (upperP k)) with (dP (lin3e437_six.secondD k)) in Lo,Hi|-*.
 cbn [lin3f27_fold.rowsGrow] in Hi. cbn [Nat.add lin3f27_fold.liftP] in Lo.
 set (P2:=dP (lin3e437_six.secondD k)) in *.
 assert (P3:dP (lin3e41_fin.d4K k 0 0 0)=Pnx P2) by reflexivity.
 pose proof (lin3i49_form.lift_le z (Pnx (Pnx P2))) as L0. pose proof (lin3i49_form.lift_le (S z) (Pnx (Pnx P2))) as L1.
 pose proof (lin3i49_form.limit_mono P2 (Pnx P2) ltac:(unfold Pnx;clear;lia)) as M1. pose proof (lin3i49_form.limit_mono (Pnx P2) (Pnx (Pnx P2)) ltac:(unfold Pnx;clear;lia)) as M2.
 cbn [lin3f27_fold.liftP] in L1.
 destruct A as (A1 & A2).
 apply (lin3xi2_link.link_cons 10 _ _ _ _ _ (fr,3) (FE,3) (F1,3) lo hi).
 { apply A1;[fold P2;unfold Pnx in *;clear - Lo L0 L1;lia|fold P2;clear - Hi;lia]. }
 { exact A2. }
 fold P2. change (10+1)%Z with 11%Z.
 assert (Rest:forall lo hi, lin3f27_fold.liftP (S z) (Pnx (Pnx P2))+39<=lo -> hi+2*rowsGrow (lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z)+4<=lin3e714_train.limit (Pnx (Pnx P2)) ->
   lin3xb7_link.linkOK 12 (Pnx (Pnx P2)) (frontOf (slotOf U3),3) (F1,3) lo hi (lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z)).
 { intros lo1 hi1 Lo1 Hi1.
   assert (Rw:lin3w03_size.rowsAll2 12 (Pnx (Pnx P2)) (frontOf (slotOf U3),3) (lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z)
     ((fronts U4 us 0,3)::lin3w12_guards.aboveF (fun i=>(fronts U4 us i,3)) z)).
   { unfold lin3i48_shape.fourthRow in *. cbv zeta in *. destruct C as (C1 & C2). cbn [lin3w03_size.rowsAll2].
     split;[exact E4|]. split;[rewrite E4 in C1;exact C1|]. split;[exact C2|exact Ab]. }
   pose proof (lin3w03_size.all_okL2 _ _ _ _ _ lo1 (hi1+rowsGrow (lin3i48_shape.fourthRow k::lin3i48_shape.aboveRows k z)) Rw) as Ok.
   cbn [length] in Ok. rewrite Al in Ok.
   destruct (lin3v11_tielevel.okL2_ok _ _ _ _ _ lo1 hi1 _ (Ok Lo1 ltac:(clear - Hi1;lia)) (le_n _)) as (G & Fr).
   rewrite lin3i48_level.last_cons in Fr. rewrite <-(eq_trans Fr La). exact (lin3xb7_link.link_rows _ _ _ _ _ _ G). }
 unfold threeOK in Th. destruct (lin3xi2_gone.goneT k ((U2-9)/4)%Z X) eqn:Gn.
 - destruct (lin3xi2_gone.three_gone k z X U2 U3 U4 us K Kz EX E2 T Gn) as (_ & _ & Bf & G).
   rewrite <-P3. apply (lin3xi2_link.link_gone 11 _ _ _ _ _ (FE,3) (F1,3) lo).
   + apply G;[discriminate|rewrite P3;cbn [length];rewrite Al;unfold Pnx in *;clear - Lo L0 L1;lia|rewrite P3;clear - Hi M1;lia].
   + rewrite Bf,P3. change (11+1)%Z with 12%Z. apply Rest;[cbn [lin3f27_fold.liftP];clear - Lo;lia|cbn [lin3f27_fold.rowsGrow];clear - Hi M1 M2;lia].
 - destruct (lin3xi2_num.three_up k z X U2 U3 U4 us K Kz EX E2 T Th) as (_ & _ & G). specialize (G FE). rewrite (third_same k K) in G. unfold lin3w12_guards.freeAt in G. destruct G as (G1 & G2).
   rewrite <-P3. apply (lin3xi2_link.link_cons 11 _ _ _ _ _ (FE,3) (frontOf (slotOf U3),3) (F1,3) lo _).
   + apply G1;[rewrite P3;cbn [length];rewrite Al;unfold Pnx in *;clear - Lo L0 L1;lia|rewrite P3;clear - Hi M1;lia].
   + exact G2.
   + rewrite P3. change (11+1)%Z with 12%Z. apply Rest;[cbn [lin3f27_fold.liftP];clear - Lo;lia|cbn [lin3f27_fold.rowsGrow];clear - Hi M1 M2;lia].
Qed.
(* GROWTH: at most T/16 more than the plain rows *)
Theorem grow_rowsZ n z : level n=z+7 -> 1<=z -> horizonX (level n)<finalK (level n) -> horizonY (level n)<thirdLength (horizonX (level n)) ->
 16*rowsGrow (rowsZ (level n) z)<=16*rowsGrow (lin3i48_shape.rowsOf (level n) z)+dP (profile (level n) (S z)).
Proof.
 intros Kz Z1 Xm Yh. set (k:=level n) in *.
 pose proof (lin3v06_grow.coarse_all n z Kz) as (R1 & _). cbv zeta in R1. fold k in R1.
 pose proof (lin3v05_band.top_facts k z Kz) as (HF & _ & HT & _ & _ & F1k & _). cbv zeta in HF,HT,F1k.
 assert (TP:64*Pnx (Pnx (upperP k))<=dP (profile k (S z))).
 { rewrite <-(lin3i48_shape.scale_top k z). destruct z as [|z0];[lia|]. cbn [Nat.add lin3f27_fold.liftP].
   pose proof (lin3i49_form.lift_le z0 (Pnx (Pnx (Pnx (Pnx (Pnx (upperP k))))))) as L. unfold Pnx in *. lia. }
 unfold rowsZ,lin3i48_shape.rowsOf,secondZ,lin3xi2_spent.secondZ,lin3xi2_spent.thirdZ,lin3i48_shape.secondRow,lin3i48_shape.thirdRow,lin3i48_shape.fourthRow. cbv zeta. cbn [lin3f27_fold.rowsGrow]. unfold lin3f27_link.rowGrow.
 change (dP (lin3e572_depth.desc (lin3e572_real.thirdData k 0))) with (Pnx (Pnx (upperP k))).
 change (dP (lin3e437_six.secondD k)) with (Pnx (upperP k)).
 set (d2:=lin3e437_six.secondD k) in *. set (r2:=lin3e554_source.initialUpper k) in *.
 set (d3:=lin3e572_depth.desc (lin3e572_real.thirdData k 0)) in *. set (r3:=lin3e572_depth.base (lin3e572_real.thirdData k 0)) in *.
 assert (Hx:thirdLength (horizonX k)<=horizonX k/4) by (unfold lin3e565_tail.thirdLength;apply Nat.Div0.div_le_mono;lia).
 assert (Hf:finalK k<=rootDate k/4) by (unfold lin3e668_law.finalCall;apply Nat.Div0.div_le_mono;lia).
 pose proof (Nat.div_mod_eq (rootDate k) 4) as D1. pose proof (Nat.div_mod_eq (horizonX k) 4) as D2.
 set (x:=horizonX k) in *. set (m:=finalK k) in *. set (y:=horizonY k) in *. set (h:=thirdLength x) in *.
 replace (S m-S x) with (S (m-S x)) by lia. replace (S m-x) with (S (S (m-S x))) by lia. replace (S h-y) with (S (h-y)) by lia.
 pose proof (lin3w11_size.wide_half d3 r3 (y+(h-y))) as W3. replace (y+(h-y)) with h in W3 by lia.
 cbn [lin3e716_iter.savedCount]. replace (S x+(m-S x)) with (x+S (m-S x)) by lia. replace (y+(h-y)) with h by lia.
 pose proof (Nat.div_mod_eq x 2). pose proof (Nat.div_mod_eq (S x) 2).
 pose proof (Nat.mod_upper_bound x 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S x) 2 ltac:(lia)).
 pose proof (Nat.Div0.div_le_upper_bound h 2 h ltac:(lia)) as Hh2.
 rewrite (Nat.mul_succ_l (S (m-S x))),(Nat.mul_succ_l (h-y)).
 assert (FT:1024*4^(5+z)<=dP (profile k (S z))).
 { refine (Nat.le_trans _ _ _ _ HT). rewrite Nat.mul_comm. apply Nat.mul_le_mono_l. lia. }
 clearbody h x m y. revert TP. generalize (savedCount d3 r3 y (y/2) (h-y)),((h-y)*(Pnx (Pnx (upperP k))+3)). intros s3 pr.
 generalize (wideMarker d2 r2 (x+S (m-S x))),(S (m-S x)*(Pnx (upperP k)+3)). intros s2 pr2.
 generalize (rowsGrow (lin3i48_shape.aboveRows k z)). intro ga.
 unfold Pnx in *. revert FT R1. generalize (dP (profile k (S z))),(4^(5+z)). intros T F FT R1. intros. lia.
Qed.
Theorem front_bandZ n z qe u0 sv v gz q' :
 let k:=level n in let q:=lastTurn k in let T:=dP (profile k (S z)) in
 k=z+7 -> rootDate k<=u0<=S (rootDate k) -> u0<S q ->
 lin3e716_iter.savedCount (lowD k 3) (lin3e504_hist.due k 0) u0 (u0/2) (S q-u0)<=u0/2+1 ->
 16*gz<=16*lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)+T ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 qe+lin3i42_low.rowsLowG [(lowD k 3,lin3e504_hist.due k 0,u0,S q,sv)]<=q'+2*(3+z)+1 -> q'<=qe+(lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) u0 (S q)+gz) -> 2*T<=q'<=16*T.
Proof.
 intros k q T K U0 Cm Sv LG V1 V2 QL QH Lo Hi. subst k q T.
 pose proof (lin3v06_grow.coarse_all n z K) as (R1 & R2 & R3 & Cn & G).
 cbn [lin3i42_low.rowsLowG] in Lo.
 cbv zeta in R1,R2,R3,Cn,G.
 unfold lin3i48_shape.rootRow in G. cbn [lin3f27_fold.rowsGrow] in G.
 unfold lin3f27_link.rowGrow in G,Hi.
 destruct (lin3v05_band.top_facts (level n) z K) as (HF & HT & L1 & L2 & Hz & _ & _). cbv zeta in HF,HT,L1,L2.
 assert (N:n=z+3) by (unfold level in K;lia).
 destruct (lin3v05_front.cnt_closed (S n)) as [C1 C2].
 replace (S n+2) with (S (5+z)) in C1,C2 by lia. rewrite Nat.pow_succ_r' in C1,C2.
 assert (F5:1024<=4^(5+z)).
 { pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(lia) ltac:(lia)) as H5. change (4^5) with 1024 in H5. exact H5. }
 assert (TL:2*turnsLeft (S n) (18+4*lastTurn (level n)+2)+8*lastTurn (level n)+43>=cntA (S n) false /\
   2*turnsLeft (S n) (18+4*lastTurn (level n)+2)+8*lastTurn (level n)+41<=cntA (S n) false).
 { unfold lin3e705_end.turnsLeft,lin3e705_end.leftCount.
   revert Cn. generalize (cntA (S n) false),(lastTurn (level n)). intros c q Cn.
   destruct (Nat.even c);
    (match goal with |- context [?w/2] => pose proof (Nat.div_mod_eq w 2) as E1;
       pose proof (Nat.mod_upper_bound w 2 ltac:(lia)) as E2;revert E1 E2;generalize (w/2),(w mod 2) end);
    intros a b E1 E2;split;lia. }
 unfold lin3v08_fold.uT in V1,V2.
 set (u:=turnsLeft (S n) (18+4*lastTurn (level n)+2)) in *. clearbody u.
 match type of Sv with ?a<=_ => set (sc1:=a) in *;clearbody sc1 end.
 match type of G with ?a+_+_+_+_+_<=_ => set (sc2:=a) in *;clearbody sc2 end.
 change (dP (lowD (level n) 3)) with (Pnx (PK (level n))) in Lo,G,Hi.
 assert (EY:Pnx (PK (level n))+3+1=4*(PK (level n)+3)) by (unfold Pnx;lia).
 assert (EX:PK (level n)+3=2*P0K (level n)+5) by (unfold PK;lia).
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 assert (EN:Pnx (PK (level n))+3=4*PK (level n)+11) by (unfold Pnx;lia).
 pose proof (Nat.mul_le_mono_r _ _ (PK (level n)+3) F5) as FX.
 revert Lo Hi LG G Sv QL QH R1 R2 R3 Cn C1 C2 TL EY EX EP EN HF HT L1 L2 Hz N K FX F5 V1 V2 Cm U0.
 generalize (4^(5+z)),(P0K (level n)),(PK (level n)+3),(Pnx (PK (level n))+3),(dP (profile (level n) (S z))),
  (rootDate (level n)),(lastTurn (level n)),(cntA (S n) false),
  (lin3i42_low.rowsLowG (lin3i48_shape.rowsOf (level n) z)),
  (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf (level n) z)).
 generalize (Pnx (PK (level n))),(PK (level n)).
 intros pn pk F p0 X Y T C q c low grow. intros. clear low.
 set (d:=S q-u0) in *.
 assert (D:d+u0=q+1) by (unfold d;lia).
 assert (A1:2*F+2<=v+4*d) by lia.
 assert (A2:3*(v+4*d)<=22*F) by lia.
 assert (B1:T+3<=F*X) by (rewrite EX;exact L2).
 assert (B2:F*X<=T+3*F).
 { rewrite EX. replace (2*p0+5) with ((2*p0+2)+3) by lia. rewrite Nat.mul_add_distr_l. lia. }
 pose proof (lin3v05_front.lin_lo v d X Y F T A1 B1 EY) as P1.
 pose proof (lin3v05_front.lin_hi v d X Y F T A2 B2 EY) as P2.
 clearbody d. revert Lo Hi LG G QL QH P1 P2 FX. generalize (v*X),(d*Y),(S (S q)-C),(F*X),(1024*X). intros vX dY e FXp X1k. intros.
 pose proof (Nat.div_mod_eq C 2) as H1. pose proof (Nat.mod_upper_bound C 2 ltac:(lia)) as H2.
 pose proof (Nat.div_mod_eq u0 2) as H3. pose proof (Nat.mod_upper_bound u0 2 ltac:(lia)) as H4.
 revert G Hi LG Sv H1 H2 H3 H4. generalize (e*Y),(C/2),(C mod 2),(u0/2),(u0 mod 2). intros eY ch cm uh um. intros. unfold Pnx in *. lia.
Qed.
