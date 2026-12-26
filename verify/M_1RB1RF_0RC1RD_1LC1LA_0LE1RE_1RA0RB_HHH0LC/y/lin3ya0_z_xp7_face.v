(* lin3ya0_z_xp7_face: lin3xp7_face, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e437_six lin3e504_hist lin3e554_source lin3e584_row lin3e653_start lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e705_end lin3e716_fields lin3e716_iter lin3e720_land lin3e729_caller lin3e729_slots lin3e786_switch lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i08_ten lin3i42_low lin3i48_shape lin3i49_rows lin3r_rules lin3v05_band lin3v05_front lin3v06_grow lin3v08_fold lin3xs6_z_v08_fold lin3v13_scan lin3xs6_z_v13_scan lin3v15_faceg lin3xs6_z_v15_faceg lin3v18_facew lin3xs6_z_v18_facew lin3v18_second lin3x05_face lin3xs6_z_x05_face lin3x05_one lin3x05_site lin3x05_slot.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e437_six lin3e504_hist lin3e554_source lin3e668_law lin3e671_law.
From L3 Require Import lin3e716_fields.
From L3 Require Import lin3e699_guard.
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
From L3 Require Import lin3e699_guard lin3e671_law.
From L3 Require Import lin3e786_switch.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e716_iter.
From L3 Require lin3xp7_gone lin3ya0_z_xp7_gone lin3xo5_root lin3xb7_link lin3xs6_z_xb7_link lin3xi2_link lin3xs6_z_xi2_link lin3v18_facew lin3xs6_z_v18_facew lin3v15_faceg lin3xs6_z_v15_faceg lin3x05_face lin3xs6_z_x05_face lin3x05_pass lin3xs6_z_x05_pass lin3x05_last lin3xs6_z_x05_last lin3x05_cross lin3xs6_z_x05_cross lin3x05_guard lin3xs6_z_x05_guard lin3x05_site lin3x05_shape lin3x05_slot lin3w48_c_w16_fold lin3xs6_z_w48_c_w16_fold lin3ya0_z_w48_c_w16_fold lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w43_level lin3ya0_z_w48_c_w43_level lin3w23_marker lin3ex4_pass lin3xs6_z_ex4_pass lin3ex4_root lin3ya0_z_ex4_root lin3v14_face lin3xs6_z_v14_face lin3v11_rear lin3xs6_z_v11_rear lin3i21_kind lin3i48_level lin3i48_shape lin3e756_wide lin3i14_e756_wide lin3i14_e785_join lin3i14_f49_tail lin3f49_tail lin3e769_width lin3e785_join lin3e690_price lin3v05_end lin3i44_tape lin3xs6_z_i44_tape lin3i03_meter lin3h97_link lin3xs6_z_h97_link lin3w03_size lin3xs6_z_w03_size lin3i08_join.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3xp7_face.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation Inner := lin3e756_wide.Inner.
Local Notation Wk := lin3v05_end.Wk.
Local Notation jxOf := lin3v05_end.jxOf.
Local Notation occSite := lin3x05_site.occSite.
Local Notation occCase := lin3x05_site.occCase.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Notation frontFW := lin3v18_facew.frontFW.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation gfront := lin3i42_link.gfront.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation slots := lin3e720_land.slots.
Local Notation winFW := lin3v18_facew.winFW.
Local Notation entryO := lin3x05_face.entryO.
Local Notation stopPassO := lin3xs6_z_x05_face.stopPassO.
Local Notation finalK k := (lin3e668_law.finalCall (rootDate k)).
Local Notation levelT := lin3ya0_z_w48_c_w12_level.levelT.
Local Notation fronts := lin3w48_c_w12_level.fronts.
Definition routeOK n z (M:Z) (fr:lin3f27_link.front) (qe u0:nat) (sv:lin3e257_budget.fields) (mm h:nat) (w2:lin3f27_fold.rowD) : Prop :=
 let k:=level n in let T:=dP (profile k (S z)) in
 forall w (R:list run) mid,lin3xs6_z_v15_faceg.passedG n M fr qe u0 sv mm h (lin3f27_fold.rowsRuns (rowsW k z w2) (runsZ T w R)) mid ->
 exists dst q' b,mid -[tm]->* dst /\ winFW n z qe u0 sv mm w2 q' /\ lin3xs6_z_i44_tape.atGM M (S n) (13+Z.of_nat z) T (lin3f27_link.F1,b) q' (runsZ T w R) dst.
Theorem route_link n z M fr qe u0 sv mm h w2 lo hi :
 let k:=level n in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 u0<mm -> h<=u0/2+1 -> fr<>lin3f27_link.FV -> lin3xs6_z_v13_link.rowGuardV 9%Z d r u0 h mm sv (fr,3) (lo+2*(3+z)+1) hi ->
 lin3xs6_z_xb7_link.linkOK 10%Z (Pnx (upperP k)) (lin3i42_link.botG (lin3f27_link.FE,3) sv) (lin3f27_link.F1,3) lo (hi+lin3f27_link.rowGrow d r u0 mm) (rowsW k z w2) ->
 lo+2*(3+z)+1<=qe<=hi -> routeOK n z M fr qe u0 sv mm h w2.
Proof.
 intros k d r Cm Hh Nf G1 Lk Qw w R mid At. set (T:=dP (profile k (S z))).
 unfold lin3xs6_z_v15_faceg.passedG in At. cbv zeta in At. fold k in At. fold d r in At. fold T in At.
 set (ws:=rowsW k z w2) in *.
 assert (Len:length ws=3+z) by (apply lin3v18_facew.rowsW_len).
 rewrite <-Len in G1,Qw. change (upperP k) with (upperP (S (S n)+2)) in At,Lk.
 destruct (lin3xs6_z_xb7_link.met_front_rowsK (lin3f27_link.F1,3) M (S n) fr qe _ _ _ h mm _ ws lo hi (runsZ T w R) mid (lin3i08_join.root_scale k)
   Cm Hh Nf G1 Lk Qw At) as (dst & q' & Go & B1 & B2 & B3 & End).
 rewrite Len in End,B3. change (upperP (S (S n)+2)) with (upperP k) in End.
 rewrite lin3i48_shape.scale_top in End. fold T in End.
 replace (10+Z.of_nat (3+z))%Z with (13+Z.of_nat z)%Z in End by (clear;lia).
 exists dst,q',3. split;[exact Go|]. split;[|exact End]. unfold lin3v18_facew.winFW. cbv zeta. fold k ws. split;[exact B3|exact B2].
Qed.
Theorem face_nextR n z M fr qe u0 sv mm h w2 (t:bool) u r0 U (R:list run) (c:Q*tape) :
 let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3v14_face.shapeF n z -> stopPassO n z M fr qe u0 sv mm h w2 -> routeOK n z M fr qe u0 sv mm h w2 -> frontFW n z qe u0 sv mm w2 ->
 lin3v14_face.capF n (S z) M ->
 Wk n z t u -> c0 -[tm]->+ c -> lin3x05_site.occSite n U c ->
 lin3e785_join.entryInfo k t u z Inner (lin3f49_tail.savedV t u r0 k z) R U ->
 exists dst,c -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros k Ek N4 Z1 Zc (X & T3 & F4 & Ab) Pass Gd Fr Cap Bi Start Site Info.
 destruct (lin3i48_shape.info_shape k t u r0 z R U Ek X T3 F4 Ab Info) as (w & Full & St & EU).
 destruct (Pass U w R c Site EU) as (mid & Run & Pa).
 destruct (Gd w R mid Pa) as (e & q' & b & Go & Wq & At).
 pose proof (Fr q' Wq) as Q. cbv zeta in Q.
 destruct (lin3xs6_z_v14_face.top_any n z q' Ek Zc Q) as (Q1 & Q2 & Uq & Room).
 pose proof (progress_evstep_trans _ _ _ _ Run Go) as Run1.
 destruct (lin3xs6_z_v11_rear.top_nextA (13+Z.of_nat z) M n z (jxOf n) (S z) (Wk (S n) (S z)) t u r0 w R q' b e Ek N4 ltac:(lia)
   Full St Q1 Q2 Uq Room (lin3v05_end.ice_exp n ltac:(lia)) (lin3v14_face.end_any n z q' t u r0 Ek Z1 Q Bi) Cap
   (progress_trans _ _ _ _ Start Run1) At) as (dst & Run2 & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Run1 Run2)|exact Nx].
Qed.
Theorem face_next_iceR n z M fr qe u0 sv mm h w2 u r0 U (R:list run) (c:Q*tape) :
 let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 lin3v14_face.shapeF n z -> stopPassO n z M fr qe u0 sv mm h w2 -> routeOK n z M fr qe u0 sv mm h w2 -> frontFW n z qe u0 sv mm w2 ->
 lin3v14_face.capF n (S z) M ->
 lin3e690_price.affordable k z true u -> c0 -[tm]->+ c -> lin3x05_site.occSite n U c ->
 lin3i14_e785_join.entryInfo k true u z Inner (lin3i14_f49_tail.savedV true u r0 k z) R U ->
 exists dst,c -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros k Ek N4 Z1 Zc (X & T3 & F4 & Ab) Pass Gd Fr Cap Af Start Site Info.
 destruct (lin3i48_level.info_shape_ice k u r0 z R U Ek X T3 F4 Ab Info) as (w & Full & St & EU).
 destruct (Pass U w R c Site EU) as (mid & Run & Pa).
 destruct (Gd w R mid Pa) as (e & q' & b & Go & Wq & At).
 pose proof (Fr q' Wq) as Q. cbv zeta in Q.
 destruct (lin3xs6_z_v14_face.top_any n z q' Ek Zc Q) as (Q1 & Q2 & Uq & Room).
 pose proof (progress_evstep_trans _ _ _ _ Run Go) as Run1.
 assert (U1:1<=u).
 { unfold lin3e690_price.affordable,lin3e690_price.lowAt in Af. clear - Af. lia. }
 destruct (lin3i21_kind.ice_rear_any u r0 k z R U1 Ek St) as (p & Wp & Sf).
 destruct (lin3xs6_z_v11_rear.top_next_regularA (13+Z.of_nat z) M n z (S z) (Wk (S n) (S z)) w R q' b e Ek ltac:(lia)
   Full Q1 Q2 Uq Room (lin3v14_face.end_ice_any n z q' u p R Ek Z1 Q Af Wp Sf) Cap
   (progress_trans _ _ _ _ Start Run1) At) as (dst & Run2 & Nx).
 exists dst. split;[exact (progress_trans _ _ _ _ Run1 Run2)|exact Nx].
Qed.
Theorem face_stepR n0 z M fr qe u0 sv mm h w2 (src:Q*tape) :
 let n:=S n0 in let k:=level n in
 k=z+7 -> 4<=n -> 1<=z -> (Z.of_nat z+16<=Z.of_nat z+16)%Z ->
 entryO n z -> lin3v14_face.shapeF n z ->
 stopPassO n z M fr qe u0 sv mm h w2 -> routeOK n z M fr qe u0 sv mm h w2 -> frontFW n z qe u0 sv mm w2 -> lin3v14_face.capF n (S z) M ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k Ek N4 Z1 Zc (EP & S2 & RC) Sh Pass Gd Fr Cap Start Nx.
 destruct Nx as [(b & v & T & I & Bv & _ & W)|(u & gd & _ & W)].
 - assert (Zo:lin3e769_width.outputRoute z false=Inner).
   { unfold lin3e769_width.outputRoute. destruct z as [|z'];[lia|reflexivity]. }
   rewrite Zo in W.
   destruct (lin3x05_face.entry_to_occ n b v _ _ z Inner src W EP S2 RC)
     as (c & R & U & edge & _ & Data & _ & Site & Reach).
   destruct (face_nextR n z M fr qe u0 sv mm h w2 b v _ U R edge Ek N4 Z1 Zc Sh Pass Gd Fr Cap Bv
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
 - assert (EP':lin3i14_e785_join.entryPrices k z Inner) by exact EP.
   destruct (lin3x05_face.entry_to_occ_ice n true u _ _ z Inner src W EP' S2 RC)
     as (c & R & U & edge & _ & Data & _ & Site & Reach).
   assert (Af:lin3e690_price.affordable k z true u).
   { destruct W as (_ & Bd'). cbn [lin3i14_e756_wide.band] in Bd'. exact (proj1 (proj2 (proj2 Bd'))). }
   destruct (face_next_iceR n z M fr qe u0 sv mm h w2 u _ U R edge Ek N4 Z1 Zc Sh Pass Gd Fr Cap Af
     (progress_trans _ _ _ _ Start Reach) Site Data) as (dst & Run & Nx).
   exists dst. split;[exact (progress_trans _ _ _ _ Reach Run)|exact Nx].
Qed.
Theorem front_bandR n z fr qe u0 sv h lo hi v :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> rootDate k<=u0<=S (rootDate k) ->
 u0<S q -> h<=u0/2+1 -> lin3xs6_z_v13_link.rowGuardV 9%Z (lowD k 3) (lin3e504_hist.due k 0) u0 h (S q) sv (fr,3) lo hi ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 frontFW n z qe u0 sv (S q) (secondOcc k).
Proof.
 intros k q K U0 Cm Hh G1 V1 V2 QL QH. subst k q.
 pose proof (lin3x05_pass.occ_grow (level n) z ltac:(lia)) as LG.
 pose proof (lin3v06_grow.coarse_all n z K) as (R1 & R2 & R3 & Cn & G).
 unfold frontFW. cbv zeta. intros q' W.
 unfold winFW in W. cbv zeta in W. destruct W as [Lo Hi].
 cbn [lin3i42_low.rowsLowG lin3f27_fold.rowsGrow] in Lo,Hi.
 cbv zeta in R1,R2,R3,Cn,G,G1.
 unfold lin3i48_shape.rootRow in G. cbn [lin3f27_fold.rowsGrow] in G.
 destruct G1 as (_ & _ & _ & _ & Gw & _).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gw) as Sv0. clear Gw.
 assert (Sv:lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) u0
   (u0/2) (S (lastTurn (level n))-u0)<=u0/2+1).
 { revert Sv0. destruct (S (lastTurn (level n))-u0) as [|a].
   - intros _. cbn [lin3e716_iter.savedCount]. lia.
   - intro Sv0. change (lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) u0
       (u0/2) (S a)) with (lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0)
       u0 h (S a)). lia. }
 clear Sv0.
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
 revert Lo Hi LG. generalize (lin3i42_low.rowsLowG (rowsW (level n) z (secondOcc (level n)))),
  (lin3f27_fold.rowsGrow (rowsW (level n) z (secondOcc (level n)))). intros low' grow' Lo Hi LG.
 revert Lo Hi LG G Sv QL QH R1 R2 R3 Cn C1 C2 TL EY EX EP EN HF HT L1 L2 Hz N K FX F5 V1 V2 Cm Hh U0.
 generalize (4^(5+z)),(P0K (level n)),(PK (level n)+3),(Pnx (PK (level n))+3),(dP (profile (level n) (S z))),
  (rootDate (level n)),(lastTurn (level n)),(cntA (S n) false),
  (lin3i42_low.rowsLowG (lin3i48_shape.rowsOf (level n) z)),
  (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf (level n) z)).
 generalize (Pnx (PK (level n))),(PK (level n)).
 intros pn pk F p0 X Y T C q c low grow. intros.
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
Section Root.
Variables (n0 z:nat) (src:Q*tape) (X F U2 U3 U4:Z) (us:list Z) (M:Z) (fr:lin3f27_link.front) (qe h:nat).
Local Notation n := (S n0).
Local Notation k := (level n).
Local Notation q := (lastTurn k).
Local Notation C := (rootDate k).
Hypothesis Kz : k=z+7.
Hypothesis Z1 : 1<=z.
Hypothesis Zb : (Z.of_nat z+16<=Z.of_nat z+16)%Z.
Hypothesis P64 : (64<=lin3e83_law.pK k)%Z.
Hypothesis EX : lin3e83_law.pK k=X.
Hypothesis EF : Z.of_nat (finalK k)=F.
Hypothesis Fl : fronts U4 us z=lin3f27_link.F1.
Hypothesis LP : lin3xs6_z_ex4_pass.both n M fr qe.
Hypothesis Sz : lin3ex4_pass.sizeP n z M fr qe h.
Hypothesis Start : c0 -[tm]->+ src.
Hypothesis Nx : nextAt n0 z false (Wk n z) src.
Theorem occ_stepZ : C mod 4=3 -> lin3x05_cross.occRoot k -> levelT k z X F U2 U3 U4 us=true -> lin3ya0_z_xp7_gone.goneTwoT k (F+1)%Z X=true ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros M3 Rt T G. assert (K:7<=k) by (clear - Kz;lia). assert (N4:4<=n) by (clear - Kz Z1;unfold level in Kz;lia).
 destruct Sz as (Nf & Hh & (W1 & W2) & (V1 & V2) & (Q1 & Q2) & Cap).
 pose proof Rt as (Case & X4 & Big & Lq & Toll).
 assert (C12:12<=C) by (clear - Big;lia).
 destruct (lin3xs6_z_w48_c_w16_fold.occ_sizes n z qe h Kz Hh W1 W2) as (S1 & S2 & S3 & _).
 pose proof (lin3w03_size.root_floor k z) as Rf.
 assert (Fr:lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))=(lin3f27_link.FE,3)).
 { destruct (lin3x05_guard.occ_slots k K C12 ltac:(clear - M3;pose proof (Nat.div_mod_eq C 4);pose proof (Nat.div_mod_eq C 2);pose proof (Nat.mod_upper_bound C 2 ltac:(lia));lia) X4) as (_ & [(M1 & _)|(_ & A)]);[|exact A].
   exfalso. clear - M1 M3. lia. }
 set (lo:=qe-(2*(3+z)+1)).
 assert (Win:lo+2*(3+z)+1<=qe<=qe) by (unfold lo;clear - S1;lia).
 destruct (lin3xs6_z_x05_guard.occ_guard k fr (lo+2*(3+z)+1) qe K Case X4 Big Lq Nf
   ltac:(change (dP (lowD k 3)) with (upperP k);unfold lo;revert S1 Rf;clear;generalize (dP (profile k (S z))) (Pnx (upperP k));intros;lia) S3) as (Cq & H2 & Gu & _).
 assert (Lk:lin3xs6_z_xb7_link.linkOK 10%Z (Pnx (upperP k)) (lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S C))) (lin3f27_link.F1,3) lo
   (qe+lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) (S C) (S q)) (rowsW k z (secondOcc k))).
 { rewrite Fr. apply (lin3ya0_z_xp7_gone.link_rowsOZ k z X F U2 U3 U4 us lin3f27_link.FE lo _ K Kz M3 C12 EX EF T G Fl);[discriminate|unfold lo;clear - S1;lia|].
   clear - S2. lia. }
 pose proof (route_link n z M fr qe (S C) (slots k (S C)) (S q) (mk2 (S C)) (secondOcc k) lo qe ltac:(clear - Cq;lia) H2 Nf Gu Lk Win) as Ro.
 exact (face_stepR n0 z M fr qe (S C) (slots k (S C)) (S q) (mk2 (S C)) (secondOcc k) src Kz N4 Z1 Zb
   (lin3ya0_z_w48_c_w16_fold.occ_entry n z X F U2 U3 U4 us K Kz EX EF T Rt) (lin3ya0_z_w48_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (lin3xs6_z_x05_pass.pass_occ n z M fr qe K ltac:(clear - Cq;lia) Toll (proj2 LP)) Ro
   (front_bandR n z fr qe (S C) (slots k (S C)) (mk2 (S C)) _ _ _ Kz ltac:(clear;lia) ltac:(clear - Cq;lia) H2 Gu V1 V2 Q1 Q2) Cap Start Nx).
Qed.
Theorem occ_three_highZ : C mod 4=3 -> lin3w48_c_w43_level.highBand k -> levelT k z X F U2 U3 U4 us=true -> lin3ya0_z_xp7_gone.goneTwoT k (F+1)%Z X=true ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros M3 Band T G. assert (K:7<=k) by (clear - Kz;lia).
 destruct (lin3ya0_z_w48_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & _).
 exact (occ_stepZ M3 (lin3xo5_root.occ_root_high n z Kz M3 Band Tl (lin3w23_marker.last_marker k K P64)) T G).
Qed.
End Root.
End WidthS.
