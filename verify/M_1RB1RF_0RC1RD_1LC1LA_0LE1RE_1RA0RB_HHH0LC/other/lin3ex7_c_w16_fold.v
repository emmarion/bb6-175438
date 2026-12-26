From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_blocks lin3e221_loop lin3e223_cycle lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e41_tow lin3e456_mar lin3e504_hist lin3e584_row lin3e659_bound lin3e668_law lin3e671_law lin3e699_guard lin3e700_space lin3e705_end lin3e714_train lin3e716_iter lin3e720_land lin3e787_stop lin3e83_law lin3ex7_c_w12_level lin3ex7_c_w13_fold lin3ex7_c_w16_occrow lin3ex7_pow lin3f01_guard lin3f01_site lin3f16_older lin3f27_fold lin3f27_link lin3i09_gate lin3i09_last lin3i22_rear lin3i42_link lin3i48_shape lin3r_rules lin3v05_end lin3v05_front lin3v06_coarse lin3v14_cross lin3v18_facew lin3v18_second lin3w03_size lin3w11_size lin3x05_case lin3x05_cross lin3x05_face lin3x05_guard lin3x05_last lin3x05_pass lin3x05_shape lin3x05_slot.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e668_law lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard lin3e700_space.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn rearAfter lin3e716_seed.rootSeed.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e227_relay lin3e700_space.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e223_cycle lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e221_blocks lin3e787_stop.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_cycle lin3e223_place lin3e221_blocks lin3e83_law lin3e35_kap lin3e700_space lin3e705_end lin3e787_stop.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e700_space lin3e716_iter.
Local Open Scope nat_scope.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Local Notation levelT := lin3ex7_c_w12_level.levelT.
Local Notation CrossTwo := lin3e787_stop.CrossTwo.
Local Notation secondOcc := lin3x05_pass.secondOcc.
Local Notation rowsW := lin3v18_facew.rowsW.
Local Notation slots := lin3e720_land.slots.
Local Open Scope nat_scope.
Theorem stop_facts n z : let m:=S n in let k:=level n in let q:=lastTurn k in
 let d:=twoExtra (S (S (3+2*q))) in let j:=nextEight (20+8*q+8) in
 k=z+7 -> lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_guard.tailArith k q CrossTwo ->
 lin3f01_site.tailGuard n q CrossTwo /\ partialSpace n q /\ 2*(18+4*q)+12<=cntA m false /\
 lin3e223_cycle.gates k (20+8*q+8) (S (S (3+2*q))) /\ enables k j d /\ ~enables k (j+2) (S d) /\ 4<=turnsLeft m (S (18+4*q)) /\
 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q.
Proof.
 intros m k q d j Kz Stop Ar. assert (K:7<=k) by (clear - Kz;lia).
 pose proof (lin3e700_space.room_to_cross n K) as Room. pose proof (lin3f01_site.last_room n K) as Cnt. fold k in Room,Cnt. fold q in Room,Cnt.
 split;[exact (lin3f01_guard.arith_guard n q CrossTwo Room Cnt Ar)|]. split;[exact Room|]. split;[exact Cnt|].
 split;[exact (lin3i09_gate.gates_last k K)|]. split;[exact (lin3i09_gate.enables_two k K Stop)|].
 split.
 { pose proof (lin3e787_stop.stop_exact k q K eq_refl) as S0. rewrite Stop in S0.
   unfold lin3e787_stop.stopSpec in S0. cbv zeta in S0. destruct S0 as [_ Two]. unfold j,d,nextEight,twoExtra.
   replace (20+8*q+8+8+2) with (20+8*(q+2)+2) by (clear;lia).
   replace (S (S (S (S (3+2*q))))) with (3+2*(q+2)) by (clear;lia). exact Two. }
 split.
 - assert (N:n=z+3) by (unfold k,level in Kz;lia).
   destruct (lin3v05_front.cnt_closed m) as [C1 _].
   pose proof (lin3v06_coarse.dates_digits n z Kz) as (_ & _ & _ & D4). cbv zeta in D4. fold k in D4. fold q in D4.
   destruct (lin3w11_size.turns_near m q (S (18+4*q))) as (_ & T2).
   + pose proof (lin3v06_coarse.level_system n z Kz) as (_ & FZ & _). cbv zeta in FZ.
     replace (m+2) with (S (5+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
     assert (Em:m=z+4) by (unfold m;lia). revert C1 D4 FZ Em. generalize (4^(5+z)) (cntA m false). clear. intros. lia.
   + clear. lia.
   + pose proof (lin3v06_coarse.level_system n z Kz) as (_ & FZ & _). cbv zeta in FZ.
     replace (m+2) with (S (5+z)) in C1 by (unfold m;lia). rewrite Nat.pow_succ_r' in C1.
     assert (Em:m=z+4) by (unfold m;lia). revert C1 D4 FZ Em T2. generalize (4^(5+z)) (cntA m false) (turnsLeft m (S (18+4*q))). clear. intros. lia.
 - apply (lin3i09_last.two_marker k q K eq_refl).
   unfold lin3e787_stop.chooseStop in Stop. cbv zeta in Stop.
   repeat (match type of Stop with context[Z.leb ?x ?y]=>destruct (Z.leb_spec x y) end;try discriminate). assumption.
Qed.
Theorem occ_sizes n z qe h : level n=z+7 ->
 let k:=level n in let q:=lastTurn k in let C:=S (rootDate k) in let T:=dP (profile k (S z)) in let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 let u:=turnsLeft (S n) h in let gr:=lin3f27_link.rowGrow d r C (S q) in let gs:=lin3f27_fold.rowsGrow (rowsW k z (secondOcc k)) in
 18+4*q<=h<=18+4*q+4 ->
 PK k+3+u*(PK k+3)<=qe -> qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20 ->
 T+39+(2*(3+z)+1)<=qe /\ qe+gr+gs+gs+4<=lin3e714_train.limit (Pnx (upperP k)) /\ qe+gr+3<=lin3e714_train.limit (upperP k) /\
 qe+wideMarker d r q+2<=lin3e714_train.limit (upperP k).
Proof.
 intros Kz k q C T d r u gr gs Hh Q1 Q2. assert (K:7<=k) by (unfold k;clear - Kz;lia).
 destruct (lin3w11_size.stop_sizes n z qe h (S q) Kz Hh (conj (le_n _) (le_S _ _ (le_n _))) Q1 Q2) as (A & B & B2). cbv zeta in A,B,B2. fold k q d r T in A,B,B2.
 pose proof (lin3x05_pass.occ_grow k z K) as G. fold gs in G.
 pose proof (lin3w03_size.limit_up k z Kz) as L. fold T in L.
 pose proof (lin3w03_size.root_floor k z) as F. fold T in F.
 pose proof (lin3v06_coarse.dates_digits n z Kz) as (D1 & D2 & D3 & D4). cbv zeta in D1,D2,D3,D4. fold k q in D1,D2,D3,D4.
 pose proof (lin3f16_older.last_small k) as Ls. fold q in Ls.
 assert (F5:1024<=4^(5+z)).
 { pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(lia) ltac:(lia)) as H5. change (4^5) with 1024 in H5. exact H5. }
 assert (Cq:S (rootDate k)<q) by (revert D2 D3 F5;generalize (4^(5+z));clear;intros;lia).
 assert (L2:2*lin3e714_train.limit (upperP k)<=lin3e714_train.limit (Pnx (upperP k))).
 { unfold lin3e714_train.limit. replace (4*Pnx (upperP k)+16) with (2*(2*(4*upperP k+16)-8)) by (unfold Pnx;lia).
   generalize (upperP k). clear. intro p. rewrite !Nat.pow_2_r. nia. }
 assert (Eg:gr+(dP d+3)<=lin3f27_link.rowGrow d r (rootDate k) (S q)+1 /\ wideMarker d r q<=gr).
 { unfold gr,C,lin3f27_link.rowGrow.
   replace (S q-S (rootDate k)) with (S (q-S (rootDate k))) by (clear - Cq;lia).
   replace (S q-rootDate k) with (S (S (q-S (rootDate k)))) by (clear - Cq;lia).
   cbn [lin3e716_iter.savedCount].
   replace (S (rootDate k)+(q-S (rootDate k))) with q by (clear - Cq;lia).
   replace (rootDate k+S (q-S (rootDate k))) with q by (clear - Cq;lia).
   pose proof (Nat.div_mod_eq (rootDate k) 2) as E1. pose proof (Nat.div_mod_eq (S (rootDate k)) 2) as E2.
   pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(clear;lia)) as E3. pose proof (Nat.mod_upper_bound (S (rootDate k)) 2 ltac:(clear;lia)) as E4.
   rewrite (Nat.mul_succ_l (S (q-S (rootDate k)))).
   set (w:=S (q-S (rootDate k))*(dP d+3)). clearbody w. set (j:=wideMarker d r q). clearbody j. set (p:=dP d). clearbody p.
   set (a1:=rootDate k/2) in *. set (a2:=S (rootDate k)/2) in *. set (b1:=rootDate k mod 2) in *. set (b2:=S (rootDate k) mod 2) in *. clearbody a1 a2 b1 b2.
   clear - E1 E2 E3 E4. lia. }
 destruct Eg as (Eg & Ew). change (dP d) with (Pnx (PK k)) in Eg.
 assert (Pq:q<=Pnx (PK k)) by (unfold Pnx,PK;clear - Ls;lia).
 change (upperP k) with (Pnx (PK k)) in F. unfold Pnx at 1 in F.
 split;[exact A|].
 revert B B2 G L F L2 Eg Ew Cq Pq. fold k in q.
 generalize (lin3f27_link.rowGrow d r (rootDate k) (S q)) (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z)) (wideMarker d r q)
  (lin3e714_train.limit (upperP k)) (lin3e714_train.limit (Pnx (upperP k))) (Pnx (PK k)) (rootDate k).
 clearbody gr gs T q. clear. intros. lia.
Qed.
Theorem occ_rowsO n z X F U2 U3 U4 us qe h :
 let k:=level n in let q:=lastTurn k in let u:=turnsLeft (S n) h in
 7<=k -> k=z+7 -> rootDate k mod 4=3 -> (lin3x05_guard.contact k<=4*4^Z.of_nat (upperP k))%Z ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w12_level.cutT k 0 U2 (F+2)%Z X=true ->
 lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 18+4*q<=h<=18+4*q+4 -> PK k+3+u*(PK k+3)<=qe -> qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20 ->
 lin3x05_cross.occRows n z qe (qe-(2*(3+z)+1)) qe
  (qe+lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) (S (rootDate k)) (S q)+lin3f27_fold.rowsGrow (rowsW k z (secondOcc k))) (lin3ex7_c_w13_fold.rowFs U2 U3 U4 us z).
Proof.
 intros k q u K Kz M3 Band EX EF T T2 Fl Hh Q1 Q2.
 destruct (occ_sizes n z qe h Kz Hh Q1 Q2) as (S1 & S2 & S3 & _). fold k in S1,S2,S3. fold q in S1,S2,S3.
 pose proof (lin3w03_size.root_floor k z) as Rf.
 assert (C12:12<=rootDate k).
 { pose proof (lin3x05_shape.root_big n z Kz) as Bg. fold k in Bg. clear - Bg;lia. }
 assert (Fr:lin3i42_link.botG (lin3f27_link.FE,3) (slots k (S (rootDate k)))=(lin3f27_link.FE,3)).
 { destruct (lin3x05_guard.occ_slots k K C12 ltac:(clear - M3;pose proof (Nat.div_mod_eq (rootDate k) 4);pose proof (Nat.div_mod_eq (rootDate k) 2);pose proof (Nat.mod_upper_bound (rootDate k) 2 ltac:(lia));lia) Band) as (_ & [(M1 & _)|(_ & A)]);[|exact A].
   exfalso. clear - M1 M3. lia. }
 destruct (lin3ex7_c_w12_level.parts k z X F U2 U3 U4 us K Kz T) as (_ & B2 & _).
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (V2 & _).
 pose proof (lin3ex7_c_w16_occrow.row_twoG k X (S (lin3e668_law.finalCall (S (rootDate k)))) (F+2)%Z U2 K EX V2
   ltac:(rewrite (lin3x05_slot.final_next _ C12 M3);clear - EF;lia) (lin3v18_second.horizon_final k K) T2 B2) as R2.
 unfold lin3x05_cross.occRows. cbv zeta. fold k. fold q.
 change (dP (lowD k 3)) with (upperP k).
 split;[|split;[exact S3|]].
 { revert S1 Rf. clear. generalize (dP (profile k (S z))) (Pnx (upperP k)). intros. lia. }
 rewrite Fr. unfold lin3x05_last.rowsO. cbv zeta. fold k.
 split;[|split;[apply le_n|split;[clear - S1;lia|]]].
 - apply (lin3w03_size.all_okL2 (rowsW k z (secondOcc k)) (lin3ex7_c_w13_fold.rowFs U2 U3 U4 us z) 10%Z (Pnx (upperP k)) (lin3f27_link.FE,3)).
   + pose proof (lin3ex7_c_w12_level.level_rows k z X F U2 U3 U4 us K Kz EX EF T lin3f27_link.FE) as Rows.
     unfold lin3i48_shape.rowsOf,lin3i48_shape.secondRow in Rows. cbv zeta in Rows. cbn [lin3w03_size.rowsAll2] in Rows. destruct Rows as (_ & _ & _ & Rest).
     destruct (R2 lin3f27_link.FE) as (G2 & E2).
     unfold lin3v18_facew.rowsW,secondOcc,lin3ex7_c_w13_fold.rowFs. cbv zeta. cbn [lin3w03_size.rowsAll2].
     split;[reflexivity|]. split;[exact G2|]. split;[exact E2|exact Rest].
   + rewrite lin3v18_facew.rowsW_len,(lin3i48_shape.scale_top k z). clear - S1. lia.
   + clear - S2. lia.
 - exact (lin3ex7_c_w13_fold.last_front U2 U3 U4 us z _ Fl).
Qed.
Theorem occ_entry n z X F U2 U3 U4 us : let k:=level n in 7<=k -> k=z+7 ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3x05_cross.occRoot k -> lin3x05_face.entryO n z.
Proof.
 intros k K Kz EX EF T Rt. destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & Ok & _).
 unfold lin3x05_face.entryO. cbv zeta. fold k.
 split;[exact (lin3ex7_c_w12_level.level_entry k z X F U2 U3 U4 us K Kz EX EF T)|]. split;[exact Ok|exact (proj1 Rt)].
Qed.
Theorem occ_root_from n z X F U2 U3 U4 us : let k:=level n in let q:=lastTurn k in
 7<=k -> k=z+7 -> rootDate k mod 4=3 -> lin3x05_case.lowBand k -> 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) q ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3x05_cross.occRoot k /\ lin3x05_face.entryO n z.
Proof.
 intros k q K Kz M3 Band Lq EX EF T.
 destruct (lin3ex7_c_w12_level.row2 k z X F U2 U3 U4 us K Kz EX EF T) as (_ & Tl & Ok & _).
 pose proof (lin3x05_shape.occ_root_low n z Kz M3 Band Tl Lq) as Rt. split;[exact Rt|].
 exact (occ_entry n z X F U2 U3 U4 us K Kz EX EF T Rt).
Qed.
Theorem occ_fold_two_step n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3e787_stop.chooseStop k q=CrossTwo -> lin3f01_guard.tailArith k q CrossTwo ->
 rootDate k mod 4=3 -> lin3x05_case.lowBand k ->
 pK k=X -> Z.of_nat (finalK k)=F -> levelT k z X F U2 U3 U4 us=true -> lin3ex7_c_w12_level.cutT k 0 U2 (F+2)%Z X=true ->
 lin3ex7_c_w12_level.fronts U4 us z=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ lin3i22_rear.nextAt n (S z) false (lin3v05_end.Wk (S n) (S z)) dst.
Proof.
 intros n k q Kz K4 Z1 Zb Stop Ar M3 Band EX EF T T2 Fl Start Nx. assert (K:7<=k) by (clear - Kz Z1;lia).
 destruct (stop_facts n z Kz Stop Ar) as (Tg & Room & Cnt & Gt & En & Nen & U4' & Lq).
 destruct (occ_root_from n z X F U2 U3 U4 us K Kz M3 Band Lq EX EF T) as (Rt & Ew).
 assert (Hh:18+4*q<=S (18+4*q)<=18+4*q+4) by (clear;lia).
 assert (Q1:PK k+3+turnsLeft (S n) (S (18+4*q))*(PK k+3)<=lin3v14_cross.qeCrossF n).
 { unfold lin3v14_cross.qeCrossF. cbv zeta. fold k. fold q. generalize (turnsLeft (S n) (S (18+4*q))*(PK k+3)). clear. intros. lia. }
 assert (Q2:lin3v14_cross.qeCrossF n<=lin3e456_mar.sweep_size (S n)+4*PK k+11+turnsLeft (S n) (S (18+4*q))*(PK k+3)+2*q+20).
 { unfold lin3v14_cross.qeCrossF,lin3e227_relay.twoExtra. cbv zeta. fold k. fold q. generalize (turnsLeft (S n) (S (18+4*q))*(PK k+3)). clear. intros. lia. }
 destruct (occ_sizes n z _ _ Kz Hh Q1 Q2) as (_ & _ & _ & Lim).
 exact (lin3x05_cross.occ_cross_fold n0 z src _ _ _ _ Kz K4 Z1 Zb Stop Tg Room Cnt Ar Gt En Nen U4' Lim Rt Ew
   (lin3ex7_c_w12_level.shape_of n z X F U2 U3 U4 us K Kz EX EF T)
   (occ_rowsO n z X F U2 U3 U4 us _ _ K Kz M3 (lin3x05_case.low_four k Band) EX EF T T2 Fl Hh Q1 Q2) Start Nx).
Qed.
End WidthS.
