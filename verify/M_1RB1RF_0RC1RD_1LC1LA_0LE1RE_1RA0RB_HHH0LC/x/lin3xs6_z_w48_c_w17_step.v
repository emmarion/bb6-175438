(* lin3xs6_z_w48_c_w17_step: lin3w48_c_w17_step WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3w48_c_w17_step. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e221_loop lin3e223_place lin3e35_kap lin3e565_tail lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e668_law lin3e671_law lin3e695_law lin3e699_guard lin3e729_caller lin3e765_back lin3e786_switch lin3e786_test lin3e787_stop lin3e83_law lin3f01_guard lin3f18_sweep lin3f27_link lin3xs6_z_f27_link lin3f34_entry lin3f34_rows lin3f58_third lin3i22_rear lin3r_rules lin3v05_end lin3v19_floor lin3v23_chain lin3xs6_z_v23_chain lin3v23_low lin3xs6_z_v23_low lin3v23_rows lin3xs6_z_v23_rows lin3v23_rowt lin3xs6_z_v23_rowt lin3v23_unpaid lin3xs6_z_v23_unpaid lin3w07_rows lin3xs6_z_w07_rows lin3w11_rows lin3w12_rowg lin3xs6_z_w12_rowg lin3w17_low lin3w48_c_w11_tests lin3w48_c_w12_level lin3xs6_z_w48_c_w12_level lin3w48_c_w14_dec lin3xs6_z_w48_c_w14_dec lin3w48_c_w14_facts lin3xs6_z_w48_c_w14_facts lin3w48_c_w17_rest lin3xs6_z_w48_c_w17_rest lin3w48_c_w17_two lin3x04_dec lin3xs6_z_x04_dec.
From L3 Require Import lin3e786_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e35_kap lin3e223_place lin3e671_law.
Import ListNotations.
From L3 Require Import lin3e695_law.
From L3 Require Import lin3e653_find lin3e695_law lin3e671_law lin3f18_sweep.
From L3 Require Import lin3e668_law lin3e786_switch.
From L3 Require Import lin3e653_start lin3e565_tail.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e671_law lin3e786_switch lin3e223_place lin3e83_law lin3e35_kap lin3e787_stop lin3e699_guard lin3f01_guard.
From L3 Require Import lin3f01_guard lin3e695_law lin3e653_find lin3f18_sweep.
From L3 Require Import lin3e653_start lin3e786_switch lin3e668_law.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e653_start lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3f34_rows lin3f34_entry lin3e584_row lin3e786_switch lin3e786_test lin3e695_law lin3e787_stop lin3f01_guard lin3f18_sweep.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e729_caller lin3f58_third lin3e765_back lin3f34_rows lin3f34_entry lin3e653_site lin3e653_find lin3e653_start lin3e565_tail.
From L3 Require Import lin3e584_plan lin3f34_entry lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3w48_c_w14_dec lin3xs6_z_w48_c_w14_dec.
From L3 Require Import lin3w48_c_w17_step.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e554_source.initialUpper lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3f01_enter.trailIndex lin3f01_trail.headFits lin3e699_pin.measured.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lastTurn lin3e671_law.rootDate P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg limitAt fourthAge.
Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation indexAge := lin3e765_back.indexAge.
Local Notation fourthAge := lin3e653_site.fourthAge.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation frontOf := lin3w12_rowg.frontOf.
Local Notation finalK k := (lin3e668_law.finalCall (lin3e671_law.rootDate k)).
Section Dec.
Variables (n z:nat) (X U2 U3 U4:Z) (us:list Z).
Hypothesis Kz : level n=z+7.
Hypothesis K : 7<=level n.
Hypothesis EX : pK (level n)=X.
Hypothesis E2 : Z.of_nat (horizonX (level n))=U2.
Hypothesis T : lin3xs6_z_w48_c_w17_rest.restT (level n) z X U2 U3 U4 us=true.
Hypothesis Ct : lin3w48_c_w14_facts.childT (level n) U4 us z=true.
Local Notation k := (level n).
Local Notation fronts := (lin3w48_c_w12_level.fronts U4 us).
Lemma rows_up a : forall i,i+a<=z ->
 lin3v23_rows.rowsDec4 (fronts i) (List.map (ordRow k) (List.seq i a)) /\
 lin3v23_rowt.rowsFront4 (fronts i) (List.map (ordRow k) (List.seq i a))=fronts (i+a).
Proof.
 induction a as [|a IH];intros i Hi.
 - cbn [List.seq List.map lin3v23_rows.rowsDec4 lin3v23_rowt.rowsFront4]. rewrite Nat.add_0_r. exact (conj Logic.I eq_refl).
 - destruct (IH (S i) ltac:(lia)) as (Dc & Fr).
   destruct (lin3xs6_z_w48_c_w17_rest.above_facts k z X U2 U3 U4 us K Kz EX E2 T i Ct ltac:(lia)) as (N & _ & Case). cbv zeta in N,Case.
   cbn [List.seq List.map]. unfold ordRow at 1 3. unfold rowOf. cbv zeta.
   cbn [lin3v23_rows.rowsDec4 lin3v23_rowt.rowsFront4].
   set (d:=profile k (S i)) in *. set (r:=amount k (S i)) in *. set (m:=indexAge k i) in *.
   assert (R:lin3v23_rows.rowDec4 (d,r,limitAt d r m,m,returnFields d r (limitAt d r m)) (fronts i) /\
     lin3v23_rowt.rowFront4 d r (limitAt d r m) m (returnFields d r (limitAt d r m)) (fronts i)=fronts (S i)).
   { destruct Case as [(J & Ef & Bg & Pd & Ma & Mb)|(E & Ef)].
     - split;[|rewrite Ef;exact (front_cut4 d r _ m _ N J)].
       exact (cut_ord4 k i (k-S i-6) m _ _ _ ltac:(lia) eq_refl J Bg Pd Ma Mb).
     - rewrite E in *. split;[exact (tie_dec4 d r m _ _ N)|rewrite Ef;exact (front_tie4 d r m _ N)]. }
   destruct R as (R1 & R2). rewrite R2. split;[exact (conj R1 Dc)|].
   replace (i+S a) with (S i+a) by lia. exact Fr.
Qed.
Theorem child_dec_rest fr3 : fronts z=F1 -> lin3v23_rows.childDec4 n z fr3.
Proof.
 intro Last. destruct (lin3xs6_z_w48_c_w17_rest.row3 k z X U2 U3 U4 us K Kz EX E2 T) as (_ & Ex & _).
 destruct (lin3xs6_z_w48_c_w17_rest.third_facts k z X U2 U3 U4 us K Kz EX E2 T) as (_ & J3 & N3 & B3 & P3 & A3 & M3).
 destruct (lin3xs6_z_w48_c_w17_rest.fourth_facts k z X U2 U3 U4 us K Kz EX E2 T) as (V4 & J4 & N4 & B4 & P4' & A4 & M4).
 assert (E0:k-7-z=0) by lia.
 destruct (rows_up z 0 (le_n _)) as (Dc & Fr). cbn [Nat.add] in Fr.
 assert (F0:fronts 0=frontOf ((fourthAge k-9) mod 4)).
 { cbn [lin3w48_c_w12_level.fronts]. f_equal. unfold lin3w48_c_w12_level.slotOf. rewrite <-V4. replace (Z.of_nat (fourthAge k)-9)%Z with (Z.of_nat (fourthAge k-9)) by lia.
   change 4%Z with (Z.of_nat 4). rewrite <-Nat2Z.inj_mod. apply Nat2Z.id. }
 assert (Lf:limitAt (profile k 0) (amount k 0) (thirdLength (horizonY k))=fourthAge k) by reflexivity.
 assert (D4:forall fr,lin3v23_rows.rowDec4 (profile k 0,amount k 0,fourthAge k,thirdLength (horizonY k),
   returnFields (profile k 0) (amount k 0) (fourthAge k)) fr).
 { intro fr. exact (cut_fourth4 k z _ _ _ fr Kz Lf J4 ltac:(clear -B4;lia) P4' A4 M4). }
 assert (Fo:forall fr,lin3v23_rowt.rowFront4 (profile k 0) (amount k 0) (fourthAge k) (thirdLength (horizonY k))
   (returnFields (profile k 0) (amount k 0) (fourthAge k)) fr=fronts 0).
 { intro fr. rewrite F0. exact (front_cut4 _ _ _ _ _ N4 J4). }
 unfold lin3v23_rows.childDec4. cbv zeta.
 split;[exact Ex|]. split.
 { unfold lin3f34_entry.rearNormal.
   split.
   { intros _. rewrite (lin3f58_third.third_row_eq k K). unfold rowOf,rowNormal,normalOK. right. exact P3. }
   split;[intro H;rewrite Ex in H;discriminate H|].
   split;[intro H;rewrite Ex in H;discriminate H|].
   split.
   { intros _. unfold lin3f34_rows.fourthRow,rowOf,rowNormal,normalOK. right. exact P4'. }
   rewrite E0. unfold shiftRows. rewrite List.app_nil_r. unfold behindRows.
   apply List.Forall_forall. intros w Iw. apply List.in_map_iff in Iw. destruct Iw as (i & <- & Is). apply List.in_seq in Is.
   destruct (lin3xs6_z_w48_c_w17_rest.above_facts k z X U2 U3 U4 us K Kz EX E2 T i Ct ltac:(lia)) as (_ & _ & Case). cbv zeta in Case.
   unfold ordRow,rowOf,rowNormal,normalOK. cbv zeta.
   destruct Case as [(_ & _ & _ & Pd & _)|(E & _)];[right;exact Pd|left;rewrite E;apply le_n]. }
 split;[exact N3|]. split.
 { unfold lin3w07_rows.thirdDec3. cbv zeta. right. split;[exact J3|]. split;[clear -B3;lia|]. split;[exact P3|exact (conj A3 M3)]. }
 split.
 { unfold lin3f34_rows.fourthRow,rowOf. cbn [lin3v23_rows.rowsDec4]. split;[apply D4|]. rewrite Fo. exact Dc. }
 unfold lin3f34_entry.rearRows. cbv zeta. rewrite Ex,E0. unfold shiftRows. rewrite List.app_nil_r.
 unfold lin3f34_rows.thirdRow,lin3f34_rows.fourthRow,rowOf. cbv zeta. cbn [lin3v23_rowt.rowsFront4]. rewrite Fo.
 unfold behindRows. rewrite Fr,Last. reflexivity.
Qed.
End Dec.
Local Opaque lin3w48_c_w11_tests.safeT lin3w48_c_w11_tests.highT lin3w48_c_w11_tests.zeroT lin3w48_c_w17_two.overT lin3w48_c_w17_two.underT.
Theorem child_level_step_low n0 z (src:Q*tape) X F U2 U3 U4 us :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let P:=upperP k in let C:=lin3e671_law.rootDate k in
 k=z+7 -> k mod 4=0 -> 1<=z -> (Z.of_nat z<=Z.of_nat z)%Z ->
 chooseStop k q=CrossTwo -> tailArith k q CrossTwo -> seedGap k ->
 rootFirst k C -> 12<=C -> C+3<=q -> C mod 4=2 ->
 pK k=X -> Z.of_nat (finalK k)=F ->
 lowT k X F U2=true -> lin3xs6_z_w48_c_w17_rest.restT k z X U2 U3 U4 us=true -> lin3w48_c_w14_facts.childT k U4 us z=true ->
 lin3w48_c_w12_level.fronts U4 us z=F1 ->
 c0 -[tm]->+ src ->
 lin3i22_rear.nextAt n0 z false (lin3v05_end.Wk n z) src ->
 exists dst,src -[tm]->+ dst /\
  lin3xs6_z_v23_chain.childOutR lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n z (19+4*q) (2*P+6) (2*PK k+4) (lin3v19_floor.resOf n) dst /\
  lin3v23_low.handOKR lin3v23_unpaid.lowaU lin3v23_unpaid.lowbU n z (19+4*q) (2*P+6) (2*PK k+4).
Proof.
 intros n k q P C Ek K4 Z1 Zc Cs Ta Sg First C12 Cq3 M2 EX EF Tl T Ct Last Start Nx.
 assert (K7:7<=k) by lia.
 destruct (low_facts k X F U2 K7 EX EF Tl) as (E2 & _ & S2 & Ld).
 exact (lin3xs6_z_x04_dec.child_step_two2_dec n0 z src Ek K4 Z1 Zc (lin3xs6_z_w48_c_w17_rest.level_entry k z X U2 U3 U4 us K7 Ek EX E2 T) S2 (or_introl First) Cs Ta Sg
   First C12 M2 Cq3 Ld (child_dec_rest n z X U2 U3 U4 us Ek K7 EX E2 T Ct _ Last) Start Nx).
Qed.
