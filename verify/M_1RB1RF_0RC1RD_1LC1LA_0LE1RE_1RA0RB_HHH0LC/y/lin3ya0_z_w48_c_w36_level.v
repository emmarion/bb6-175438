(* lin3ya0_z_w48_c_w36_level: lin3w48_c_w36_level, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e221_loop lin3e565_tail lin3e584_plan lin3e584_row lin3e653_find lin3e653_site lin3e653_start lin3e729_caller lin3e765_back lin3e83_law lin3f27_link lin3xs6_z_f27_link lin3f34_rows lin3v23_rows lin3xs6_z_v23_rows lin3v23_rowt lin3xs6_z_v23_rowt lin3w12_rowg lin3xs6_z_w12_rowg lin3w36_third lin3xs6_z_w36_third lin3w48_c_w12_level lin3ya0_z_w48_c_w12_level lin3w48_c_w14_dec lin3ya0_z_w48_c_w14_dec lin3w48_c_w14_facts lin3ya0_z_w48_c_w14_facts lin3w48_c_w36_test lin3ya0_z_w48_c_w36_test.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import ListNotations.
From L3 Require Import lin3e653_find.
From L3 Require Import lin3e653_start lin3e565_tail.
From L3 Require Import lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e83_law.
From L3 Require Import lin3e653_find.
From L3 Require Import lin3e653_start.
From L3 Require Import lin3e729_caller lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3e653_start lin3f27_link lin3xs6_z_f27_link.
Import ListNotations.
From L3 Require Import lin3f34_rows lin3e584_row.
From L3 Require Import lin3f27_link lin3xs6_z_f27_link lin3e729_caller lin3e765_back lin3f34_rows lin3e653_site lin3e653_find lin3e653_start lin3e565_tail.
From L3 Require Import lin3e584_plan lin3f27_link lin3xs6_z_f27_link.
From L3 Require Import lin3w48_c_w14_dec lin3ya0_z_w48_c_w14_dec lin3w48_c_w36_test lin3ya0_z_w48_c_w36_test.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3w48_c_w36_level.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e27_geo.lam2.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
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
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom.
Local Open Scope nat_scope.
Local Opaque lin3e712_rest.previousGaps lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e659_bound.wideMarker lin3e137_cnt.cntA lin3e786_fields.rootBottom lin3e716_iter.rearAfter horizonX.
Local Open Scope nat_scope.
Local Opaque lin3e93_sweep.p4 lin3e111_marg.BQ.
Local Open Scope nat_scope.
Local Opaque horizonX lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow.
Local Open Scope nat_scope.
Local Opaque horizonX horizonY lin3e699_guard.lastTurn lin3e671_law.rootDate lin3e35_kap.P0K lin3e137_cnt.cntA Z.pow lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e570_row.rowPrice lin3e227_upper.tollL lin3e570_row.rowFund returnFields rowGrow midLow rowFront botMg limitAt fourthAge.
Local Open Scope nat_scope.
Local Notation F1 := lin3f27_link.F1.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation indexAge := lin3e765_back.indexAge.
Local Notation fourthAge := lin3e653_site.fourthAge.
Local Notation limitAt := lin3e653_find.limitAt.
Local Notation frontOf := lin3w12_rowg.frontOf.
Section Dec.
Variables (n z:nat) (X U2 U3 U4:Z) (us:list Z).
Hypothesis Kz : level n=z+7.
Hypothesis K : 7<=level n.
Hypothesis EX : pK (level n)=X.
Hypothesis E2 : Z.of_nat (horizonX (level n))=U2.
Hypothesis T : restU (level n) z X U2 U3 U4 us=true.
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
   destruct (above_facts k z X U2 U3 U4 us K Kz EX E2 T i Ct ltac:(lia)) as (N & _ & Case). cbv zeta in N,Case.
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
Theorem child_decL : fronts z=F1 -> lin3w36_third.childDecL n z.
Proof.
 intro Last. pose proof (proj2 (proj2 (row3 k z X U2 U3 U4 us K Kz EX E2 T))) as O.
 destruct (fourth_facts k z X U2 U3 U4 us K Kz EX E2 T) as (V4 & J4 & N4 & B4 & P4' & A4 & M4).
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
 unfold lin3w36_third.childDecL. cbv zeta. split;[exact O|]. split.
 { unfold lin3f34_rows.fourthRow,rowOf,rowNormal,normalOK. right. exact P4'. }
 split.
 { unfold behindRows.
   apply List.Forall_forall. intros w Iw. apply List.in_map_iff in Iw. destruct Iw as (i & <- & Is). apply List.in_seq in Is.
   destruct (above_facts k z X U2 U3 U4 us K Kz EX E2 T i Ct ltac:(lia)) as (_ & _ & Case). cbv zeta in Case.
   unfold ordRow,rowOf,rowNormal,normalOK. cbv zeta.
   destruct Case as [(_ & _ & _ & Pd & _)|(E & _)];[right;exact Pd|left;rewrite E;apply le_n]. }
 split.
 { unfold lin3f34_rows.fourthRow,rowOf. cbn [lin3v23_rows.rowsDec4]. split;[apply D4|]. rewrite Fo. exact Dc. }
 unfold lin3f34_rows.fourthRow,rowOf. cbv zeta. cbn [lin3v23_rowt.rowsFront4]. rewrite Fo.
 unfold behindRows. rewrite Fr,Last. reflexivity.
Qed.
End Dec.
End WidthS.
