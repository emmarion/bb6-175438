(* lin3xs6_z_x31_line: lin3x31_line WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3x31_line. *)
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e584_row lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3h94_tail lin3i42_low lin3i48_shape lin3i49_form lin3xs6_z_i49_form lin3v05_band lin3v13_link lin3xs6_z_v13_link lin3w03_size lin3xs6_z_w03_size lin3x07_lend lin3xs6_z_x07_lend lin3x07_short lin3xs6_z_x07_short lin3x07_step lin3xs6_z_x07_step lin3x11_line lin3xs6_z_x11_line lin3x14_guard lin3xs6_z_x14_guard lin3x28_full lin3xs6_z_x28_full.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e35_kap lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e223_place lin3e35_kap.
From L3 Require Import lin3e716_iter.
From L3 Require Import lin3x31_line.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn rearAfter lin3e716_seed.rootSeed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation F1 := lin3f27_link.F1.
Local Notation FV := lin3f27_link.FV.
Local Notation qeShort := lin3xs6_z_x07_short.qeShort.
Local Notation shortTurns n := (lin3h94_tail.turnsLeftO true (S n) (S (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n)))))).
Section Line.
Variables (n z CR qe:nat) (v0:lin3e257_budget.fields) (ws:list lin3f27_fold.rowD).
Hypothesis K : level n=z+7.
Local Notation k := (level n).
Local Notation up := (upperP (level n)).
Local Notation T := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation F := (4^(5+z)).
Local Notation u := (shortTurns n).
Local Notation QL := (lin3h92_meter.lastTurnL (level n)).
Local Notation d0k := (lin3e257_measured.lowD (level n) 3).
Local Notation r0k := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation limit := lin3e714_train.limit.
Definition sizesFull : Prop :=
 F<=u /\ u<=2*F /\ QL<=8*F /\ 2*F+1<=u+4*(S QL-CR) /\ S QL-CR<=P0K k /\ CR<S QL.
Hypothesis N : sizesFull.
Hypothesis G : rowsGrow ws+rowGrow d0k r0k CR (S QL)<=8*T.
Hypothesis E : qeShort n<=qe<=qeShort n+8.
Lemma floor_full : Z.to_nat (13+Z.of_nat z-536870912)+(T+39+(2*(3+z)+1))<=qe.
Proof.
 destruct (lin3v05_band.top_facts k z K) as (Fp & Hx & _ & L2 & Hz & _). cbv zeta in Fp,Hx,L2,Hz.
 pose proof E as E'. rewrite lin3x11_line.qe_short in E'. pose proof (lin3xs6_z_x11_line.floor_arith _ _ _ _ _ _ L2 (proj1 N) Hz ltac:(lia)) as A. revert A E'.
 generalize (u*(2*P0K k+5)) QL qe. intros. lia.
Qed.
Lemma low_full : 2*T+(2*(3+z)+1)<=qe+(S QL-CR)*(up+3).
Proof.
 destruct N as (_ & _ & _ & H & D & _). destruct (lin3v05_band.top_facts k z K) as (_ & _ & _ & L2 & Hz & _). cbv zeta in L2,Hz.
 pose proof E as E'. rewrite lin3x11_line.qe_short in E'. pose proof (lin3x11_line.low_arith _ _ _ _ _ L2 H D) as A.
 assert (X:(S QL-CR)*(up+3)+(S QL-CR)=4*(S QL-CR)*(2*P0K k+5)).
 { replace up with (4*(2*P0K k+2)+8) by reflexivity. ring. }
 revert A X Hz E'. generalize ((S QL-CR)*(up+3)) (4*(S QL-CR)*(2*P0K k+5)) (u*(2*P0K k+5)) QL (S QL-CR) qe. intros. lia.
Qed.
Lemma high_full : qe+(rowsGrow ws+rowGrow d0k r0k CR (S QL))<=16*T /\ qe+(rowsGrow ws+rowGrow d0k r0k CR (S QL))+16<=limit up.
Proof.
 destruct N as (_ & H & Q & _). destruct (lin3v05_band.top_facts k z K) as (Fp & Hx & L1 & _ & Hz & F1 & _). cbv zeta in Fp,Hx,L1,Hz,F1.
 pose proof (lin3w03_size.limit_up k z K) as Lu.
 pose proof (lin3x11_line.high_arith _ _ _ _ L1 H) as A. pose proof (lin3x11_line.small_arith _ _ _ L1 ltac:(lia)) as B.
 pose proof E as E'. rewrite lin3x11_line.qe_short in E'. revert Hx F1 Lu A B Q G Fp E'.
 generalize (u*(2*P0K k+5)) QL (limit up) T F (P0K k) (rowsGrow ws+rowGrow d0k r0k CR (S QL)) qe. intros. split;lia.
Qed.
Definition rootGuardFull (fr:lin3f27_link.front) : Prop :=
 lin3xs6_z_v13_link.rowGuardV 9 d0k r0k CR (lin3e259_index.markerAt 2 CR) (S QL) v0 (fr,3) (qe-(2*(3+z)+1)+2*(3+z)+1) qe /\
 0<lin3e716_iter.savedCount d0k r0k CR (lin3e259_index.markerAt 2 CR) (S QL-CR).
Theorem root_window : Pnx (dP d0k)+39<=qe-(2*(3+z)+1)+2*(3+z)+1 /\ qe+rowGrow d0k r0k CR (S QL)+3<=limit (dP d0k).
Proof.
 change (dP d0k) with up. pose proof floor_full as A. pose proof (proj2 high_full) as B. pose proof (lin3w03_size.root_floor k z) as C.
 revert A B C. generalize T qe (Pnx up) (limit up) (rowsGrow ws) (rowGrow d0k r0k CR (S QL)). clear. intros. lia.
Qed.
Theorem line_rows_full fr (Rows:list lin3f27_fold.rowD->Prop) fs f0 bb :
 fr<>lin3f27_link.FV -> (forall wz,Rows wz -> wz=ws) -> length ws=3+z -> lin3xs6_z_x07_lend.frontV v0=f0 ->
 lin3xs6_z_w03_size.rowsAll2 10 (Pnx up) f0 ws fs -> List.last fs f0=(lin3f27_link.F1,bb) -> rootGuardFull fr ->
 lin3xs6_z_x07_step.lineRowsV n CR v0 (S QL) z fr qe Rows.
Proof.
 intros Nf Sh Len Fr Free Last (Rg & Pos). unfold lin3xs6_z_x07_step.lineRowsV. cbv zeta. intros wz M. rewrite (Sh wz M). clear wz M Sh.
 pose proof floor_full as Fl. pose proof high_full as (Hh & Hc). pose proof low_full as Lw. destruct N as (_ & _ & _ & _ & _ & Late).
 assert (Lo:Z.to_nat (10+Z.of_nat (length ws)-536870912)+(lin3f27_fold.liftP (length ws) (Pnx up)+39)<=qe-(2*(3+z)+1)).
 { rewrite Len,(lin3i48_shape.scale_top k z). revert Fl. generalize T qe. clear. intros. lia. }
 assert (Hi:qe+rowGrow d0k r0k CR (S QL)+rowsGrow ws+4<=limit (Pnx up)).
 { pose proof (lin3i49_form.limit_mono up (Pnx up) ltac:(clear;unfold Pnx;generalize up;intro;lia)) as Lm. revert Hc Lm.
   generalize qe (limit up) (limit (Pnx up)) (rowsGrow ws) (rowGrow d0k r0k CR (S QL)). clear. intros. lia. }
 destruct (lin3xs6_z_x14_guard.rows_all_two ws fs 10 (Pnx up) f0 _ _ Free Lo Hi) as (Ro & Rf).
 exists (qe-(2*(3+z)+1)),qe,bb. split;[|split;[exact Len|split]].
 - unfold lin3xs6_z_x07_lend.guardsLV. rewrite Len,Fr.
   split;[exact Late|]. split;[exact Nf|].
   split;[revert Fl;generalize T qe;clear;intros;lia|]. split;[exact Rg|]. split;[exact Ro|exact Pos].
 - rewrite Fr,Rf. exact Last.
 - unfold lin3xs6_z_x07_lend.winV. rewrite Len. intros q' (_ & W2 & W3).
   cbn [lin3f27_fold.rowsGrow] in W2. cbn [lin3i42_low.rowsLowG] in W3. change (dP d0k) with up in W3.
   revert Lw Hh W2 W3. generalize T qe (((S QL)-CR)*(up+3)) (lin3i42_low.rowsLowG ws) (rowsGrow ws) (rowGrow d0k r0k CR (S QL)). clear. intros. lia.
Qed.
End Line.
