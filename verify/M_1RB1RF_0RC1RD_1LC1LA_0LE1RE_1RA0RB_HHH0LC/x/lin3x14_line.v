From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e227_relay lin3e257_budget lin3e257_measured lin3e259_index lin3e35_kap lin3e368_origin lin3e41_tow lin3e584_row lin3e714_train lin3e716_iter lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3h94_tail lin3i42_low lin3i48_shape lin3i49_form lin3v05_band lin3v13_link lin3w03_size lin3x07_four lin3x07_lend lin3x07_step lin3x11_line lin3x14_guard.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn rearAfter lin3e716_seed.rootSeed.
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
From L3 Require Import lin3e227_relay.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e368_origin lin3e35_kap.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e137_cnt lin3e716_iter.
Local Open Scope nat_scope.
Local Notation qeLift := lin3x07_four.qeLift.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation liftTurns n := (lin3h94_tail.turnsLeftO true (S n) (S (S (S (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n)))))))).
Local Open Scope nat_scope.
Lemma lift_turns n : let q:=lastTurnL (level n) in let u:=liftTurns n in
 8*q+50<=lin3e137_cnt.cntA (S n) true -> lin3e137_cnt.cntA (S n) true<=2*u+8*q+43 /\ 2*u+8*q+41<=lin3e137_cnt.cntA (S n) true.
Proof.
 intros q u H. unfold u,lin3h94_tail.turnsLeftO,lin3h94_tail.leftCountO,lin3h05_origin.pairsO. change (lin3e368_origin.origin true) with 1. fold q.
 revert H. generalize (lin3e137_cnt.cntA (S n) true) q. clear. intros c q H.
 destruct (Nat.even c);
  (match goal with |- context [?w/2] => pose proof (Nat.div_mod_eq w 2) as E1;
     pose proof (Nat.mod_upper_bound w 2 ltac:(lia)) as E2;revert E1 E2;generalize (w/2) (w mod 2) end);
  intros a b E1 E2;split;lia.
Qed.
Lemma qe_lift n : qeLift n=2*P0K (level n)+14+liftTurns n*(2*P0K (level n)+5)+2*lastTurnL (level n).
Proof.
 unfold lin3x07_four.qeLift,lin3e227_relay.twoExtra,lin3h05_origin.countO. change (lin3e368_origin.origin true) with 1.
 match goal with |- context[lin3h94_tail.turnsLeftO true (S n) ?h] => generalize (lin3h94_tail.turnsLeftO true (S n) h) end.
 generalize (lastTurnL (level n)). intros q u. unfold PK. replace (2*P0K (level n)+2+3) with (2*P0K (level n)+5) by lia.
 generalize (u*(2*P0K (level n)+5)) (P0K (level n)). intros. lia.
Qed.
Lemma floor_arith p f v t zz b : t+3<=f*b -> f<=v -> zz+7<=p -> 100<=p -> t+39+(2*(3+zz)+1)<=2*p+14+v*b+20.
Proof. intros A B C D. pose proof (Nat.mul_le_mono_r _ _ b B). lia. Qed.
Section Line.
Variables (n z CR:nat) (v0:lin3e257_budget.fields) (ws:list lin3f27_fold.rowD).
Hypothesis K : level n=z+7.
Local Notation k := (level n).
Local Notation up := (upperP (level n)).
Local Notation T := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation F := (4^(5+z)).
Local Notation u := (liftTurns n).
Local Notation QL := (lin3h92_meter.lastTurnL (level n)).
Local Notation mm := (S (S QL)).
Local Notation qe := (qeLift n).
Local Notation d0 := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Definition sizesLift : Prop :=
 F<=u /\ u<=2*F /\ QL<=8*F /\ 2*F+1<=u+4*(mm-CR) /\ mm-CR<=P0K k /\ CR<mm /\ 10<=QL.
Definition rootGuardLift : Prop :=
 lin3v13_link.rowGuardV 9 d0 r0 CR (lin3e259_index.markerAt 2 CR) mm v0 (lin3f27_link.FE,3) (qe-(2*(3+z)+1)+2*(3+z)+1) qe /\
 0<lin3e716_iter.savedCount d0 r0 CR (lin3e259_index.markerAt 2 CR) (mm-CR).
Hypothesis N : sizesLift.
Hypothesis G : rowsGrow ws+rowGrow d0 r0 CR mm<=8*T.
Lemma floor_lift : T+39+(2*(3+z)+1)<=qe.
Proof.
 destruct N as (H & _ & _ & _ & _ & _ & Q10).
 destruct (lin3v05_band.top_facts k z K) as (Fp & Hx & _ & L2 & Hz & _). cbv zeta in Fp,Hx,L2,Hz.
 rewrite qe_lift. pose proof (floor_arith _ _ _ _ _ _ L2 H Hz ltac:(lia)) as A. revert A Q10.
 generalize (u*(2*P0K k+5)) QL. intros. lia.
Qed.
Lemma low_lift : 2*T+(2*(3+z)+1)<=qe+(mm-CR)*(up+3).
Proof.
 destruct N as (_ & _ & _ & H & D & _). destruct (lin3v05_band.top_facts k z K) as (_ & _ & _ & L2 & Hz & _). cbv zeta in L2,Hz.
 rewrite qe_lift. pose proof (lin3x11_line.low_arith _ _ _ _ _ L2 H D) as A.
 assert (E:(mm-CR)*(up+3)+(mm-CR)=4*(mm-CR)*(2*P0K k+5)).
 { replace up with (4*(2*P0K k+2)+8) by reflexivity. ring. }
 revert A E Hz. generalize ((mm-CR)*(up+3)) (4*(mm-CR)*(2*P0K k+5)) (u*(2*P0K k+5)) QL (mm-CR). intros. lia.
Qed.
Lemma high_lift : qe+(rowsGrow ws+rowGrow d0 r0 CR mm)<=16*T /\ qe+(rowsGrow ws+rowGrow d0 r0 CR mm)+16<=limit up.
Proof.
 destruct N as (_ & H & Q & _). destruct (lin3v05_band.top_facts k z K) as (Fp & Hx & L1 & _ & Hz & F1 & _). cbv zeta in Fp,Hx,L1,Hz,F1.
 pose proof (lin3w03_size.limit_up k z K) as Lu.
 pose proof (lin3x11_line.high_arith _ _ _ _ L1 H) as A. pose proof (lin3x11_line.small_arith _ _ _ L1 ltac:(lia)) as B.
 rewrite qe_lift. revert Hx F1 Lu A B Q G Fp.
 generalize (u*(2*P0K k+5)) QL (limit up) T F (P0K k) (rowsGrow ws+rowGrow d0 r0 CR mm). intros. split;lia.
Qed.
Theorem root_window : Pnx (dP d0)+39<=qe-(2*(3+z)+1)+2*(3+z)+1 /\ qe+rowGrow d0 r0 CR mm+3<=limit (dP d0).
Proof.
 change (dP d0) with up. pose proof floor_lift as A. pose proof (proj2 high_lift) as B. pose proof (lin3w03_size.root_floor k z) as C.
 revert A B C. generalize T qe (Pnx up) (limit up) (rowsGrow ws) (rowGrow d0 r0 CR mm). clear. intros. lia.
Qed.
Theorem line_rows_lift (Rows:list lin3f27_fold.rowD->Prop) fs f0 bb :
 (forall wz,Rows wz -> wz=ws) -> length ws=3+z -> lin3x07_lend.frontV v0=f0 ->
 lin3w03_size.rowsAll2 10 (Pnx up) f0 ws fs -> List.last fs f0=(lin3f27_link.F1,bb) -> rootGuardLift ->
 lin3x07_step.lineRowsV n CR v0 mm z lin3f27_link.FE qe Rows.
Proof.
 intros Sh Len Fr Free Last (Rg & Pos). unfold lin3x07_step.lineRowsV. cbv zeta. intros wz M. rewrite (Sh wz M). clear wz M Sh.
 pose proof floor_lift as Fl. pose proof high_lift as (Hh & Hc). pose proof low_lift as Lw. destruct N as (_ & _ & _ & _ & _ & Late & _).
 assert (Lo:lin3f27_fold.liftP (length ws) (Pnx up)+39<=qe-(2*(3+z)+1)).
 { rewrite Len,(lin3i48_shape.scale_top k z). revert Fl. generalize T qe. clear. intros. lia. }
 assert (Hi:qe+rowGrow d0 r0 CR mm+rowsGrow ws+4<=limit (Pnx up)).
 { pose proof (lin3i49_form.limit_mono up (Pnx up) ltac:(clear;unfold Pnx;generalize up;intro;lia)) as Lm. revert Hc Lm.
   generalize qe (limit up) (limit (Pnx up)) (rowsGrow ws) (rowGrow d0 r0 CR mm). clear. intros. lia. }
 destruct (lin3x14_guard.rows_all_two ws fs 10 (Pnx up) f0 _ _ Free Lo Hi) as (Ro & Rf).
 exists (qe-(2*(3+z)+1)),qe,bb. split;[|split;[exact Len|split]].
 - unfold lin3x07_lend.guardsLV. rewrite Len,Fr.
   split;[exact Late|]. split;[discriminate|].
   split;[revert Fl;generalize T qe;clear;intros;lia|]. split;[exact Rg|]. split;[exact Ro|exact Pos].
 - rewrite Fr,Rf. exact Last.
 - unfold lin3x07_lend.winV. rewrite Len. intros q' (_ & W2 & W3).
   cbn [lin3f27_fold.rowsGrow] in W2. cbn [lin3i42_low.rowsLowG] in W3. change (dP d0) with up in W3.
   revert Lw Hh W2 W3. generalize T qe ((mm-CR)*(up+3)) (lin3i42_low.rowsLowG ws) (rowsGrow ws) (rowGrow d0 r0 CR mm). clear. intros. lia.
Qed.
End Line.
