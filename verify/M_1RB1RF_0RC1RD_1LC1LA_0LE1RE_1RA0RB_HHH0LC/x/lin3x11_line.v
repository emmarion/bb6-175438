From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e227_relay lin3e257_measured lin3e35_kap lin3e368_origin lin3e41_tow lin3e584_row lin3e714_train lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3h94_tail lin3i42_low lin3i48_shape lin3i49_form lin3v05_band lin3w03_size lin3w10_size lin3x07_short lin3x11_sweep.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured.
Local Open Scope nat_scope.
Local Opaque lin3e671_law.rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lin3e699_guard.lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
From L3 Require Import lin3e223_place lin3e368_origin lin3e35_kap.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
Local Open Scope nat_scope.
Local Notation qeShort := lin3x07_short.qeShort.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation shortTurns n := (lin3h94_tail.turnsLeftO true (S n) (S (S (lin3h05_origin.pairsO true (lin3h92_meter.lastTurnL (level n)))))).
Lemma qe_short n : qeShort n=6*P0K (level n)+22+shortTurns n*(2*P0K (level n)+5)+2*lastTurnL (level n).
Proof.
 unfold lin3x07_short.qeShort,lin3e227_relay.twoExtra,lin3h05_origin.countO. change (lin3e368_origin.origin true) with 1.
 match goal with |- context[lin3h94_tail.turnsLeftO true (S n) ?h] => generalize (lin3h94_tail.turnsLeftO true (S n) h) end.
 generalize (lastTurnL (level n)). intros q u. unfold PK. replace (2*P0K (level n)+2+3) with (2*P0K (level n)+5) by lia.
 generalize (u*(2*P0K (level n)+5)) (P0K (level n)). intros. lia.
Qed.
Lemma floor_arith p f v t zz b : t+3<=f*b -> f<=v -> zz+7<=p -> 100<=p -> t+39+(2*(3+zz)+1)<=6*p+22+v*b+0.
Proof. intros A B C D. pose proof (Nat.mul_le_mono_r _ _ b B). lia. Qed.
Lemma low_arith p f v d t : t+3<=f*(2*p+5) -> 2*f+1<=v+4*d -> d<=p -> 2*t+d<=v*(2*p+5)+4*d*(2*p+5).
Proof. intros A B C. pose proof (Nat.mul_le_mono_r _ _ (2*p+5) B). nia. Qed.
Lemma high_arith p f v t : f*(2*p+2)<=t -> v<=2*f -> v*(2*p+5)<=2*t+6*f.
Proof. intros A B. pose proof (Nat.mul_le_mono_r _ _ (2*p+5) B). nia. Qed.
Lemma small_arith p f t : f*(2*p+2)<=t -> 100<=p -> 200*f<=t.
Proof. intros A B. nia. Qed.
Section Line.
Variables (n m z:nat) (ws:list lin3f27_fold.rowD).
Hypothesis K : level n=z+7.
Local Notation k := (level n).
Local Notation up := (upperP (level n)).
Local Notation T := (dP (lin3e584_row.profile (level n) (S z))).
Local Notation F := (4^(5+z)).
Local Notation u := (shortTurns n).
Local Notation QL := (lin3h92_meter.lastTurnL (level n)).
Local Notation CR := (4*m+14).
Local Notation qe := (qeShort n).
Local Notation d0 := (lin3e257_measured.lowD (level n) 3).
Local Notation r0 := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation rowsGrow := lin3f27_fold.rowsGrow.
Local Notation limit := lin3e714_train.limit.
Definition sizesShort : Prop :=
 F<=u /\ u<=2*F /\ QL<=8*F /\ 2*F+1<=u+4*(S QL-CR) /\ S QL-CR<=P0K k /\ CR<S QL.
Hypothesis N : sizesShort.
Hypothesis G : rowsGrow ws+rowGrow d0 r0 CR (S QL)<=8*T.
Lemma floor_short : T+39+(2*(3+z)+1)<=qe.
Proof.
 destruct (lin3v05_band.top_facts k z K) as (Fp & Hx & _ & L2 & Hz & _). cbv zeta in Fp,Hx,L2,Hz.
 rewrite qe_short. pose proof (floor_arith _ _ _ _ _ _ L2 (proj1 N) Hz ltac:(lia)) as A. revert A.
 generalize (u*(2*P0K k+5)) QL. intros. lia.
Qed.
Lemma low_short : 2*T+(2*(3+z)+1)<=qe+(S QL-CR)*(up+3).
Proof.
 destruct N as (_ & _ & _ & H & D & _). destruct (lin3v05_band.top_facts k z K) as (_ & _ & _ & L2 & Hz & _). cbv zeta in L2,Hz.
 rewrite qe_short. pose proof (low_arith _ _ _ _ _ L2 H D) as A.
 assert (E:(S QL-CR)*(up+3)+(S QL-CR)=4*(S QL-CR)*(2*P0K k+5)).
 { replace up with (4*(2*P0K k+2)+8) by reflexivity. ring. }
 revert A E Hz. generalize ((S QL-CR)*(up+3)) (4*(S QL-CR)*(2*P0K k+5)) (u*(2*P0K k+5)) QL (S QL-CR). intros. lia.
Qed.
Lemma high_short : qe+(rowsGrow ws+rowGrow d0 r0 CR (S QL))<=16*T /\ qe+(rowsGrow ws+rowGrow d0 r0 CR (S QL))+16<=limit up.
Proof.
 destruct N as (_ & H & Q & _). destruct (lin3v05_band.top_facts k z K) as (Fp & Hx & L1 & _ & Hz & F1 & _). cbv zeta in Fp,Hx,L1,Hz,F1.
 pose proof (lin3w03_size.limit_up k z K) as Lu.
 pose proof (high_arith _ _ _ _ L1 H) as A. pose proof (small_arith _ _ _ L1 ltac:(lia)) as B.
 rewrite qe_short. revert Hx F1 Lu A B Q G Fp.
 generalize (u*(2*P0K k+5)) QL (limit up) T F (P0K k) (rowsGrow ws+rowGrow d0 r0 CR (S QL)). intros. split;lia.
Qed.
Theorem miss_rows_short (Rows:list lin3f27_fold.rowD->Prop) fs bb :
 (forall wz,Rows wz -> wz=ws) -> length ws=3+z ->
 lin3w10_size.rowsFree 10 (Pnx up) (lin3f27_link.F1,3) ws fs -> List.last fs (lin3f27_link.F1,3)=(lin3f27_link.F1,bb) ->
 lin3x11_sweep.missRows n m z qe Rows.
Proof.
 intros Sh Len Free Last. unfold lin3x11_sweep.missRows. cbv zeta. intros wz M. rewrite (Sh wz M). clear wz M Sh.
 pose proof floor_short as Fl. pose proof high_short as (Hh & Hc). pose proof low_short as Lw. pose proof (lin3w03_size.root_floor k z) as C.
 assert (Lo:lin3f27_fold.liftP (length ws) (Pnx up)+39<=qe-(2*(3+z)+1)).
 { rewrite Len,(lin3i48_shape.scale_top k z). revert Fl. generalize T qe. clear. intros. lia. }
 assert (Hi:qe+rowGrow d0 r0 CR (S QL)+rowsGrow ws+4<=limit (Pnx up)).
 { pose proof (lin3i49_form.limit_mono up (Pnx up) ltac:(clear;unfold Pnx;generalize up;intro;lia)) as Lm. revert Hc Lm.
   generalize qe (limit up) (limit (Pnx up)) (rowsGrow ws) (rowGrow d0 r0 CR (S QL)). clear. intros. lia. }
 destruct (lin3w10_size.rows_all ws fs 10 (Pnx up) (lin3f27_link.F1,3) _ _ Free Lo Hi) as (Ro & Rf).
 exists (qe-(2*(3+z)+1)),qe,bb. split;[exact Len|]. rewrite Len.
 split;[revert Fl;generalize T qe;clear;intros;lia|].
 split;[revert Fl C;generalize T qe (Pnx up);clear;intros;lia|].
 split;[revert Hc;generalize qe (limit up) (rowsGrow ws) (rowGrow d0 r0 CR (S QL));clear;intros;lia|].
 split;[exact Ro|]. split;[rewrite Rf;exact Last|].
 intros q' _ W2 W3. revert Lw Hh W2 W3.
 generalize T qe ((S QL-CR)*(up+3)) (lin3i42_low.rowsLowG ws) (rowsGrow ws) (rowGrow d0 r0 CR (S QL)). clear. intros. lia.
Qed.
End Line.
