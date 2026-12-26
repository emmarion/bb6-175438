From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e395_band lin3e41_tow lin3e525_tick lin3e573_order lin3e584_row lin3e714_train lin3e716_iter lin3e729_slots lin3e9_unit lin3f27_fold lin3f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3i42_end lin3i42_low lin3r_rules lin3v11_tierows lin3w09_root lin3x07_lend lin3x07_short lin3x07_site lin3x08_plug lin3x10_good lin3x10_mergeroot lin3x11_guard lin3x11_rowm lin3x11_step.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e525_tick lin3e573_order.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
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
From L3 Require Import lin3r_rules lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place lin3e525_tick.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
Local Open Scope nat_scope.
Local Opaque lin3e699_guard.lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e223_place.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e716_iter.
Local Open Scope nat_scope.
Local Transparent upperP.
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Notation up n := (upperP (level n)).
Local Notation QLn n := (lin3h92_meter.lastTurnL (level n)).
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Local Notation missV n m := (lin3e259_index.markerAt 2 (4*m+13),lin3e525_tick.sixGap (up n),@None N,@None N).
Theorem merge_run n m s g : level n=4*s+5 -> Nat.even s=true -> 9<=level n -> level n<=16*m+43 ->
 lin3x10_good.mergeRootW n m -> lin3x10_mergeroot.mergeRootAt n m (up n-1) g ->
 (forall Q,Q<4*m+13 -> lin3h05_origin.roomAtO true n Q) -> lin3x07_short.twoShort n ->
 lin3x07_site.prefixV n (4*m+14) (S (QLn n)) (lin3x07_short.qeShort n) ->
 forall (FbN:N) ws X (c:Q*tape),lin3w09_root.callEnd n m FbN ws X c ->
 exists dst,c -[tm]->* dst /\
  lin3x07_site.passedV n (4*m+14) (missV n m) (wid n FbN) (S (QLn n)) F1 (lin3x07_short.qeShort n) []
   (lin3x10_mergeroot.debris n (up n-1) (lin3x10_mergeroot.priceAt n (4*m+13)) g (lin3f27_fold.rowsRuns ws X)) dst.
Proof.
 intros EL Od K HD MR MG Room B Pf FbN ws X c H. assert (K7:7<=level n) by (clear - K;lia).
 pose proof (lin3x08_plug.stop_shortR n (4*m+14) (missV n m) s EL Od K (lin3x10_good.mergeW_ready n m K7 HD MR) B Pf) as Stop.
 destruct (lin3x10_mergeroot.root_merge n m (up n-1) g K7 HD MG Room FbN ws X c H) as (c1 & R1 & A1).
 destruct (Stop FbN _ _ c1 A1) as (dst & R2 & A2).
 exists dst. split;[exact (evstep_trans _ _ _ _ R1 (progress_evstep _ _ _ R2))|exact A2].
Qed.
Definition missRows (n m z qe:nat) (RowsP:list lin3f27_fold.rowD->Prop) : Prop :=
 let T:=dP (lin3e584_row.profile (level n) (S z)) in let gr:=rowGrow (low n) (seed n) (4*m+14) (S (QLn n)) in
 forall wz,RowsP wz -> exists lo hi bb,
  length wz=3+z /\ lo+2*length wz+1<=qe<=hi /\ Pnx (up n)+39<=lo+2*length wz+1 /\ hi+gr+3<=lin3e714_train.limit (up n) /\
  lin3v11_tierows.rowsOKG2 10 (Pnx (up n)) (F1,3) lo (hi+gr) wz /\ lin3v11_tierows.rowsFrontG2 (F1,3) wz=(F1,bb) /\
  (forall q',qe<=q'+2*length wz+1 -> q'<=qe+gr+lin3f27_fold.rowsGrow wz ->
    qe+(S (QLn n)-(4*m+14))*(up n+3)+lin3i42_low.rowsLowG wz<=q'+2*length wz+1 -> 2*T<=q'<=16*T).
Theorem missing_sweep n m s z RowsP : level n=4*s+5 -> Nat.even s=true -> 9<=level n -> level n<=16*m+43 ->
 lin3x10_good.mergeRootW n m -> (forall Q,Q<4*m+13 -> lin3h05_origin.roomAtO true n Q) -> lin3x07_short.twoShort n ->
 (lin3e573_order.valueAt (low n) (seed n) (QLn n) 0<=lin3e9_unit.AP (up n))%Z -> 2*(8*level n+64)<=4*m+13 ->
 missRows n m z (lin3x07_short.qeShort n) RowsP ->
 lin3x11_step.sweepOK n m z RowsP.
Proof.
 intros EL Od K HD MR Room B Zero Big LR. unfold lin3x11_step.sweepOK. intros FbN ws l P0 zn R c CE Pz Rw.
 set (wz:=ws++lin3i42_end.tieRows l zn) in *. set (qe:=lin3x07_short.qeShort n) in *.
 assert (K7:7<=level n) by (clear - K;lia).
 destruct (LR wz Rw) as (lo & hi & bb & Len & Win & Lo & Hi & Rest & EF & Fr). split;[exact Len|].
 destruct (lin3x10_good.mergeW_root n m K7 HD MR) as (g & MG).
 assert (ES:S (4*m+13)=4*m+14) by (clear;lia).
 destruct (lin3x11_guard.merge_guard n m K7 HD MR Zero Big F1 (lo+2*length wz+1) hi ltac:(discriminate) Lo
   ltac:(rewrite ES;exact Hi)) as (Gd & Pos). rewrite ES in Gd,Pos.
 assert (Late:4*m+14<QLn n) by exact (proj1 (proj2 (proj2 MR))).
 assert (Pf:lin3x07_site.prefixV n (4*m+14) (S (QLn n)) qe).
 { destruct Gd as (_ & _ & _ & _ & _ & Pr & _ & _ & Lo' & Hi').
   change (dP (low n)) with (up n) in Lo',Hi'.
   assert (Sg:lin3x07_site.countV n (4*m+14) (S (QLn n))<=rowGrow (low n) (seed n) (4*m+14) (S (QLn n))).
   { unfold lin3x07_site.countV,rowGrow. remember (S (QLn n)-(4*m+14)) as t eqn:E. destruct t as [|t];[exfalso;clear - E Late;lia|].
     cbn [lin3e716_iter.savedCount]. generalize (S t*(dP (low n)+3)). intro. clear. lia. }
   split;[exact Pos|]. split;[exact Pr|].
   assert (Pu:25<=Pnx (up n)) by (unfold upperP,Pnx;clear;lia).
   revert Pu Lo Hi Sg Win. generalize (lin3x07_site.countV n (4*m+14) (S (QLn n))),(rowGrow (low n) (seed n) (4*m+14) (S (QLn n))),(lin3e714_train.limit (up n)),(Pnx (up n)).
   clear. intros. lia. }
 destruct (merge_run n m s g EL Od K HD MR MG Room B Pf FbN ws (runsZ P0 zn R) c CE) as (mid & Run1 & At).
 fold qe in At. rewrite (lin3i42_end.tie_runs l P0 zn R Pz) in At. rewrite <-lin3i42_end.runs_app in At. fold wz in At.
 unfold lin3x07_site.passedV,lin3x07_site.rearV in At. cbn [lin3f27_fold.rowsRuns] in At.
 destruct (lin3x11_guard.missing_debris n m K7 MR g (lin3f27_fold.rowsRuns wz (runsZ (lin3f27_fold.liftP (length l) P0) (skipn (length l) zn) R)) MG) as (Dg & Ed).
 cbv zeta in Dg,Ed. unfold lin3e729_slots.slotRuns in At. cbn [lin3e20_zone.runsA lin3e20_zone.runsB] in At.
 change (dP (lin3e257_measured.lowD (level n) 3)) with (up n) in At. rewrite Ed in At.
 destruct (lin3x11_rowm.met_front_rowsM (wid n FbN) (S n) F1 qe (low n) (seed n) (4*m+14) (lin3e259_index.markerAt 2 (4*m+14)) (S (QLn n)) _ _ _ wz lo hi _ mid
   eq_refl ltac:(clear - Late;lia) (lin3x07_lend.marker_half (4*m+14)) ltac:(discriminate) Gd Dg Rest Win At)
  as (dst & q' & Run2 & W1 & W2 & W3 & En).
 change (upperP (S (S n)+2)) with (up n) in En,W3. rewrite EF in En.
 exists dst,q',bb. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. split;[exact (Fr q' W1 W2 W3)|exact En].
Qed.
