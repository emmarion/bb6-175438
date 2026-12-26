(* lin3xs6_z_xd0_sweep: lin3xd0_sweep WITHOUT ANY CONSTANT LEVEL CAP.  Written by work/lin3xs6/gen6.py: only the items above a cap; the rest is imported from lin3xd0_sweep. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3b2_rle lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e395_band lin3e41_tow lin3e573_order lin3e584_row lin3e714_train lin3xs6_z_e714_train lin3e716_iter lin3e725_tag lin3e772_index lin3e9_unit lin3f27_fold lin3f27_link lin3xs6_z_f27_link lin3h05_origin lin3h15_e504_hist lin3h92_meter lin3h97_link lin3xs6_z_h97_link lin3i03_meter lin3i42_end lin3i42_low lin3r_rules lin3v11_tierows lin3xs6_z_v11_tierows lin3w09_root lin3x03_mid lin3x03_tape lin3xs6_z_x03_tape lin3x07_site lin3xs6_z_x07_site lin3x10_root lin3xs6_z_x10_root lin3x11_step lin3xs6_z_x11_step lin3x29_guard lin3xs6_z_x29_guard lin3xd0_debris lin3xs6_z_xd0_debris lin3xd0_guard lin3xs6_z_xd0_guard lin3xd0_root.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e20_zone lin3e41_tow lin3e573_order.
Import ListNotations.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured.
From Coq Require Import List Arith Lia ZArith NArith.
From L3 Require Import lin3e41_tow lin3e221_loop.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e9_unit lin3e20_zone.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e223_place.
Import ListNotations.
From L3 Require Import lin3e223_place.
From L3 Require Import lin3e716_iter.
From L3 Require Import lin3xd0_sweep.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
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
Local Notation wid n := (fun FbN=>lin3e395_band.initial_width (S n) FbN).
Local Notation up n := (upperP (level n)).
Local Notation QLn n := (lin3h92_meter.lastTurnL (level n)).
Local Notation low n := (lin3e257_measured.lowD (level n) 3).
Local Notation seed n := (@lin3h15_e504_hist.due true (level n) 0).
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation rowGrow := lin3f27_link.rowGrow.
Theorem short_run n m fr0 qe : 7<=level n -> level n<=16*m+43 -> lin3xd0_root.shortRootAt n m ->
 (forall Q,Q<lin3x03_mid.cutDate m 3 -> lin3h05_origin.roomAtO true n Q) -> lin3xs6_z_x07_site.passF n (wid n) fr0 qe ->
 let C:=lin3x03_mid.cutDate m 3 in let sc:=lin3xs6_z_x10_root.countG n C (S (QLn n)) in
 0<sc -> lin3e725_tag.pricesFit (low n) (seed n) (S (QLn n)) sc -> 64<=qe -> qe+1+sc<=lin3e714_train.limit (up n) ->
 forall (FbN:N) ws X (c:Q*tape),lin3w09_root.callEnd n m FbN ws X c ->
 exists dst,c -[tm]->* dst /\
  lin3i03_meter.metAt (wid n FbN) (S n) (lin3xs6_z_h97_link.frontS 9 (up n) (lin3x03_tape.settle fr0) (qe+sc))
   (den (lin3xs6_z_x10_root.rearG n C (lin3xd0_root.shortRear n m ws X) (S (QLn n)))) dst.
Proof.
 intros K HD LR Room Pa C sc S0 Pf Q0 Lm FbN ws X c H.
 pose proof (lin3xd0_root.short_ready n m K LR) as RR.
 destruct (lin3xd0_root.short_refusal n m K HD LR Room FbN ws X c H) as (c1 & R1 & A1).
 destruct (lin3xs6_z_x10_root.stop_passG n C (lin3xd0_root.shortRear n m ws X) K RR (wid n) fr0 qe Pa (conj S0 (conj Pf (conj Q0 Lm))) FbN c1 A1) as (dst & R2 & A2).
 exists dst. split;[exact (evstep_trans _ _ _ _ R1 (progress_evstep _ _ _ R2))|exact A2].
Qed.
Definition shortRows (n m z qe:nat) (RowsP:list lin3f27_fold.rowD->Prop) : Prop :=
 let T:=dP (lin3e584_row.profile (level n) (S z)) in let gr:=rowGrow (low n) (seed n) (4*m+16) (S (QLn n))+(up n+4) in
 forall wz,RowsP wz -> exists lo hi bb,
  length wz=3+z /\ lo+2*length wz+1<=qe<=hi /\ Pnx (up n)+39<=lo+2*length wz+1 /\ hi+gr+3<=lin3e714_train.limit (up n) /\
  lin3xs6_z_v11_tierows.rowsOKG2 10 (Pnx (up n)) (FV,3) lo (hi+gr) wz /\ lin3v11_tierows.rowsFrontG2 (FV,3) wz=(F1,bb) /\
  (forall q',qe<=q'+2*length wz+1 -> q'<=qe+gr+lin3f27_fold.rowsGrow wz ->
    qe+(S (QLn n)-(4*m+16))*(up n+3)+lin3i42_low.rowsLowG wz<=q'+2*length wz+1 -> 2*T<=q'<=16*T).
Theorem short_sweep n m z fr0 qe RowsP : 7<=level n -> level n<=16*m+43 ->
 lin3xd0_root.shortRootAt n m -> (15*lin3e772_index.chargeAt (up n) (lin3xd0_root.contactX n m)<=396*4^Z.of_nat (up n))%Z ->
 (forall Q,Q<lin3x03_mid.cutDate m 3 -> lin3h05_origin.roomAtO true n Q) -> lin3xs6_z_x07_site.passF n (wid n) fr0 qe ->
 (lin3e573_order.valueAt (low n) (seed n) (QLn n) 0<=lin3e9_unit.AP (up n))%Z -> 2*(8*level n+64)<=4*m+12 ->
 shortRows n m z qe RowsP ->
 lin3xs6_z_x11_step.sweepOK n m z RowsP.
Proof.
 intros K7 HD MR Band Room Pa Zero Big LR. unfold lin3xs6_z_x11_step.sweepOK. intros FbN ws l P0 zn R c CE Pz Rw.
 set (wz:=ws++lin3i42_end.tieRows l zn) in *.
 destruct (LR wz Rw) as (lo & hi & bb & Len & Win & Lo & Hi & Rest & EF & Fr). split;[exact Len|].
 pose proof (settle_down fr0) as Nf.
 assert (ES:S (lin3x03_mid.cutDate m 3)=4*m+16) by (unfold lin3x03_mid.cutDate;clear;lia).
 destruct (lin3xs6_z_xd0_guard.short_guard n m K7 MR Zero ltac:(unfold lin3x03_mid.cutDate;clear - Big;lia) (lin3x03_tape.settle fr0) (lo+2*length wz+1) hi Nf Lo
   ltac:(rewrite ES;change (dP (low n)) with (up n);clear - Hi;lia)) as (Gd & Pos).
 pose proof (proj2 (proj2 (proj2 (proj2 MR)))) as Late.
 pose proof (lin3x29_guard.big_p n K7) as Pb.
 assert (Hf:S (lin3x03_mid.cutDate m 3)/2<=S (lin3x03_mid.cutDate m 3)/2+1) by (clear;lia).
 assert (Pf:lin3e725_tag.pricesFit (low n) (seed n) (S (QLn n)) (lin3xs6_z_x10_root.countG n (lin3x03_mid.cutDate m 3) (S (QLn n))) /\
   64<=qe /\ qe+1+lin3xs6_z_x10_root.countG n (lin3x03_mid.cutDate m 3) (S (QLn n))<=lin3e714_train.limit (up n)).
 { destruct Gd as (_ & _ & _ & _ & _ & Pr & _ & _ & Lo' & Hi').
   change (dP (low n)) with (up n) in Lo',Hi'.
   assert (Sg:lin3xs6_z_x10_root.countG n (lin3x03_mid.cutDate m 3) (S (QLn n))<=rowGrow (low n) (seed n) (S (lin3x03_mid.cutDate m 3)) (S (QLn n))).
   { unfold lin3xs6_z_x10_root.countG,rowGrow. remember (S (QLn n)-S (lin3x03_mid.cutDate m 3)) as t eqn:E. destruct t as [|t];[exfalso;clear - E Late;lia|].
     cbn [lin3e716_iter.savedCount]. generalize (S t*(dP (low n)+3)). intro. clear. lia. }
   split;[exact Pr|].
   assert (Pu:25<=Pnx (up n)) by (clear - Pb;unfold Pnx;lia).
   revert Pu Lo' Hi' Sg Win. generalize (lin3xs6_z_x10_root.countG n (lin3x03_mid.cutDate m 3) (S (QLn n))),(rowGrow (low n) (seed n) (S (lin3x03_mid.cutDate m 3)) (S (QLn n))),(lin3e714_train.limit (up n)),(Pnx (up n)).
   clear. intros. lia. }
 destruct Pf as (Pr & Q0 & Lm).
 destruct (short_run n m fr0 qe K7 HD MR Room Pa Pos Pr Q0 Lm FbN ws (runsZ P0 zn R) c CE) as (mid & Run1 & At).
 destruct (lin3xd0_guard.short_debris n m K7 MR Band) as (Gc & Gt & g1 & gf & Dg & Ed).
 rewrite Ed,(lin3i42_end.tie_runs l P0 zn R Pz),<-lin3i42_end.runs_app in At. fold wz in At.
 unfold lin3xs6_z_x10_root.rearG,lin3xs6_z_x10_root.countG in At.
 pose proof (lin3xs6_z_xd0_debris.met_front_rowsS (wid n FbN) (S n) (lin3x03_tape.settle fr0) qe (low n) (seed n) (S (lin3x03_mid.cutDate m 3)) (S (lin3x03_mid.cutDate m 3)/2) (S (QLn n)) Gc Gt g1 gf wz lo hi (runsZ (lin3f27_fold.liftP (length l) P0) (skipn (length l) zn) R) mid eq_refl
   ltac:(change (129<=up n);clear - Pb;lia) ltac:(clear - Late;lia) Hf Nf Gd ltac:(rewrite ES;change (dP (low n)) with (up n);change (upperP (S (S n)+2)) with (up n);clear - Hi;lia) Dg) as Mt.
 cbv zeta in Mt.
 destruct (Mt ltac:(rewrite ES,<-Nat.add_assoc;exact Rest) Win At) as (dst & q' & Run2 & W1 & W2 & W3 & En). clear Mt.
 rewrite ES,<-(Nat.add_assoc qe) in W2. rewrite ES in W3. change (upperP (S (S n)+2)) with (up n) in En,W3. rewrite EF in En.
 exists dst,q',bb. split;[exact (evstep_trans _ _ _ _ Run1 Run2)|]. split;[exact (Fr q' W1 W2 W3)|exact En].
Qed.
