From L3 Require lin3e137_cnt lin3e196_num lin3e196_train lin3e20_zone lin3e212_short lin3e221_loop lin3e223_place lin3e257_measured lin3e35_kap lin3e41_tow lin3e456_mar lin3e504_hist lin3e56_memo lin3e584_row lin3e653_find lin3e659_bound lin3e671_law lin3e699_guard lin3e705_end lin3e714_train lin3e72_ind lin3f27_fold lin3f27_link lin3i18_cap lin3i48_shape lin3v05_band lin3v05_front lin3v06_coarse lin3v06_grow lin3v08_fold lin3v14_twin lin3w03_size.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e221_loop lin3e223_place lin3e257_measured lin3e504_hist lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
Local Open Scope nat_scope.
Local Opaque lin3e696_room.lastRoom lastTurn lin3e716_iter.rearAfter lin3e716_seed.rootSeed.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
Local Open Scope nat_scope.
Local Opaque lin3e786_switch.secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation mul_lin := lin3w03_size.mul_lin.
Local Notation wideMarker := lin3e659_bound.wideMarker.
Lemma turns_near m q h : 8*q+60<=cntA m false -> 18+4*q<=h<=18+4*q+4 ->
 2*turnsLeft m h+8*q+37<=cntA m false /\ cntA m false<=2*turnsLeft m h+8*q+47.
Proof.
 intros C H. unfold turnsLeft,leftCount. revert C. generalize (cntA m false). intros c C.
 destruct (Nat.even c);
  (match goal with |- context [?w/2] => pose proof (Nat.div_mod_eq w 2) as E1;
     pose proof (Nat.mod_upper_bound w 2 ltac:(lia)) as E2;revert E1 E2;generalize (w/2) (w mod 2) end);
  intros a b E1 E2;split;lia.
Qed.
Lemma sweep_small n z : level n=z+7 -> lin3e456_mar.sweep_size (S n)<=24*P0K (level n)+85.
Proof.
 intro K. pose proof (lin3i18_cap.scale_rel (S n) ltac:(unfold level in K;lia)) as S1.
 replace (S n+4) with (S (level n)) in S1 by (unfold level;lia).
 rewrite (lin3e212_short.next_scale (level n) ltac:(unfold level;lia)) in S1.
 unfold lin3e456_mar.sweep_size,lin3e196_train.shortP,lin3e196_num.sizeC. revert S1.
 generalize (lin3e56_memo.lp (lin3e72_ind.seqL (S n))) (P0K (level n)). intros. lia.
Qed.
Theorem stop_sizes n z qe h mm :
 level n=z+7 ->
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let T:=dP (profile k (S z)) in
 let u:=turnsLeft (S n) h in
 let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C mm in
 let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 18+4*q<=h<=18+4*q+4 -> S q<=mm<=S (S q) ->
 PK k+3+u*(PK k+3)<=qe -> qe<=lin3e456_mar.sweep_size (S n)+4*PK k+11+u*(PK k+3)+2*q+20 ->
 T+39+(2*(3+z)+1)<=qe /\ qe+gr+gs+gs+16<=48*T /\ qe+gr+gs<=16*T.
Proof.
 intros K k q C T u gr gs Hh Hm QL QU.
 pose proof (lin3w03_size.grow_rows n z K) as GS. cbv zeta in GS. fold k T gs in GS.
 pose proof (sweep_small n z K) as SW. fold k in SW.
 pose proof (lin3v06_grow.coarse_all n z K) as (_ & _ & R3 & Cn & _). cbv zeta in R3,Cn. fold k q C in R3,Cn.
 pose proof (lin3v06_coarse.dates_digits n z K) as (D1 & D2 & D3 & D4). cbv zeta in D1,D2,D3,D4. fold k q C in D1,D2,D3,D4.
 pose proof (lin3v06_coarse.level_system n z K) as (_ & FZ & _). cbv zeta in FZ.
 destruct (lin3v05_band.top_facts k z K) as (HF & HT & L1 & L2 & Hz & F1 & _). cbv zeta in HF,HT,L1,L2,F1. fold T in HT,L1,L2.
 assert (N:n=z+3) by (unfold level in K;lia).
 destruct (lin3v05_front.cnt_closed (S n)) as [C1 C2].
 replace (S n+2) with (S (5+z)) in C1,C2 by lia. rewrite Nat.pow_succ_r' in C1,C2.
 pose proof (turns_near (S n) q h) as TL.
 assert (FZ':1024*(z+1)<=4^(5+z)) by lia. clear FZ.
 fold u in TL. clearbody u.
 pose proof (lin3v06_grow.row_cap (lowD k 3) (lin3e504_hist.due k 0) C mm ltac:(lia)) as RC. fold gr in RC.
 change (dP (lowD k 3)) with (Pnx (PK k)) in RC.
 assert (EX:PK k+3=2*P0K k+5) by (unfold PK;lia).
 assert (EN:Pnx (PK k)+3+1=4*(PK k+3)) by (unfold Pnx;lia).
 rewrite <-EX in L2.
 assert (B2:4^(5+z)*(PK k+3)<=T+3*4^(5+z)).
 { rewrite EX. replace (2*P0K k+5) with ((2*P0K k+2)+3) by lia. rewrite Nat.mul_add_distr_l. lia. }
 clearbody gr gs.
 revert GS SW R3 Cn D1 D2 D3 D4 HF HT L1 L2 Hz F1 C1 C2 QL QU TL RC EX EN FZ' B2.
 generalize (lin3e456_mar.sweep_size (S n)) (cntA (S n) false) (4^(5+z)) (P0K k) T. clear T. clearbody q C.
 intros sw c F p0 T. intros.
 specialize (TL ltac:(lia) Hh).
 set (d:=mm-C) in *. assert (D:d+C=mm) by (unfold d;lia). clearbody d.
 assert (U1:3*F<=2*u+0) by lia.
 assert (U2:1000*u<=1734*F+0) by lia.
 assert (U3:1000*d<=102*F+2000) by lia.
 pose proof (mul_lin 3 2 0 F u (PK k+3) ltac:(lia)) as M1.
 pose proof (mul_lin 1000 1734 0 u F (PK k+3) U2) as M2.
 pose proof (mul_lin 1000 102 2000 d F (PK k+3) U3) as M3.
 assert (M4:d*(Pnx (PK k)+3)+d=4*(d*(PK k+3))) by (rewrite <-Nat.mul_succ_r,<-Nat.add_1_r,EN;ring).
 assert (X1:1024*(PK k+3)<=T+3072) by lia.
 pose proof (Nat.div_mod_eq C 2) as H1. pose proof (Nat.mod_upper_bound C 2 ltac:(lia)) as H2.
 pose proof (Nat.div_mod_eq mm 2) as H3. pose proof (Nat.mod_upper_bound mm 2 ltac:(lia)) as H4.
 revert QL QU RC M1 M2 M3 M4 B2 L2 X1 H1 H2 H3 H4 EX.
 generalize (u*(PK k+3)) (F*(PK k+3)) (d*(PK k+3)) (d*(Pnx (PK k)+3)) (C/2) (C mod 2) (mm/2) (mm mod 2).
 intros uX FX dX dY ch cm qh qm. intros. unfold Pnx in *. repeat split;lia.
Qed.
Theorem pinch_sizes n z :
 level n=z+7 ->
 let k:=level n in let q:=lastTurn k in let C:=rootDate k in let T:=dP (profile k (S z)) in
 let qe:=lin3v14_twin.qeMP n in
 let gr:=lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) C (S q) in
 let gs:=lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z) in
 T+39+(2*(3+z)+1)<=qe /\ qe+gr+gs+gs+16<=48*T /\ qe+gr+gs<=16*T.
Proof.
 intros K k q C T qe. apply (stop_sizes n z qe (18+4*q+2) (S q) K);fold k q;[lia|lia| |];
  unfold qe,lin3v14_twin.qeMP,lin3v08_fold.uT;cbv zeta;fold k q;
  generalize (turnsLeft (S n) (18+4*q+2)*(PK k+3)) (lin3e456_mar.sweep_size (S n));intros a b;
  destruct (Nat.even (turnsLeft (S n) (18+4*q+2)));lia.
Qed.
Local Transparent lin3e659_bound.wideMarker.
Lemma wide_half d r u : wideMarker d r u<=u/2.
Proof. unfold wideMarker. exact (proj1 (lin3e653_find.boundary_spec _ _)). Qed.
Local Opaque lin3e659_bound.wideMarker.
Theorem pinch_room n z :
 level n=z+7 -> let k:=level n in let q:=lastTurn k in
 lin3v14_twin.qeMP n+wideMarker (lowD k 3) (lin3e504_hist.due k 0) q+1<=lin3e714_train.limit (upperP k).
Proof.
 intros K k q. destruct (pinch_sizes n z K) as (_ & _ & A). cbv zeta in A. fold k q in A.
 pose proof (lin3w03_size.limit_up k z K) as L. pose proof (wide_half (lowD k 3) (lin3e504_hist.due k 0) q) as W.
 destruct (lin3v05_band.top_facts k z K) as (HF & _ & L1 & _ & _ & F1 & _). cbv zeta in HF,L1,F1.
 pose proof (lin3v06_coarse.dates_digits n z K) as (_ & _ & _ & D4). cbv zeta in D4. fold k q in D4.
 pose proof (Nat.Div0.mul_div_le q 2) as Q. pose proof (Nat.mul_le_mono_l 4 (2*P0K k+2) (4^(5+z)) ltac:(lia)) as M.
 revert A L W L1 D4 Q M F1. generalize (lin3v14_twin.qeMP n) (wideMarker (lowD k 3) (lin3e504_hist.due k 0) q) (lin3e714_train.limit (upperP k)).
 generalize (dP (profile k (S z))) (4^(5+z)) (q/2) (4^(5+z)*(2*P0K k+2)). clearbody q. intros. lia.
Qed.
