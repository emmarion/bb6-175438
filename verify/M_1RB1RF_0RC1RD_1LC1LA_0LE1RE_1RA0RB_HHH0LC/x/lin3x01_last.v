From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3e137_cnt lin3e20_zone lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e35_kap lin3e41_tow lin3e504_hist lin3e584_row lin3e659_bound lin3e670_initial lin3e671_law lin3e699_guard lin3e705_end lin3e705_gate lin3e714_train lin3e716_iter lin3e756_wide lin3e785_join lin3e786_switch lin3e786_test lin3f27_fold lin3f27_link lin3i22_rear lin3i39_rows lin3i42_link lin3i42_low lin3i45_band lin3i48_level lin3i48_shape lin3r_rules lin3v05_band lin3v05_end lin3v05_front lin3v06_coarse lin3v06_grow lin3v08_fold lin3v10_gen lin3v11_tielevel lin3v13_scan lin3v14_face lin3v15_empty lin3v15_faceg lin3v15_last lin3v16_mfour lin3w01_gen lin3x01_empty.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e20_zone lin3e41_tow lin3e659_bound.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale lin3e227_upper.tollL.
From L3 Require Import lin3e716_iter lin3e221_loop lin3e223_place lin3e257_measured lin3e259_index lin3e504_hist lin3e671_law.
Local Open Scope nat_scope.
Local Opaque rootDate.
From L3 Require Import lin3e670_initial.
Local Open Scope nat_scope.
Local Opaque lin3e669_align.rootLen lin3e594_prefix.passGaps.
From L3 Require Import lin3e699_guard.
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
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque upperP.
From L3 Require Import lin3e699_guard lin3e671_law.
Local Open Scope nat_scope.
Local Opaque lastTurn lin3e787_visit.lastRear lin3e712_rest.previousGaps.
From L3 Require Import lin3e786_switch.
Local Open Scope nat_scope.
Local Opaque secondToll lin3e787_pair.pairSite lin3e787_shift.beforeShift.
From L3 Require Import lin3e137_cnt lin3e223_place lin3e35_kap lin3e705_end.
Local Open Scope nat_scope.
Local Transparent lin3e787_pair.pairSite lin3e787_shift.beforeShift.
Local Opaque lin3f01_enter.trainRuns lin3f01_enter.olderRuns lin3f01_enter.trailIndex lin3f01_trail.tailAt lin3f01_trail.headFits.
From L3 Require Import lin3e504_hist lin3e137_cnt lin3e705_gate lin3e716_iter lin3i45_band.
Local Open Scope nat_scope.
Local Notation profile := lin3e584_row.profile.
Local Notation rootDate := lin3e671_law.rootDate.
Local Notation nextAt := lin3i22_rear.nextAt.
Local Notation mk2 := (lin3e259_index.markerAt 2).
Local Notation Wk := lin3v05_end.Wk.
Local Notation shapeF := lin3v14_face.shapeF.
Local Notation guardsFG := lin3v15_faceg.guardsFG.
Local Notation frontFG := lin3v15_faceg.frontFG.
Local Notation winFG := lin3v15_faceg.winFG.
Local Notation rowsG := lin3v15_last.rowsG.
Local Notation emptySlot := lin3v15_empty.emptySlot.
Local Notation uWide := lin3v16_mfour.uWide.
Local Notation frWF := lin3v16_mfour.frWF.
Local Notation qeWF := lin3v16_mfour.qeWF.
Theorem front_band2G n z fr qe u0 sv h lo hi HI fs v :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> rootDate k<=u0<=S (rootDate k) -> guardsFG n z fr qe u0 sv (S (S q)) h lo hi HI fs ->
 lin3v08_fold.uT n<=v+2 -> v<=lin3v08_fold.uT n+2 ->
 v*(PK k+3)+2*q+7<=qe -> qe<=v*(PK k+3)+2*q+16*(PK k+3)+40 ->
 frontFG n z qe u0 sv (S (S q)).
Proof.
 intros k q K U0 (Cm & Hh & _ & G1 & _) V1 V2 QL QH. subst k q.
 pose proof (lin3v06_grow.coarse_all n z K) as (R1 & R2 & R3 & Cn & G).
 unfold frontFG. cbv zeta. intros q' W.
 unfold winFG in W. cbv zeta in W. destruct W as [Lo Hi].
 cbn [lin3i42_low.rowsLowG lin3f27_fold.rowsGrow] in Lo,Hi.
 cbv zeta in R1,R2,R3,Cn,G,G1.
 unfold lin3i48_shape.rootRow in G. cbn [lin3f27_fold.rowsGrow] in G.
 destruct G1 as (_ & _ & _ & _ & Gw & _).
 pose proof (lin3v13_scan.savedV_le _ _ _ _ _ Gw) as Sv0. clear Gw.
 assert (Sv:lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) u0
   (u0/2) (S (S (lastTurn (level n)))-u0)<=u0/2+1).
 { revert Sv0. destruct (S (S (lastTurn (level n)))-u0) as [|a].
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
 revert Lo Hi G Sv QL QH R1 R2 R3 Cn C1 C2 TL EY EX EP EN HF HT L1 L2 Hz N K FX F5 V1 V2 Cm Hh U0.
 generalize (4^(5+z)),(P0K (level n)),(PK (level n)+3),(Pnx (PK (level n))+3),(dP (profile (level n) (S z))),
  (rootDate (level n)),(lastTurn (level n)),(cntA (S n) false),
  (lin3i42_low.rowsLowG (lin3i48_shape.rowsOf (level n) z)),
  (lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf (level n) z)).
 generalize (Pnx (PK (level n))),(PK (level n)).
 intros pn pk F p0 X Y T C q c low grow. intros.
 set (d:=S (S q)-u0) in *.
 assert (D:d+u0=q+2) by (unfold d;lia).
 assert (A1:2*F+2<=v+4*d) by lia.
 assert (A2:3*(v+4*d)<=22*F) by lia.
 assert (B1:T+3<=F*X) by (rewrite EX;exact L2).
 assert (B2:F*X<=T+3*F).
 { rewrite EX. replace (2*p0+5) with ((2*p0+2)+3) by lia. rewrite Nat.mul_add_distr_l. lia. }
 pose proof (lin3v05_front.lin_lo v d X Y F T A1 B1 EY) as P1.
 pose proof (lin3v05_front.lin_hi v d X Y F T A2 B2 EY) as P2.
 clearbody d. revert Lo Hi G QL QH P1 P2 FX. generalize (v*X),(d*Y),(S (S q)-C),(F*X),(1024*X). intros vX dY e FXp X1k. intros.
 pose proof (Nat.div_mod_eq C 2) as H1. pose proof (Nat.mod_upper_bound C 2 ltac:(lia)) as H2.
 pose proof (Nat.div_mod_eq u0 2) as H3. pose proof (Nat.mod_upper_bound u0 2 ltac:(lia)) as H4.
 revert G Hi Sv H1 H2 H3 H4. generalize (e*Y),(C/2),(C mod 2),(u0/2),(u0 mod 2). intros eY ch cm uh um. intros. unfold Pnx in *. lia.
Qed.
Theorem guards_empty2 n z (fr:lin3f27_link.front) qe lo hi HI fs :
 let k:=level n in let C:=rootDate k in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let sv:=emptySlot k in
 7<=k -> lin3e670_initial.rootEmpty k C -> 2*(8*k+64)<=C -> 0<wideMarker d r (S q) -> fr<>lin3f27_link.FV ->
 Pnx (dP d)+39<=lo+2*(3+z)+1 -> hi+lin3f27_link.rowGrow d r (S C) (S (S q))+3<=lin3e714_train.limit (dP d) ->
 rowsG n z (lin3i42_link.botG (lin3f27_link.FE,3) sv) qe lo hi HI (lin3f27_link.rowGrow d r (S C) (S (S q))) fs ->
 guardsFG n z fr qe (S C) sv (S (S q)) (S (mk2 C)) lo hi HI fs.
Proof.
 intros k C q d r sv K Em Big Pos Nf Lo Hi (Ok & Sum & Win & Fl).
 destruct (lin3x01_empty.empty_guard2 k fr _ hi K Em Big Pos Nf Lo Hi) as (Cq & Hh & G & _).
 unfold lin3v15_faceg.guardsFG. cbv zeta. fold k C q d r sv.
 split;[lia|]. split;[exact Hh|]. split;[exact Nf|].
 split;[exact G|]. split;[exact Ok|]. split;[exact Sum|]. split;[exact Win|exact Fl].
Qed.
Lemma wide_turns n z : level n=z+7 -> 4^(5+z)<=uWide n /\ uWide n<=16*4^(5+z).
Proof.
 intro K. destruct (lin3v06_coarse.coarse_turn n z K) as (R4 & _ & _). cbv zeta in R4.
 pose proof (lin3v06_coarse.level_system n z K) as S. cbv zeta in S. destruct S as (_ & Z & _ & _ & _ & _ & _ & C2).
 unfold lin3v16_mfour.uWide,lin3e705_gate.tailPairs,turnsLeft,leftCount.
 revert R4 Z C2. generalize (4^(5+z)),(lastTurn (level n)),(cntA (S n) false). intros F q c R4 Z C2.
 destruct (Nat.even c);
  (match goal with |- context [?w/2] => pose proof (Nat.div_mod_eq w 2) as E1;
     pose proof (Nat.mod_upper_bound w 2 ltac:(lia)) as E2;revert E1 E2;generalize (w/2),(w mod 2) end);
  intros a b E1 E2;split;lia.
Qed.
Lemma wide_low n z : level n=z+7 -> Pnx (upperP (level n))+39<=qeWF n.
Proof.
 intro K. destruct (wide_turns n z K) as [U _].
 destruct (lin3v05_band.top_facts (level n) z K) as (_ & _ & _ & _ & _ & F5 & _). cbv zeta in F5.
 unfold lin3v16_mfour.qeWF. cbv zeta. change (upperP (level n)) with (Pnx (PK (level n))).
 pose proof (Nat.mul_le_mono_r _ _ (PK (level n)+3) (Nat.le_trans _ _ _ F5 U)) as M.
 revert M. generalize (uWide n*(PK (level n)+3)),(lin3e705_gate.tailWait (lastTurn (level n))),(PK (level n)).
 intros a b p M. unfold Pnx. lia.
Qed.
Lemma wide_high n z :
 let k:=level n in let C:=rootDate k in let q:=lastTurn k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 k=z+7 -> qeWF n+lin3f27_link.rowGrow d r (S C) (S (S q))+3<=lin3e714_train.limit (dP d).
Proof.
 intros k C q d r K. subst k C q d r.
 destruct (wide_turns n z K) as [_ U].
 destruct (lin3v06_coarse.dates_digits n z K) as (C1 & C2 & Q1 & Q2). cbv zeta in C1,C2,Q1,Q2.
 destruct (lin3v05_band.top_facts (level n) z K) as (HF & _ & _ & _ & _ & F5 & _). cbv zeta in HF,F5.
 assert (Sv:lin3e716_iter.savedCount (lowD (level n) 3) (lin3e504_hist.due (level n) 0) (S (rootDate (level n)))
   (S (rootDate (level n))/2) (S (S (lastTurn (level n)))-S (rootDate (level n)))<=S (lastTurn (level n))).
 { replace (S (S (lastTurn (level n)))-S (rootDate (level n))) with (S (lastTurn (level n)-rootDate (level n))) by lia.
   cbn [lin3e716_iter.savedCount].
   replace (S (rootDate (level n))+(lastTurn (level n)-rootDate (level n))) with (S (lastTurn (level n))) by lia.
   pose proof (lin3v06_grow.wide_le (lowD (level n) 3) (lin3e504_hist.due (level n) 0) (S (lastTurn (level n)))) as W.
   pose proof (Nat.Div0.mul_div_le (S (lastTurn (level n))) 2). lia. }
 unfold lin3v16_mfour.qeWF,lin3f27_link.rowGrow,lin3e714_train.limit,lin3e705_gate.tailWait. cbv zeta.
 change (dP (lowD (level n) 3)) with (Pnx (PK (level n))).
 match type of Sv with ?a<=_ => set (sc:=a) in *;clearbody sc end.
 pose proof (Nat.Div0.mul_div_le (S (rootDate (level n))) 2) as H2.
 assert (EP:PK (level n)=2*P0K (level n)+2) by reflexivity.
 revert U C1 C2 Q1 Q2 HF F5 Sv H2 EP.
 generalize (S (rootDate (level n))/2),(uWide n),(rootDate (level n)),(lastTurn (level n)),(P0K (level n)),(PK (level n)),(4^(5+z)).
 intros ch v C q p0 pk F U C1 C2 Q1 Q2 HF F5 Sv H2 EP.
 remember (pk+3) as X eqn:EX.
 assert (X1:245*F<=X) by lia.
 assert (Y1:Pnx pk+3<=4*X) by (unfold Pnx;lia).
 assert (Y2:4*Pnx pk+16=16*X) by (unfold Pnx;lia).
 rewrite Y2,Nat.pow_2_r.
 pose proof (Nat.mul_le_mono_r _ _ X U) as M1.
 assert (T1:S (S q)-S C<=F) by lia.
 pose proof (Nat.mul_le_mono _ _ _ _ T1 Y1) as M2.
 pose proof (Nat.mul_le_mono_r _ _ X X1) as M3.
 pose proof (Nat.mul_le_mono_r _ _ X F5) as M4.
 assert (Y3:3*Pnx pk<=12*X) by (unfold Pnx;lia).
 replace (16*X*(16*X)) with (256*(X*X)) by ring.
 replace (F*(4*X)) with (4*(F*X)) in M2 by ring.
 replace (245*F*X) with (245*(F*X)) in M3 by ring.
 replace (16*F*X) with (16*(F*X)) in M1 by ring.
 revert M1 M2 M3 M4 Y3. generalize (v*X),((S (S q)-S C)*(Pnx pk+3)),(X*X),(F*X),(3*Pnx pk). intros. lia.
Qed.
Theorem wide_side n z :
 let k:=level n in let q:=lastTurn k in
 k=z+7 -> lin3i45_band.wideFour k q -> lin3e670_initial.rootEmpty k (rootDate k) ->
 0<wideMarker (lowD k 3) (lin3e504_hist.due k 0) (S q) -> lin3v16_mfour.wideSideF n.
Proof.
 intros k q K W E Pos. assert (K7:7<=k) by lia.
 destruct (wide_turns n z K) as [U _].
 pose proof (Nat.pow_le_mono_r 4 5 (5+z) ltac:(lia) ltac:(lia)) as F5. change (4^5) with 1024 in F5.
 unfold lin3v16_mfour.wideSideF. cbv zeta. fold k q.
 split;[exact W|]. split;[exact (lin3w01_gen.trail_count n z K)|].
 split;[exact (lin3x01_empty.empty_side k K7 E)|].
 split;[lia|]. split;[exact Pos|exact (lin3w01_gen.marker_ceiling n z K)].
Qed.
Lemma root_big n z : level n=z+7 -> 2*(8*level n+64)<=rootDate (level n).
Proof.
 intro K. destruct (lin3v06_coarse.dates_digits n z K) as (C1 & _). cbv zeta in C1.
 pose proof (lin3v06_grow.pow_lin z) as P. revert C1 P. rewrite K at 2. generalize (4^(5+z)),(rootDate (level n)). intros. lia.
Qed.
Lemma empty_rootE n :
 let k:=level n in 7<=k -> lin3e670_initial.rootEmpty k (rootDate k) -> lin3e786_switch.secondToll k=true ->
 lin3v15_faceg.rootE n.
Proof.
 intros k K E T. unfold lin3v15_faceg.rootE. cbv zeta. fold k.
 split;[exact E|]. split;[exact (lin3x01_empty.empty_before k K)|]. split;[exact T|exact (lin3v10_gen.horizon_call k K)].
Qed.
Lemma empty_entry n z :
 let k:=level n in
 lin3e785_join.entryPrices k z lin3e756_wide.Inner -> lin3e786_switch.secondToll k=true ->
 lin3e670_initial.rootEmpty k (rootDate k) -> lin3i48_level.entryW n z.
Proof.
 intros k P T E. unfold lin3i48_level.entryW. cbv zeta. fold k.
 split;[exact P|]. split.
 - unfold lin3e786_test.secondOK. cbv zeta. rewrite T. reflexivity.
 - right. right. exact E.
Qed.
Theorem empty_step2 n0 z (src:Q*tape) lo hi HI fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in let sv:=emptySlot k in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3i45_band.wideFour k q -> lin3e670_initial.rootEmpty k C -> 0<wideMarker d r (S q) ->
 lin3e786_switch.secondToll k=true ->
 lin3e785_join.entryPrices k z lin3e756_wide.Inner -> shapeF n z ->
 Pnx (dP d)+39<=lo+2*(3+z)+1 -> hi+lin3f27_link.rowGrow d r (S C) (S (S q))+3<=lin3e714_train.limit (dP d) ->
 rowsG n z (lin3i42_link.botG (lin3f27_link.FE,3) sv) (qeWF n) lo hi HI (lin3f27_link.rowGrow d r (S C) (S (S q))) fs ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C d r sv Ek K4 Z1 Zc W E Pos Toll Ep Sh Lo Hi Rows Start Nx.
 assert (K7:7<=k) by lia.
 assert (Nf:frWF n<>lin3f27_link.FV).
 { unfold lin3v16_mfour.frWF,lin3i39_rows.entryFront. destruct (Nat.even (uWide n));discriminate. }
 pose proof (guards_empty2 n z (frWF n) (qeWF n) lo hi HI fs K7 E (root_big n z Ek) Pos Nf Lo Hi Rows) as Gd.
 destruct (lin3v16_mfour.turns_wide n) as [T1 T2].
 assert (Fr:frontFG n z (qeWF n) (S C) sv (S (S q))).
 { apply (front_band2G n z (frWF n) (qeWF n) (S C) sv _ lo hi HI fs (uWide n) Ek ltac:(fold k C;lia) Gd T1 T2);
    unfold lin3v16_mfour.qeWF,lin3e705_gate.tailWait;cbv zeta;lia. }
 exact (lin3v16_mfour.merge_four_fold_empty n0 z src lo hi HI fs Ek K4 Z1 Zc (wide_side n z Ek W E Pos)
   (empty_rootE n K7 E Toll) (empty_entry n z Ep Toll E) Sh Gd Fr Start Nx).
Qed.
Definition loWF n z := qeWF n-(2*(3+z)+1).
Definition hiWF n z :=
 let k:=level n in
 qeWF n+lin3f27_link.rowGrow (lowD k 3) (lin3e504_hist.due k 0) (S (rootDate k)) (S (S (lastTurn k)))
 +lin3f27_fold.rowsGrow (lin3i48_shape.rowsOf k z).
Theorem empty_step_two n0 z (src:Q*tape) fs :
 let n:=S n0 in let k:=level n in let q:=lastTurn k in let C:=rootDate k in
 let d:=lowD k 3 in let r:=lin3e504_hist.due k 0 in
 k=z+7 -> k mod 4=3 -> 1<=z -> (Z.of_nat z+16<=1073741824)%Z ->
 lin3i45_band.wideFour k q -> lin3e670_initial.rootEmpty k C -> C mod 4=2 -> 0<wideMarker d r (S q) ->
 lin3e786_switch.secondToll k=true ->
 lin3e785_join.entryPrices k z lin3e756_wide.Inner -> shapeF n z ->
 lin3v11_tielevel.okL2 10%Z (Pnx (upperP k)) (lin3f27_link.F1,3) (loWF n z) (hiWF n z) (lin3i48_shape.rowsOf k z) fs ->
 fst (List.last fs (lin3f27_link.F1,3))=lin3f27_link.F1 ->
 c0 -[tm]->+ src -> nextAt n0 z false (Wk n z) src ->
 exists dst,src -[tm]->+ dst /\ nextAt n (S z) false (Wk (S n) (S z)) dst.
Proof.
 intros n k q C d r Ek K4 Z1 Zc W E M4 Pos Toll Ep Sh Ok Fl Start Nx.
 assert (K7:7<=k) by lia.
 pose proof (root_big n z Ek) as Big. fold k C in Big.
 destruct (lin3v15_empty.empty_slots_two k K7 E ltac:(fold C;lia) M4) as [_ Bf].
 pose proof (wide_low n z Ek) as Lw. fold k in Lw.
 pose proof (wide_high n z Ek) as Hw. cbv zeta in Hw.
 destruct (lin3v05_band.top_facts k z Ek) as (_ & _ & _ & _ & Hz & _ & _). cbv zeta in Hz.
 assert (Rm:2*(3+z)+1<=qeWF n).
 { revert Lw. change (upperP k) with (Pnx (PK k)). unfold Pnx,PK. generalize (qeWF n). intros a Lw. lia. }
 assert (El:loWF n z+2*(3+z)+1=qeWF n) by (unfold loWF;lia).
 apply (empty_step2 n0 z src (loWF n z) (qeWF n) (hiWF n z) fs Ek K4 Z1 Zc W E Pos Toll Ep Sh);[|exact Hw| |exact Start|exact Nx].
 - fold n. rewrite El. exact Lw.
 - fold n k. rewrite Bf. unfold lin3v15_last.rowsG. cbv zeta. fold k.
   split;[exact Ok|]. split;[unfold hiWF;cbv zeta;fold k;lia|]. split;[rewrite El;lia|exact Fl].
Qed.
