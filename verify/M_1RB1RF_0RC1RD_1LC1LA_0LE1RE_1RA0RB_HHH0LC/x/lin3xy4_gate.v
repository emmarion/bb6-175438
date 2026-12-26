(* lin3xy4_gate (stage lin3xy4): A VISIT AT A DATE 0 mod 4 THAT MISSES THE TOLL, ANY ROW j, EVERY PRICE WITH 15 A <= 352 X.
     gates : the word above takes the visit, the third gap holds, and what is handed up is the next row's own input at its deadline (row two: lin3xi2_visit, lin3xy4_slot2; row three: lin3e772_gates; rows four and up: lin3xx7_ready, lin3xy4_slot4);
     visit_wide : the visit in any flexible clock, the runs above going from R to U by one visit of the row above at its deadline.
   Level a variable, no cap, no width, no test. *)
From BusyCoq Require BB62 Individual62 TM.
From L3 Require lin3xy4_slot2 lin3xy4_slot4 lin3xi2_visit lin3xx7_ready lin3xx7_slot lin3xu8_pass lin3xu8_visit lin3xu8_good lin3xw7_ready lin3e772_gates lin3e772_clock lin3e772_hit lin3e772_test lin3e771_clock lin3e764_base lin3e764_frame lin3e763_chain lin3e765_back lin3e764_clock lin3e645_wide lin3e581_range lin3e774_inside lin3e774_third lin3e774_residue lin3e769_ready lin3e729_caller lin3e674_clock lin3e672_lean lin3e666_tail lin3e669_align lin3e653_start lin3e617_path lin3e650_pair lin3e596_link lin3e584_row lin3e584_plan lin3e573_order lin3e572_step lin3e570_slots lin3e566_stream lin3e564_request lin3e565_seed lin3e565_tail lin3e525_tick lin3e230_cost lin3xu0_walk lin3i49_final lin3e221_loop lin3xe2_rows lin3xi2_spent lin3e786_test lin3e583_block lin3e572_depth lin3e572_real lin3e41_fin lin3e40_w4 lin3e566_law.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.
Local Notation profile := lin3e584_row.profile.
Local Notation amount := lin3e584_plan.amount.
Local Notation thirdLength := lin3e565_tail.thirdLength.
Local Notation thirdDate := lin3e565_seed.thirdDate.
Local Notation horizonX := lin3e653_start.horizonX.
Local Notation horizonY := lin3e653_start.horizonY.
Local Notation routePaid := lin3e583_block.routePaid.
Local Notation feeAt := lin3e570_slots.feeAt.
Local Notation savedAt := lin3e570_slots.savedAt.
Local Notation rowGap := lin3e566_stream.rowGap.
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e570_row.rowPrice lin3e570_slots.feeAt horizonX horizonY tollL.
(* the row's own route up to its date, with no state of any row *)
Theorem route_up n i : let k:=level n in 7<=k -> i+7<=k -> forall l,l<=thirdLength (rU k (S (S i))) -> routePaid (profile k i) (amount k i) l.
Proof.
 intros k K I. rewrite (lin3xu0_row.up_date k i). destruct i as [|i].
 - pose proof (lin3e764_base.base_carry n 0 (k-7) ltac:(fold k;lia)) as Fr. destruct Fr as (_ & _ & Due & _).
   change (lin3e763_chain.windowRows (level n) 0) with (lin3e650_pair.prefix2 k++[(profile k 0,amount k 0)]) in Due. exact (lin3xu8_pass.due_last _ _ _ _ Due).
 - pose proof (lin3e764_frame.carry_frame n (S i) (S i) (k-8-i) ltac:(fold k;lia) (le_n _)) as Fr. cbn [lin3e764_clock.ordinary] in Fr. fold k in Fr.
   assert (Em:lin3xe2_rows.md k (S i)=fst (lin3e764_clock.ordinary k i)) by reflexivity.
   unfold lin3xe2_rows.ud. rewrite Em. destruct (lin3e764_clock.ordinary k i) as [m0 site]. destruct Fr as (_ & _ & Due & _).
   change (lin3e763_chain.windowRows k (S i)) with (lin3e763_chain.windowRows k i++[(profile k (S i),amount k (S i))]) in Due. exact (lin3xu8_pass.due_last _ _ _ _ Due).
Qed.
Definition wideRow k j : Prop := lin3xu0_walk.evenRow (rD k j) (rR k j) (rU k j) (rM k j) /\ rU k j mod 4=0 /\
 (15*lin3e772_index.chargeAt (dP (rD k j)) (rowPrice (rD k j) (rR k j) (rU k j))<=352*4^Z.of_nat (dP (rD k j)))%Z.
Section Gate.
Variables n j:nat.
Local Notation k := (level n).
Hypothesis K : 7<=k.
Hypothesis J : j+5<=k.
Hypothesis W : wideRow k j.
Local Notation d := (rD k j).
Local Notation r := (rR k j).
Local Notation u := (rU k j).
Local Notation m := (rM k j).
Local Notation P := (dP (rD k j)).
Local Notation x := (rowPrice (rD k j) (rR k j) (rU k j)).
Lemma phase0 : u=thirdDate (thirdLength u)+3.
Proof. destruct W as ((_ & _ & X12 & _) & M4 & _). exact (lin3xi2_spent.date40 _ M4 X12). Qed.
Lemma early1 : S u<m. Proof. exact (proj1 (proj2 (proj1 W))). Qed.
Lemma over1 : (dM d<x)%Z.
Proof. destruct (lin3xu0_row.date_stop k j K) as (_ & [E|E] & _);[pose proof early1;lia|exact E]. Qed.
Lemma positive1 : (0<=x)%Z.
Proof.
 destruct (lin3xu0_row.row_plain k j K ltac:(lia)) as (V & _). pose proof (Nat.Div0.mul_div_le u 2).
 exact (Z.le_trans _ _ _ (proj1 (proj2 (proj2 (proj2 (proj1 V))))) (lin3e669_align.floor_value d r u (u/2) V ltac:(lia))).
Qed.
Lemma digit1 : (x mod lin3e9_inv.mZ (dh d)=dc d)%Z.
Proof.
 pose proof early1. destruct (lin3xu0_row.row_ready k j K ltac:(lia) ltac:(lia)) as (_ & _ & _ & _ & _ & Mk). exact (Mk u (u/2) (le_n _) (le_n _)).
Qed.
Definition gatesAt : Prop :=
 lin3e774_inside.trainPrice d x /\ lin3e769_ready.slotReady P x (feeAt d r (thirdDate (thirdLength u))) /\
 (0<=lin3e230_cost.thirdGap P (savedAt d r (thirdDate (thirdLength u)) (rowGap d r (thirdLength u))))%Z /\
 lin3e525_tick.further P x (feeAt d r (thirdDate (thirdLength u))) (savedAt d r (thirdDate (thirdLength u)) (rowGap d r (thirdLength u)))=rowIn (rD k (S j)) (rR k (S j)) (rM k (S j)) /\
 dP (rD k (S j))=Pnx P.
Lemma gates_two : j=0 -> gatesAt.
Proof.
 intro E. pose proof W as (_ & _ & Ch). pose proof phase0 as Ph. unfold gatesAt. rewrite E in Ch,Ph|-*.
 change (rU k 0) with (horizonX k) in Ph,Ch|-*. change (rD k 0) with (lin3e437_six.secondD k) in Ch|-*. change (rR k 0) with (lin3e554_source.initialUpper k) in Ch|-*.
 split;[exact (proj2 (lin3e786_test.second_train k K) Ch)|].
 split;[exact (lin3xy4_slot2.slot_two_wide k _ K Ph Ch)|].
 split;[exact (proj2 (lin3xi2_visit.ready_room k _ K Ph))|]. split;[|reflexivity].
 rewrite (lin3xi2_visit.sent_three k _ K Ph). change (rR k 1) with (lin3e566_law.thirdValue k 0). rewrite <-(lin3i49_final.third_base k K). reflexivity.
Qed.
Lemma gates_three : j=1 -> gatesAt.
Proof.
 intro E. pose proof W as (_ & _ & Ch). pose proof phase0 as Ph. pose proof over1 as Ov. pose proof positive1 as Po. pose proof digit1 as Dg. pose proof early1 as Lt. unfold gatesAt. rewrite E in Ch,Ph,Ov,Po,Dg,Lt|-*.
 change (rU k 1) with (horizonY k) in Ph,Ch,Ov,Po,Dg,Lt|-*. change (rM k 1) with (thirdLength (horizonX k)) in Lt. change (rM k 2) with (thirdLength (horizonY k)).
 change (rR k 1) with (lin3e566_law.thirdValue k 0) in Ch,Ov,Po,Dg|-*.
 assert (Tp:lin3e774_inside.trainPrice (rD k 1) (rowPrice (rD k 1) (lin3e566_law.thirdValue k 0) (horizonY k))).
 { change (rD k 1) with (lin3e41_fin.d4K k 0 0 0) in Po,Ch,Dg|-*.
   assert (H1:dh (lin3e41_fin.d4K k 0 0 0)=k+9) by reflexivity. assert (H2:dc (lin3e41_fin.d4K k 0 0 0)=lin3e40_w4.c4h k) by reflexivity. rewrite H1,H2 in Dg.
   exact (conj Po (conj Ch (lin3e774_third.third_good k _ ltac:(clear -K;lia) Dg))). }
 rewrite <-(lin3i49_final.third_base k K) in Tp,Ch,Ov,Po,Dg|-*. change (rD k 1) with (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) in Tp,Ch,Ov,Po,Dg|-*.
 pose proof (lin3e653_start.computed_second k K) as X. pose proof (lin3e653_start.computed_third k K) as Y.
 split;[exact Tp|].
 destruct (lin3e772_gates.margin_gates k _ _ K X Y ltac:(lia) Ph Ov (conj Po Ch)) as (Sl & Rm).
 split;[exact Sl|]. split;[exact Rm|]. split;[exact (lin3e772_clock.last_input k _ _ K X Y ltac:(lia) Ph Po)|].
 exact (proj1 (lin3e771_clock.fourth_relation k _ _ K X Y)).
Qed.
Lemma gates_up i : j=S (S i) -> gatesAt.
Proof.
 intro E. pose proof W as (_ & _ & Ch). pose proof phase0 as Ph. pose proof positive1 as Po. pose proof digit1 as Dg. unfold gatesAt.
 pose proof (route_up n i K ltac:(lia)) as Route. pose proof (lin3xw7_ready.floor52 k (k-7) j ltac:(lia) ltac:(lia)) as Fl.
 pose proof (lin3xu0_row.row_fund k j K ltac:(lia)) as Fu. destruct (lin3xu0_row.row_plain k j K ltac:(lia)) as (V & _).
 assert (Sz:dP (rD k (S j))=Pnx P) by exact (lin3xu0_row.row_next_size k j K ltac:(lia)).
 rewrite E in Ch,Ph,Po,Dg,Fl,Fu,V,Sz|-*. set (u0:=rU k (S (S i))) in *. set (h:=thirdLength u0) in *.
 change (rD k (S (S i))) with (profile k i) in *. change (rR k (S (S i))) with (amount k i) in *. change (rD k (S (S (S i)))) with (profile k (S i)) in *. change (rR k (S (S (S i)))) with (amount k (S i)). change (rM k (S (S (S i)))) with h.
 assert (Fd:forall l,thirdDate h<=l<thirdDate h+3 -> rowFund (profile k i) (amount k i) l) by (intros l L;apply Fu;lia).
 split. { split;[exact Po|]. split;[exact Ch|]. intro Mi. destruct (lin3e645_wide.all_width k i K ltac:(lia)) as (W3 & W4). unfold lin3e581_range.childH in W3,W4.
   exact (lin3xu8_good.profile_good k i _ ltac:(lia) ltac:(lia) ltac:(lia) Dg Mi). }
 assert (Rm:lin3xx7_slot.dateRoom k i (thirdDate h)) by (apply lin3xx7_slot.room_floor;[lia|replace (k-5-S (S i)) with (k-7-i) in Fl by lia;lia]).
 rewrite Ph in Po,Ch|-*. 
 pose proof (lin3xy4_slot4.slot_wide k i (amount k i) (thirdDate h) K ltac:(lia) Fd (proj1 (proj2 (proj2 V))) Rm) as Slot. cbv zeta in Slot.
 split;[exact (Slot Ch)|]. split;[exact (proj2 (lin3xx7_ready.ready_room k i h K ltac:(lia) Route Fd Po))|].
 split;[exact (lin3xx7_ready.sent_up k i h K ltac:(lia) Route Fd Po)|exact Sz].
Qed.
Theorem gates : gatesAt.
Proof. destruct (Nat.eq_dec j 0) as [E|N0];[exact (gates_two E)|]. destruct (Nat.eq_dec j 1) as [E|N1];[exact (gates_three E)|]. exact (gates_up (j-2) ltac:(lia)). Qed.
Theorem visit_wide A R U z c : lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (rowIn d r) m A ->
 lin3e672_lean.walks (dP (rD k (S j))) (rowIn (rD k (S j)) (rR k (S j)) (rM k (S j))) [] R [] U ->
 A R u z c -> lin3e729_caller.returnedRow d r u z [] ->
 exists dst,c -[tm]->* dst /\ A (lin3f27_fold.rowsRuns [rowV k j false Carry] U) m [] dst.
Proof.
 intros Flex Walk Up St Rt. destruct gates as (Tp & Sl & Rm & Snt & Sz). rewrite <-Snt,Sz in Up. pose proof W as ((_ & _ & _ & _ & Tl & _) & _). pose proof early1 as E1.
 destruct (lin3xu8_visit.carry_visit A d r (S j) u m R z c U Flex Walk ltac:(lia) phase0 (lin3xu0_row.row_ready k j K ltac:(lia)) (conj over1 Tl) Tp Sl Rm Up St Rt) as (dst & Run & At).
 exists dst. exact (conj Run At).
Qed.
End Gate.
