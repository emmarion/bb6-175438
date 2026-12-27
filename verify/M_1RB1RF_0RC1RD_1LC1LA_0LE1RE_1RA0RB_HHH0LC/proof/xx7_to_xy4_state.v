(* 3 former files, each a module of its old name. *)
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 e110_to_h08_path e17_to_f74_low e184_to_e227_upper e185_to_e650_third e20_to_ex5_tie e224_to_e483_uniform
 e239_to_e506_start e246_to_i25_sizes e259_to_i38_budget e267_to_e581_range e307_to_xi2_seed e318_to_e675_turn e343_to_e695_law e38_to_e579_speed
 e38_to_e772_index e39_to_w08_pow e409_to_h50_bridge e437_to_e566_core e445_to_i49_final e491_to_e706_join e522_to_e566_weight e547_to_h17_limit
 e549_to_i12_two e565_to_exv_law e569_to_e597_land e570_to_e617_path e585_to_e684_depth e586_to_e762_edge e601_to_zh2_arm e644_to_e648_wide
 e645_to_x17_dig e648_to_x93_return e649_to_ya6_rows e650_to_xv4_visit e652_to_i37_row e674_to_i47_put e714_to_x04_gap e732_to_v12_mid
 e772_to_xu8_three e774_to_xu8_good e774_to_xy4_slot2 e786_to_v10_fold exv_to_yb1_paid f17_to_h93_rows v18_to_xf4_cut xi2_to_xu0_walk xs7_to_xw4_visit
 xv4_to_ya4_high0 xx7_to_xy4_slot4 xy4_to_ze1_read ya6_one_to_three.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.
Local Notation rD := lin3xu0_row.rD.
Local Notation rR := lin3xu0_row.rR.
Local Notation rU := lin3xu0_row.rU.
Local Notation rM := lin3xu0_row.rM.

Module lin3xx7_ready.
(* A row four or higher at a date 0 mod 4 hands one more visit to the row above it.  Level k and row i variables.
   ready_room : the row's calls up to h = thirdLength u are ready and the gap handed up is not negative (lin3e768_prior.extend_ready from routes).
   sent_up    : what is handed up is the input of the row above at its own deadline: rowIn (profile k (S i)) (amount k (S i)) h. *)
Import lin3e20_zone lin3e41_tow lin3e570_row lin3e584_row lin3e584_plan lin3e565_seed.
Local Opaque lin3e570_row.rowPrice lin3e566_stream.rowGap lin3e570_slots.sentAt lin3e570_slots.feeAt.
Lemma amount_next k i : amount k (S i)=lin3e572_step.nextBase (profile k i) (amount k i). Proof. reflexivity. Qed.
Lemma input_next d f r h : lin3e572_step.nextRow d f -> lin3e570_ready.childClock d r h=rowIn f (lin3e572_step.nextBase d r) h.
Proof. intros (_ & L & C). unfold rowIn,lin3e570_ready.childClock,lin3e566_weight.childTerm,lin3e572_step.nextBase. rewrite L,C. reflexivity. Qed.
(* The two lemmas about extending a route, for any row. *)
Local Opaque profile amount.
Lemma extend_route d r h (u:=lin3e566_core.localDate (S h)) :
 lin3e42_fast.RegA (dP d) -> lin3e583_block.routePaid d r h -> (forall v,u<=v<u+3 -> rowFund d r v) -> (0<=rowPrice d r (u+3))%Z ->
 lin3e566_stream.rowReady d r h /\ (0<=lin3e230_cost.thirdGap (dP d) (lin3e570_slots.savedAt d r u (lin3e566_stream.rowGap d r h)))%Z.
Proof.
 intros R A F X. pose proof (lin3e583_block.route_lv _ _ _ A) as D. pose proof (proj1 (proj2 D)) as L. pose proof (lin3e583_block.route_rich _ _ _ R A) as G.
 pose proof (proj1 (lin3e570_block.price_bounds _ _ _ (F u ltac:(lia)))) as P0. pose proof (lin3e570_block.price_bounds _ _ _ (F (S u) ltac:(lia))) as P1. pose proof (proj1 (lin3e570_block.price_bounds _ _ _ (F (S (S u)) ltac:(lia)))) as P2.
 split.
 - split;[exact D|]. split;[exact R|]. split;[exact (lin3e583_block.route_prices _ _ _ A)|].
   rewrite <-lin3e566_stream.step_core by exact L. split;[|exact G].
   destruct (lin3e570_block.row_diagonal d r (S h) L) as (B & C & E & H).
   unfold lin3e549_fee.payable4. cbv zeta. rewrite <-B,<-C,<-E,<-H. exact (conj P0 (conj P1 (conj P2 X))).
 - unfold lin3e570_slots.savedAt. apply lin3e288_reserve.rich_gap;[exact R|exact G|exact P0|]. pose proof (lin3e288_class.max_width _ D). lia.
Qed.
Lemma sent_def d r t G : lin3e525_tick.further (dP d) (rowPrice d r (t+3)) (lin3e570_slots.feeAt d r t) (lin3e570_slots.savedAt d r t G)=lin3e570_slots.sentAt d r t G.
Proof. reflexivity. Qed.
Lemma sent_gen d r h : (2<=dlam d)%Z -> (forall j,j<=h -> lin3e566_stream.rowReady d r j) ->
 lin3e525_tick.further (dP d) (rowPrice d r (thirdDate h+3)) (lin3e570_slots.feeAt d r (thirdDate h)) (lin3e570_slots.savedAt d r (thirdDate h) (lin3e566_stream.rowGap d r h))=lin3e570_ready.childClock d r h.
Proof.
 intros L Rd. rewrite sent_def,lin3e768_prior.date_three,lin3e570_block.sent_gap by exact L. exact (lin3e566_weight.stream_law d r h Rd).
Qed.
Section Row.
Variables (k i h:nat).
Let d := profile k i.
Let r := amount k i.
Local Notation t := (thirdDate h).
Local Notation u := (thirdDate h+3).
Hypothesis K : 6<=k.
Hypothesis Ik : i+7<=k.
Hypothesis Route : forall l,l<=h -> lin3e583_block.routePaid d r l.
Hypothesis Fund : forall l,t<=l<u -> rowFund d r l.
Hypothesis P0 : (0<=rowPrice d r u)%Z.
Lemma good : LvD d /\ lin3e42_fast.RegA (dP d).
Proof. destruct (lin3e648_wide.profiles k i K ltac:(lia)) as (A & B & _). exact (conj A B). Qed.
Theorem ready_room : (forall j,j<=h -> lin3e566_stream.rowReady d r j) /\ (0<=lin3e230_cost.thirdGap (dP d) (lin3e570_slots.savedAt d r t (lin3e566_stream.rowGap d r h)))%Z.
Proof.
 destruct good as (_ & R). destruct (extend_route d r h R (Route h (le_n _))) as (A & B).
 - rewrite <-lin3e768_prior.date_three. exact Fund.
 - rewrite <-lin3e768_prior.date_three. exact P0.
 - rewrite <-lin3e768_prior.date_three in B. split;[|exact B].
   intros j J. destruct (Nat.eq_dec j h) as [->|N];[exact A|]. exact (lin3e583_block.route_ready d r j R (Route j J) (Route (S j) ltac:(lia))).
Qed.
Lemma next_input : lin3e570_ready.childClock d r h=rowIn (profile k (S i)) (amount k (S i)) h.
Proof. rewrite amount_next. exact (input_next _ _ r h (profile_next k i)). Qed.
Theorem sent_up : lin3e525_tick.further (dP d) (rowPrice d r u) (lin3e570_slots.feeAt d r t) (lin3e570_slots.savedAt d r t (lin3e566_stream.rowGap d r h))=rowIn (profile k (S i)) (amount k (S i)) h.
Proof. rewrite (sent_gen d r h (proj1 (proj2 (proj1 good))) (proj1 ready_room)). exact next_input. Qed.
End Row.
End lin3xx7_ready.

Module lin3xy4_gate.
(* A visit at a date 0 mod 4 that misses the toll, any row j, every price with 15 A <= 352 X.
     gates : the word above takes the visit, the third gap holds, and what is handed up is the next row's own input at its deadline (row two: lin3xi2_visit, lin3xy4_slot2; row three: lin3e772_gates; rows four and up: lin3xx7_ready, lin3xy4_slot4);
     visit_wide : the visit in any flexible clock, the runs above going from R to U by one visit of the row above at its deadline. *)
(* the row's own route up to its date, with no state of any row *)
Import lin3r_rules lin3b2_rle lin3e221_loop lin3e41_tow lin3e20_zone lin3e227_upper lin3e570_row lin3xu0_state.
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
Local Opaque lin3e584_row.profile lin3e584_plan.amount lin3e570_row.rowPrice lin3e570_slots.feeAt lin3e653_start.horizonX lin3e653_start.horizonY
 tollL lin3e566_law.thirdValue lin3e554_source.initialUpper.
Theorem route_up n i : let k:=level n in 6<=k -> i+7<=k -> forall l,l<=thirdLength (rU k (S (S i))) -> routePaid (profile k i) (amount k i) l.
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
Hypothesis K : 6<=k.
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
 pose proof (route_up n i K ltac:(lia)) as Route. pose proof (lin3xw7_ready.floor52_6 k j ltac:(lia) ltac:(lia)) as Fl.
 pose proof (lin3xu0_row.row_fund k j K ltac:(lia)) as Fu. destruct (lin3xu0_row.row_plain k j K ltac:(lia)) as (V & _).
 assert (Sz:dP (rD k (S j))=Pnx P) by exact (lin3xu0_row.row_next_size k j K ltac:(lia)).
 rewrite E in Ch,Ph,Po,Dg,Fl,Fu,V,Sz|-*. set (u0:=rU k (S (S i))) in *. set (h:=thirdLength u0) in *.
 change (rD k (S (S i))) with (profile k i) in *. change (rR k (S (S i))) with (amount k i) in *. change (rD k (S (S (S i)))) with (profile k (S i)) in *. change (rR k (S (S (S i)))) with (amount k (S i)). change (rM k (S (S (S i)))) with h.
 assert (Fd:forall l,thirdDate h<=l<thirdDate h+3 -> rowFund (profile k i) (amount k i) l) by (intros l L;apply Fu;lia).
 split. { split;[exact Po|]. split;[exact Ch|]. intro Mi. destruct (lin3e645_wide.all_width k i K ltac:(lia)) as (W3 & W4). unfold lin3e581_range.childH in W3,W4.
   exact (lin3xu8_good.profile_good k i _ ltac:(clear - K;lia) ltac:(clear - W3;lia) ltac:(clear - W4;lia) Dg Mi). }
 assert (Rm:lin3xx7_slot.dateRoom k i (thirdDate h)) by (apply lin3xx7_slot.room_floor;[(clear - E J u0;lia)|replace (k-5-S (S i)) with (k-7-i) in Fl by (clear - K u0;lia);(clear - Fl Ph h u0;lia)]).
 rewrite Ph in Po,Ch|-*. 
 pose proof (lin3xy4_slot4.slot_wide k i (amount k i) (thirdDate h) K ltac:(lia) Fd (proj1 (proj2 (proj2 V))) Rm) as Slot. cbv zeta in Slot.
 split;[exact (Slot Ch)|]. split;[exact (proj2 (lin3xx7_ready.ready_room k i h K ltac:(clear - E J u0;lia) Route Fd Po))|].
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
End lin3xy4_gate.

Module lin3xy4_state.
(* The states of the rows: Old (lin3xv4_state, never Carry) or Any c Bd nx, given by what the deck needs of a row and nothing else (AnyF):
     the visit in any flexible clock, handing the runs above one visit when c = true;  one more visit at the deadline;  the walk of the next register, exit front nx (entry front);  the rear at row two;  front F1 out of a row at 3 mod 4.
   child_walk : a list of rows takes the visit that a carrying row hands up.  three_site, two_site : rows three and two in the entry's frames. *)
Import List lin3e221_loop lin3r_rules lin3e41_tow lin3e584_row lin3e584_plan lin3e550_first lin3e570_row lin3e572_step lin3e642_pay lin3e642_call
 lin3e565_seed lin3e647_price lin3e596_link lin3e437_six lin3e597_fund lin3e565_tail lin3e41_fin lin3e572_real lin3e554_source lin3e650_root
 lin3e573_guard lin3e601_four lin3e641_early lin3e572_depth lin3e650_pair lin3e653_find lin3e653_start lin3e666_tail lin3e671_return lin3e674_clock
 lin3e729_caller lin3e729_row lin3e729_ready lin3e729_inner lin3e653_site lin3e617_path lin3e766_view lin3e766_roll.
Local Notation run := lin3b2_rle.run.
Local Notation estate := lin3xv4_state.estate.
Local Notation Reg := lin3xv4_state.Reg.
Local Notation Carry := lin3xu0_state.Carry.
Local Notation front := lin3f27_link.front.
Local Notation FV := lin3f27_link.FV.
Local Notation F1 := lin3f27_link.F1.
Local Notation returnedRow := lin3e729_caller.returnedRow.
Local Notation walks := lin3e672_lean.walks.
Local Notation rootDate := lin3e671_law.rootDate.
Local Opaque profile amount lin3e695_turn.firstTest retryTest retryRow initialUpper.
Inductive xstate := Old (st:estate) | Any (c:bool) (Bd:bool->list run->list run) (nx:front->front).
(* what a visit of row j hands to the runs above: nothing, or one visit of row j+1 at its own deadline *)
Definition Child k j (c:bool) (R U:list run) : Prop := if c then walks (dP (rD k (S j))) (rowIn (rD k (S j)) (rR k (S j)) (rM k (S j))) [] R [] U else U=R.
Definition AnyF k j (c:bool) (Bd:bool->list run->list run) (nx:front->front) : Prop := let d:=rD k j in let r:=rR k j in let u:=rU k j in let m:=rM k j in let P:=dP d in
 u<m /\ 13<=u /\
 (forall A R U z c0,lin3e666_tail.flexible P A -> lin3e674_clock.walkingVisits P (rowIn d r) m A -> Child k j c R U -> A R u z c0 -> returnedRow d r u z [] ->
   exists dst,c0 -[tm]->* dst /\ A (Bd false U) m [] dst) /\
 (forall T,walks P (rowIn d r m) [] (Bd false T) [] (Bd true T)) /\
 (forall b fr lo hi,(b=true -> lin3xu0_state.raisedOK k j /\ fr<>FV) -> Z.to_nat (10+Z.of_nat j-536870912)+(lin3e20_zone.Pnx P+39)<=lo -> hi+lin3f27_link.rowGrow d r u (lin3xu0_state.lim k j b)+4<=lin3e714_train.limit P ->
   lin3xv4_link.walkB (10+Z.of_nat j)%Z P (fr,3) (nx fr,3) lo hi (lin3f27_link.rowGrow d r u (lin3xu0_state.lim k j b)) 1 (Bd b)) /\
 (c=true -> lin3xu0_state.raisedOK k (S j) /\ forall f,nx f<>FV) /\
 (j=0 -> forall T,lin3e716_fields.secondRear k (rootDate k) (Bd false T)) /\
 (u mod 4=3 -> forall f,f<>F1 -> nx f=F1).
Definition xFact k j (st:xstate) : Prop := match st with Old s => lin3xv4_state.eFact k j s /\ s<>Reg Carry | Any c Bd nx => AnyF k j c Bd nx end.
End lin3xy4_state.
