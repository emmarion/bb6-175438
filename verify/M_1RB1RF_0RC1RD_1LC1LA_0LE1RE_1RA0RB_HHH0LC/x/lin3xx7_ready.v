(* lin3xx7_ready (stage lin3xx7): A ROW FOUR OR HIGHER AT A DATE 0 MOD 4 HANDS ONE MORE VISIT TO THE ROW ABOVE IT.  Level k and row i variables.
   ready_room : the row's calls up to h = thirdLength u are ready and the gap handed up is not negative (lin3e768_prior.extend_ready from routes).
   sent_up    : what is handed up is the input of the row above at its own deadline: rowIn (profile k (S i)) (amount k (S i)) h. *)
From L3 Require lin3e41_tow lin3e42_fast lin3e565_seed lin3e565_tail lin3e566_core lin3e566_weight lin3e566_stream lin3e570_block lin3e570_ready lin3e570_row lin3e570_slots lin3e572_step lin3e573_order
 lin3e583_block lin3e584_plan lin3e584_row lin3e648_wide lin3e768_prior lin3e230_cost lin3e288_class lin3e288_reserve lin3e525_tick lin3e549_fee.
From Coq Require Import List Arith Lia NArith ZArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e41_tow lin3e570_row lin3e584_row lin3e584_plan lin3e565_seed.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e570_row.rowPrice lin3e566_stream.rowGap lin3e570_slots.sentAt lin3e570_slots.feeAt.
Lemma amount_next k i : amount k (S i)=lin3e572_step.nextBase (profile k i) (amount k i). Proof. reflexivity. Qed.
Lemma input_next d f r h : lin3e572_step.nextRow d f -> lin3e570_ready.childClock d r h=rowIn f (lin3e572_step.nextBase d r) h.
Proof. intros (_ & L & C). unfold rowIn,lin3e570_ready.childClock,lin3e566_weight.childTerm,lin3e572_step.nextBase. rewrite L,C. reflexivity. Qed.
Local Opaque profile amount.
(* the two lemmas of lin3yb1_bare (Section Extend), stated for any row *)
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
Hypothesis K : 7<=k.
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
