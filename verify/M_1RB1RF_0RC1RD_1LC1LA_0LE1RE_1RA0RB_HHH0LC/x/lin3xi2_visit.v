From BusyCoq Require BB62 TM.
From L3 Require lin3e221_loop lin3e305_room lin3e672_lean lin3e766_base lin3e41_fin lin3e566_weight lin3e597_fund lin3e597_cut lin3e318_three lin3e644_floor lin3e771_paid lin3e771_scale lin3e514_deficit lin3e227_upper lin3e229_hit lin3e257_budget lin3e271_full lin3e288_class lin3e34_tr lin3e38_lvl lin3e40_w4 lin3e41_tow lin3e42_fast lin3e437_six lin3e534_size lin3e548_cut lin3e550_first lin3e554_source lin3e562_history lin3e563_land lin3e564_request lin3e565_seed lin3e565_tail lin3e566_law lin3e566_stream lin3e570_block lin3e570_ready lin3e570_row lin3e570_slots lin3e572_depth lin3e572_real lin3e572_step lin3e577_block lin3e577_embed lin3e566_core lin3e230_cost lin3e288_reserve lin3e573_order lin3e582_route lin3e596_child lin3e596_link lin3e597_cut lin3e647_price lin3e650_second lin3e653_start lin3e668_law lin3e695_low lin3e695_turn lin3e729_caller lin3e729_inner lin3e729_ready lin3e729_row lin3e766_roll lin3e766_view lin3e767_fund lin3e767_resume lin3e768_pass lin3e768_prior lin3e769_ready lin3e771_resume lin3e771_retry lin3e772_clock lin3e772_index lin3e774_inside lin3e774_resume lin3e786_clock lin3e786_ready lin3e786_rear lin3e786_switch lin3e786_test lin3x71_child lin3x93_return lin3x93_route lin3r_rules lin3e716_iter lin3e659_bound lin3e678_scale lin3e525_tick.
From Coq Require Import List Arith Lia ZArith NArith.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3e34_tr lin3e41_tow lin3e227_upper lin3e570_row.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e659_bound.wideMarker lin3e573_order.valueAt lin3e678_scale.dropScale tollL.
From L3 Require Import lin3e566_core lin3e27_geo lin3e38_lvl lin3e20_zone lin3e39_inst lin3e566_stream lin3e221_loop lin3e437_six lin3e548_cut lin3e554_source lin3e668_law lin3e653_start.
Local Open Scope nat_scope.
Local Opaque horizonX finalCall lin3e716_iter.rearAfter.
From L3 Require Import lin3e729_inner lin3e565_seed lin3e565_tail lin3e767_fund lin3e774_inside lin3e570_block lin3e570_slots lin3e42_fast lin3e786_clock lin3e786_ready.
Local Open Scope nat_scope.
Local Opaque initialUpper rowPrice trainPrice.
(* lin3xi2_visit: ROW TWO, TOLL MISSED AT A DATE x = thirdDate h + 3 (0 mod 4).  Level a variable.
   The visit passes the row (fee slot woken, word slot left) and is one more ordinary visit of ROW THREE, at row three's date h = thirdLength x.
   The tape law itself is lin3e774_pass.train_parent / lin3e774_resume.train_pair (any row); here are its numbers for row two and row three's extra visit. *)
Local Notation d2 k := (secondD k).
Local Notation r2 k := (initialUpper k).
(* lin3xi2_visit: ROW TWO, TOLL MISSED AT A DATE x = thirdDate h + 3 (0 mod 4).  Level a variable.
   The visit passes the row (fee slot woken, word slot left) and is one more ordinary visit of ROW THREE, at row three's date h = thirdLength x.
   The tape law itself is lin3e774_pass.train_parent / lin3e774_resume.train_pair (any row); here are its numbers for row two and row three's extra visit. *)
Local Notation dTwo k := (secondD k).
Local Notation rTwo k := (initialUpper k).
Local Notation dThree k := (lin3e572_depth.desc (lin3e572_real.thirdData k 0)).
Local Notation rThree k := (lin3e572_depth.base (lin3e572_real.thirdData k 0)).
Lemma child_at k u p : 7<=k -> u mod 4=1 ->
 let Y:=lin3e229_hit.hitY (lin3e514_deficit.upstairs k) (lin3e562_history.lastAt k (S u)) (lin3e562_history.lastAt k (S (S u))) p in
 (0<=Y)%Z -> (8*Y+8<=23*4^Z.of_nat (lin3e534_size.extent k))%Z -> lin3e582_route.childReady (lin3e534_size.extent k) Y.
Proof.
 intros K U. cbv zeta. destruct (lin3e563_land.asking_ages k u U) as (J & A & C). rewrite A,C. intros N0 Y1.
 destruct (lin3e596_child.regular_child k _ _ p ltac:(lia) J N0) as (w & Wn).
 exact (lin3x71_child.root_room _ w w 0 _ N0 Y1 Wn).
Qed.
Lemma second_cap k : 7<=k -> (kapLv (dlam (secondD k)) (dkap (secondD k)) (dP (secondD k))<=lamNext (dlam (secondD k))*4^Z.of_nat (Pnx (dP (secondD k))))%Z.
Proof.
 intros K. pose proof (lin3e644_floor.kappa_limit k (S 1) ltac:(lia)) as F.
 unfold lin3e305_room.row_scale in F. rewrite (lin3e41_fin.kapT_S k 1),(lin3e41_fin.lamT_S 1),(lin3e41_fin.PL_S k (S 1)) in F.
 cbv beta iota zeta delta [secondD lin3e41_fin.d3K dlam dkap dP]. exact F.
Qed.
Section Two.
Variables (k h:nat).
Hypothesis K : 7<=k.
Let x := horizonX k.
Let d := dTwo k.
Let r := rTwo k.
Let t := thirdDate h.
Hypothesis Ph : x=t+3.
Hypothesis Cap : (4*rowPrice d r x+2<=23*4^Z.of_nat (dP d))%Z.
Lemma X : lin3e550_first.firstPrice k x. Proof. exact (computed_second k K). Qed.
Lemma hx : thirdLength x=h.
Proof. rewrite Ph. unfold t,thirdDate,thirdLength. symmetry. apply (Nat.div_unique _ _ _ 3);lia. Qed.
Lemma t_mod : t mod 4=1. Proof. unfold t,thirdDate. symmetry. apply (Nat.mod_unique _ _ (2+h));lia. Qed.
Lemma t_local : t=localDate (S h). Proof. exact (lin3e768_prior.date_three h). Qed.
Lemma sizeR : RegA (dP d). Proof. exact (regA_PL k 2 ltac:(lia)). Qed.
Lemma lvD : LvD d. Proof. exact (proj1 (proj1 (lin3e650_second.second_loss k x K X))). Qed.
Lemma fundX i : i<x -> rowFund d r i. Proof. intro I. exact (lin3e596_link.regular_paid3 k x i ltac:(lia) X I). Qed.
Lemma over : (dM d<rowPrice d r x)%Z.
Proof. destruct (proj1 (lin3e650_second.second_loss k x K X)) as (_ & _ & _ & _ & F). exact F. Qed.
Local Transparent rowPrice.
Lemma price_age u : rowPrice d r u=lin3e562_history.lastAt k u.
Proof. unfold rowPrice,lin3e562_history.lastAt,lin3e554_guard.upperValue,d,r. rewrite lin3e566_law.scale3_here,lin3e566_law.offset3_here. reflexivity. Qed.
Local Opaque rowPrice.
Theorem slot_two : lin3x93_return.route23 (dP d) (rowPrice d r x) (feeAt d r t).
Proof.
 pose proof sizeR as Rg. pose proof lvD as D. pose proof (lin3e288_class.max_width d D) as W.
 destruct (price_bounds _ _ _ (fundX (S t) ltac:(lia))) as [B0 B1]. destruct (price_bounds _ _ _ (fundX (S (S t)) ltac:(lia))) as [C0 C1].
 pose proof over as Ov. pose proof (Z.pow_nonneg 4 (Z.of_nat (dP d)) ltac:(lia)) as Q.
 assert (Q8:(8<=4^Z.of_nat (dP d))%Z).
 { change 8%Z with (2*4^1)%Z. pose proof (proj1 (proj1 Rg)) as L. apply (Z.le_trans _ (4^2)%Z);[discriminate|apply Z.pow_le_mono_r;lia]. }
 assert (B2:(4*rowPrice d r (S t)<=4^Z.of_nat (dP d))%Z) by (clear - B1 W;lia).
 assert (C2:(4*rowPrice d r (S (S t))<=4^Z.of_nat (dP d))%Z) by (clear - C1 W;lia).
 assert (O2:(rowPrice d r (S t)<=rowPrice d r x)%Z) by (clear - B1 Ov;lia).
 destruct (lin3x93_route.hit_band23 (dP d) (rowPrice d r (S t)) (rowPrice d r (S (S t))) (rowPrice d r x) (proj1 Rg) B0 B2 C0 C2 O2) as (Y0 & Y1).
 { clear - Cap Q Q8. revert Cap Q Q8. generalize (rowPrice d r x) (4^Z.of_nat (dP d))%Z. intros p A. intros. nia. }
 unfold lin3x93_return.route23,feeAt. cbv zeta. rewrite (lin3e271_full.train_price d _ _ D B0 C0),(lin3e229_hit.hit_closed _ _ _ _ (proj1 Rg)).
 split;[exact Y0|]. split;[exact Y1|].
 assert (N0:(0<=lin3e229_hit.hitY (dP d) (rowPrice d r (S t)) (rowPrice d r (S (S t))) (rowPrice d r x))%Z) by (clear - Y0;lia).
 revert N0 Y1. rewrite !price_age. intros N0 Y1. exact (child_at k t _ K t_mod N0 Y1).
Qed.
Lemma second_wide l : l<=h -> lin3e577_block.widePaid d r l.
Proof.
 intro I. destruct (lin3e577_embed.include_link _ _ _ (lin3e596_link.regular_link k x (lin3e564_request.riseHeight k+3) ltac:(lia) X (le_n _)))
   as (_ & _ & _ & _ & _ & _ & _ & _ & Pay & _).
 exact (Pay l ltac:(change (l<=thirdLength x);rewrite hx;exact I)).
Qed.
Lemma pos_x : (0<=rowPrice d r x)%Z.
Proof.
 pose proof over as O. destruct (price_bounds _ _ _ (fundX 0 ltac:(rewrite Ph;unfold t,thirdDate;lia))) as [A B].
 exact (Z.le_trans _ _ _ (Z.le_trans _ _ _ A B) (Z.lt_le_incl _ _ O)).
Qed.
Lemma ready_room : (forall i,i<=h -> lin3e566_stream.rowReady d r i) /\ (0<=lin3e230_cost.thirdGap (dP d) (savedAt d r t (rowGap d r h)))%Z.
Proof.
 assert (F:lin3e768_prior.threePaid d r h) by (intros i I;apply fundX;rewrite <-t_local in I;lia).
 destruct (lin3e768_prior.extend_ready d r h sizeR (second_wide h (le_n _)) F ltac:(rewrite <-t_local,<-Ph;exact pos_x)) as [A B].
 rewrite <-t_local in B. split;[|exact B].
 intros i I. destruct (Nat.eq_dec i h) as [->|N];[exact A|].
 exact (lin3e577_block.wide_ready d r i sizeR (second_wide i I) (second_wide (S i) ltac:(lia))).
Qed.
Local Opaque rowGap feeAt.
(* what the visit hands to row three is row three's own regular input at the date h *)
Lemma sent_three : lin3e525_tick.further (dP d) (rowPrice d r x) (feeAt d r t) (savedAt d r t (rowGap d r h))=rowIn (dThree k) (rThree k) h.
Proof.
 pose proof (proj1 ready_room) as Rd. rewrite Ph.
 fold (sentAt d r t (rowGap d r h)).
 rewrite t_local,sent_gap by exact (proj1 (proj2 (proj1 (Rd h (le_n _))))).
 fold (lin3e566_stream.rowSend d r h).
 rewrite (lin3e566_weight.stream_law d r h Rd).
 destruct (lin3e596_link.regular_link k x (lin3e564_request.riseHeight k+3) ltac:(lia) X (le_n _)) as (Next & _).
 change (lin3e572_step.nextRow d (lin3e41_fin.d4K k 0 0 0)) in Next. destruct Next as (_ & B & C).
 unfold rowIn,lin3e566_weight.childTerm.
 change (lin3e572_depth.desc (lin3e572_real.thirdData k 0)) with (lin3e41_fin.d4K k 0 0 0). rewrite B,C.
 assert (E0:rThree k=lin3e572_step.nextBase d r) by reflexivity. rewrite E0. reflexivity.
Qed.
Hypothesis Early : horizonY k<h.
Lemma Y3 : lin3e597_cut.thirdLimit k x (horizonY k). Proof. exact (lin3e653_start.computed_third k K). Qed.
(* row three's one more ordinary visit, at its date h *)
Theorem three_more A :
 lin3e672_lean.walks (Pnx (dP d)) (lin3e525_tick.further (dP d) (rowPrice d r x) (feeAt d r t) (savedAt d r t (rowGap d r h))) []
   (lin3e766_view.retryRow (dThree k) (rThree k) (horizonY k) h A) [] (lin3e766_view.retryRow (dThree k) (rThree k) (horizonY k) (S h) A).
Proof.
 rewrite sent_three. pose proof (proj1 (proj2 (lin3e550_first.second_before_root k x ltac:(lia) X))) as B.
 destruct (lin3e596_link.regular_link k x (lin3e564_request.riseHeight k+3) ltac:(lia) X (le_n _)) as (Next & _).
 change (lin3e572_step.nextRow d (dThree k)) in Next.
 assert (H8:8<=h) by (rewrite Ph in B;unfold t,thirdDate in B;lia).
 assert (OK:lin3e729_row.readyRow (dThree k) (rThree k) 2 (horizonY k) (S h)).
 { intros _. refine (_ : _). 
   assert (Z0:lin3e729_row.readyRow (lin3e41_fin.d4K k 0 0 0) (lin3e566_law.thirdValue k 0) 2 (horizonY k) (thirdLength x)) by exact (lin3e729_ready.ready_third k x (horizonY k) K X Y3).
   assert (Er:rThree k=lin3e566_law.thirdValue k 0).
   { change (lin3e572_step.nextBase (secondD k) (initialUpper k)=lin3e566_law.thirdValue k 0). exact (lin3e597_fund.start_regular k x ltac:(lia) X). }
   rewrite Er. apply Z0. rewrite hx. exact Early. }
 assert (Stop:lin3e647_price.priceStop (dThree k) (rThree k) h (horizonY k)).
 { pose proof (lin3e653_find.limit_spec (dThree k) (rThree k) h) as S0.
   assert (E:horizonY k=lin3e653_find.limitAt (dThree k) (rThree k) h).
   { unfold horizonY. fold x. rewrite hx. f_equal. symmetry. change (lin3e572_step.nextBase (secondD k) (initialUpper k)=lin3e566_law.thirdValue k 0). exact (lin3e597_fund.start_regular k x ltac:(lia) X). }
   rewrite E. exact S0. }
 assert (Rap:lin3e318_three.rapid d) by exact (proj1 (proj2 (proj2 (proj2 (second_ready k x x K X (le_n _)) ltac:(lia))))).
 assert (Pay:(tollL (dP (dThree k))<=rowPrice (dThree k) (rThree k) h)%Z).
 { refine (lin3e771_paid.paid_next d r h _ _ Rap (proj1 ready_room h (le_n _)) _ Next _ H8 _).
   - rewrite <-t_local,<-Ph. exact (lin3e771_scale.first_floor (PL k 2) _ (regPL k 2 ltac:(lia)) over).
   - exact (second_cap k K).
   - rewrite <-t_local. rewrite <-sent_three. unfold sentAt. rewrite <-Ph. reflexivity. }
 rewrite <-(proj1 Next).
 pose proof (lin3e771_retry.extend_stop _ _ _ _ (proj1 (proj2 (proj2 (OK ltac:(lia))))) Stop Pay) as More.
 exact (lin3e771_retry.retry_more _ _ 2 _ _ A More OK (Nat.lt_le_incl _ _ Early) Pay).
Qed.
End Two.
(* THE ARRIVAL: row two unpaid at 0 mod 4 below 5.75 X; row three has made one more visit; row two's slot is the bare gap *)
Definition extraTwo k m A :=
 let d:=secondD k in let r:=initialUpper k in let x:=horizonX k in let h:=thirdLength x in
 lin3e771_resume.afterExtra d r x m (feeAt d r (thirdDate h)) (lin3e766_view.retryRow (dThree k) (rThree k) (horizonY k) (S h) A).
Theorem two_arrival n C A c :
 let k:=level n in let d:=secondD k in let r:=initialUpper k in let m:=finalCall C in let x:=horizonX k in let h:=thirdLength x in
 7<=k -> firstOver k C -> x=thirdDate h+3 -> (4*rowPrice d r x+2<=23*4^Z.of_nat (dP d))%Z ->
 trainPrice d (rowPrice d r x) -> (rowPrice d r x<tollL (dP d))%Z -> horizonY k<h ->
 beforeTwo n (lin3e766_view.retryRow (dThree k) (rThree k) (horizonY k) h A) c ->
 (exists dst,c -[tm]->+ dst /\ arrived n C (extraTwo k (S m) A) dst) /\
 lin3e716_fields.secondRear k C (extraTwo k (S m) A).
Proof.
 intros k d r m x h K F Ph Cap Band Cheap Early (z & Start & Row).
 pose proof (proj1 (final_bounds k C K F)) as J. fold m x in J.
 split;[|exact (lin3e786_rear.low_rear k C _ K F Cheap)].
 pose proof (computed_second k K) as X0. fold x in X0.
 destruct (second_ready k x m K X0 J) as [Stop Ready].
 assert (Begin:endClock n C c (lin3e766_view.retryRow (dThree k) (rThree k) (horizonY k) h A) x z c).
 { unfold endClock. fold m. rewrite (proj2 (Nat.leb_le _ _) J). split;[apply evstep_refl|exact Start]. }
 destruct Row as (Pres & View & Tail). fold k d r x in View. rewrite (lin3e768_prior.phase_three d r x Ph) in View. fold h in View.
 destruct (lin3e774_resume.train_pair _ d r 1 x (S m) z _ c _ _ _ _ (end_flexible _ _ _) (end_walking _ _ _ K F)
   ltac:(lia) Ready (conj (over k K) Cheap) Band (proj2 (proj2 (slot_two k h K Ph Cap))) (proj2 (ready_room k h K Ph)) Tail
   (three_more k h K Ph Early A) Begin Pres View) as (dst & _ & Out).
 unfold endClock in Out. fold m in Out.
 rewrite (proj2 (Nat.leb_gt (S m) m) ltac:(lia)) in Out. exists dst. exact Out.
Qed.
