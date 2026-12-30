(* 16 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import d0_to_e18_cycle d25_to_s5_absorb e0_to_e0_fastphi e112_to_e216_room e121_to_e202_path e136_to_e608_balance e137_to_e293_walk
 e197_to_e356_size e206_to_e482_bill e206_to_e618_low e210_to_e690_price e21_to_e196_balance e221_to_e308_gate e225_to_e226_exit e227_to_e373_lift e237_to_xx0_contact
 e270_to_e615_leaf e27_to_e38_up e306_to_e534_residue e311_to_e525_entry e33_to_e509_amount e360_to_e496_extra e37_to_e127_toti
 e38_to_e239_charge e38_to_e38_fin e39_to_e311_floor e39_to_w48_pow e40_to_e273_merge e488_to_e607_rise e494_to_h10_route e495_to_e498_short e508_to_e510_size
 e53_to_e231_rear e540_to_e559_prefix e558_to_e583_call e595_to_e595_mass e595_to_e595_range h17_to_x17_mark e83_to_e105_model e89_to_e493_accept e89_to_e701_range e93_to_e191_boundary e9_to_e16_pi.
From L3 Require lin3h14_open.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3h18_cycle.
Import lin3h52_root lin3e34_tr.
(* The root is reset every four turns. Its clock and the budget for
   the next visit follow from the date, independently of the tail. *)
Import lin3e223_place lin3e255_tick lin3e259_index lin3e525_tick lin3e558_action lin3h15_base lin3h15_e504_hist lin3h15_e504_class
 lin3h15_e505_clock lin3h15_e505_step lin3h15_e505_pay lin3h16_e507_seq lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate.
Local Open Scope nat_scope.
Local Opaque exitPay due.
Lemma amt_call b ka u : @amtD b ka (2*S u+2)=@lin3h22_values.amountAt b ka u.
Proof.
 unfold amtD,lin3h22_values.amountAt.
 replace (2*S u+2-2) with (2*u+2) by lia. reflexivity.
Qed.
Lemma even_more D k : D mod 2=0 -> (D+2*k) mod 2=0.
Proof. intro E. rewrite Nat.mul_comm,Nat.mod_add by lia. exact E. Qed.
Lemma even_date u : (2*S u+2) mod 2=0.
Proof. symmetry. apply (Nat.mod_unique _ _ (S (S u)));lia. Qed.
Lemma start_clock D G : D mod 2=0 -> ordinary (2*D) (startRow D G).
Proof.
 intro E. split.
 - change (0=(2*D) mod 4). pose proof (Nat.div_mod D 2 ltac:(lia)). apply (Nat.mod_unique _ _ (D/2));lia.
 - change (D=markerAt 2 (2*D)). unfold markerAt. apply (Nat.div_unique _ _ _ 1);lia.
Qed.
Section Line.
Context {LINE_ : Line}.
Lemma last_clock ka D G : D mod 2=0 -> ordinary (2*D+3) (lastRow ka D G).
Proof.
 intro E. rewrite (@lin3h16_e512_turn.last_shape LINE_). split.
 - change (3=(2*D+3) mod 4). pose proof (Nat.div_mod D 2 ltac:(lia)). apply (Nat.mod_unique _ _ (D/2));lia.
 - change (S (S D)=markerAt 2 (2*D+3)). unfold markerAt. apply (Nat.div_unique _ _ _ 0);lia.
Qed.
Lemma call_price ka D : 4<=ka ->
 lastPaid (upperP ka) (due ka (2*D+3)) (writes ka (2*D+3) (S (S D)))=exitPay ka (2*D+3) (S (S D)).
Proof. intro K. exact (@lin3h15_e505_pay.last_out LINE_ ka (2*D+3) (S (S D)) ltac:(lia) ltac:(lia)). Qed.
Lemma after_call ka D : 4<=ka ->
 afterCarry (upperP ka) (due ka (2*D+3)) (writes ka (2*D+3) (S (S D))) (fee ka D)=
 frame ka (2*(D+2)) (startRow (D+2) (refund ka D)).
Proof.
 intro K. unfold afterCarry. rewrite call_price,(@lin3h15_e504_update.drop_row LINE_) by lia.
 replace (S (2*D+3)) with (2*(D+2)) by lia.
 replace (S (S D)) with (D+2) at 1 by lia. reflexivity.
Qed.
(* The loaded prefix and every later root call carry their result
   through the same row. Only the opening gap changes. *)
Lemma call_row ka D G z :
 let P:=upperP ka in let r:=due ka (2*D+3) in
 4<=ka -> D mod 2=0 -> rootLimit ka (2*D+3) -> lin3e288_reserve.rich P G ->
 carries P r (line ka (2*D+3) (lastRow ka D G) z)
   (further P (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D G)) z (restart ka D).
Proof.
 intros P r K E T U.
 destruct (@lin3h18_call.request_scan LINE_ ka D G K T (last_clock ka D _ E)) as [Scan Eq].
 destruct (@lin3h18_call.root_prices LINE_ ka D K T) as ([A _] & [_ B] & Route).
 destruct (@lin3h17_e557_band.at_four LINE_ ka D K T) as (_ & [L _] & _ & [C _] & _).
 unfold restart,line,P,r. rewrite (@lin3h16_e512_turn.last_shape LINE_),<-after_call,<-Eq by exact K.
 apply (carry_row (root ka) _ _ _ _ z Scan).
 - exact (lin3e557_hit.cost_floor _ _ _ (root_ok ka ltac:(lia)) L C).
 - change (lin3e41_tow.dP (root ka)) with (upperP ka). rewrite Eq. exact Route.
 - rewrite (@lin3h17_e515_fund.far_save LINE_).
   exact (lin3e288_reserve.rich_gap _ _ _ _ (lin3e42_fast.regA_PL ka 1 ltac:(lia)) U A B).
Qed.
Lemma call_data ka D z :
 4<=ka -> D mod 2=0 -> rootLimit ka (2*D+3) ->
 carries (upperP ka) (due ka (2*D+3)) (rowD ka D z) (amtD ka D) z (restart ka D).
Proof.
 intros K E H. apply (call_row ka D _ z K E H).
 apply (@lin3h18_call.refund_rich4 LINE_ ka (D-2) K).
 exact (@lin3h17_e546_cut.prior_limit LINE_ ka (2*(D-2)+3) (2*D+3) ltac:(lia) ltac:(lia) H).
Qed.
End Line.
Import lin3e38_fin lin3e223_place lin3e512_turn lin3e20_zone lin3e34_tr lin3e227_room lin3e288_class lin3e288_reserve
 lin3e255_tick lin3e42_fast lin3e525_tick lin3h15_base lin3h15_e505_step lin3h16_e512_turn lin3h17_e512_turn.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Lemma start_funds ka d G : 3<=ka -> rich (upperP ka) G -> fundsAt ka (2*d) (startRow d G).
Proof.
 intros K R. change (B0of (upperP ka) (M2K ka)<=Z.of_N G)%Z.
 apply large_B0.
 - exact (regA_PL ka 1 ltac:(lia)).
 - exact (max_width _ (root_ok ka ltac:(lia))).
 - unfold rich in R. lia.
Qed.
End Line.
End lin3h18_cycle.

Module lin3x03_quiet.
Import lin3e257_budget lin3e544_head lin3h15_e504_class lin3e223_place lin3e512_turn lin3e505_clock lin3h15_base lin3h15_e504_hist
 lin3h15_e505_step lin3h15_e525_depth lin3h16_e512_turn lin3h17_e512_turn lin3e20_zone lin3e34_tr lin3e525_tick lin3e259_index lin3h15_e505_clock
 lin3h17_e515_fund lin3h17_e546_gate lin3h17_e557_band lin3h18_cycle lin3e570_quiet lin3e257_forget lin3e255_tick lin3e257_measured
 lin3e41_tow lin3h15_e504_update lin3h15_e505_pay lin3h15_e525_plan.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque due.
Section Line.
Context {LINE_ : Line}.
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation amount_at := (@lin3h15_e525_plan.amount_at LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Definition quietRow ka Q v t := changes (lowD ka 3) (due ka) Q t v.
Lemma quiet_root ka Q q v z :
 4<=ka -> (forall i,i<Q+q -> rootLimit ka i) -> ordinary Q v -> fundsAt ka Q v ->
 phaseR v+q<=3 ->
 let w:=quietRow ka Q v q in
 bills ka Q q (line ka Q v z) (line ka (Q+q) w z) /\
 ordinary (Q+q) w /\ fundsAt ka (Q+q) w.
Proof.
 intro K. revert Q v. induction q as [|q IH];intros Q v H O B Ph.
 - cbn [quietRow changes]. rewrite Nat.add_0_r. exact (conj eq_refl (conj O B)).
 - assert (Step: goesUp (upperP ka) (due ka Q) (line ka Q v z) (line ka (S Q) (advance ka Q v) z) /\
      fundsAt ka (S Q) (advance ka Q v)).
   { pose proof (proj1 (limit_iff _ _ K) (H Q ltac:(lia))) as A.
     rewrite <-(proj2 O) in A. pose proof (old_enough Q v O) as M.
     destruct v as [[[m G] a] b]. change (m<=Q) in M.
     destruct (all_dates _ _ _ _ _ _ K A O) as [L F].
     assert (U:4<=upperP ka) by (unfold upperP,Pnx;lia).
     exact (quiet_step (lowD ka 3) (due ka Q) (writes ka Q m) (writes ka (S Q)) m G a b z
       ltac:(lia) (conj (root_ok ka ltac:(lia)) (conj U L)) B F
       (@last_out LINE_ ka Q m K M) (@rewrite_row LINE_ ka Q m _ K M) (@drop_row LINE_ ka Q m _ K M)). }
   destruct Step as [R F]. replace (Q+S q) with (S Q+q) in H |- * by lia.
   pose proof (phase_inc (lowD ka 3) (due ka Q) v ltac:(lia)) as I. fold (advance ka Q v) in I.
   destruct (IH _ _ H (next_ordinary ka Q v O) F ltac:(lia)) as [L Y].
   split;[|exact Y]. exists (line ka (S Q) (advance ka Q v) z). rewrite amount_at in R. exact (conj R L).
Qed.
Lemma quiet_three ka d G : quietRow ka (2*d) (startRow d G) 3=lastRow ka d G.
Proof.
 unfold lastRow. cbn [quietRow changes].
 replace (S (S (2*d))) with (2*d+2) by lia. replace (S (2*d)) with (2*d+1) by lia. reflexivity.
Qed.
Theorem quiet_bill ka D (z':list lev) t :
 4<=ka -> D mod 2=0 -> t<=3 -> (forall Q,Q<2*(D+2)+t -> rootLimit ka Q) ->
 let Q:=2*(D+2)+t in let v0:=startRow (D+2) (refund ka D) in let v:=quietRow ka (2*(D+2)) v0 t in
 bills ka (2*(D+2)) t (line ka (2*(D+2)) v0 z') (line ka Q v z') /\
 ordinary Q v /\ fundsAt ka Q v.
Proof.
 intros K E T3 Hl. cbv zeta.
 assert (H3:rootLimit ka (2*D+3)) by (apply Hl;lia).
 pose proof (@lin3h18_call.refund_rich4 LINE_ ka D K H3) as R.
 pose proof (start_clock (D+2) (refund ka D) (even_more D 1 E)) as O1.
 pose proof (@lin3h18_cycle.start_funds LINE_ ka (D+2) _ ltac:(lia) R) as B1.
 exact (quiet_root ka (2*(D+2)) t _ z' K Hl O1 B1 T3).
Qed.
(* The slot of the root row at date 4m+12+t0, t0 <= 3: the row restarted by the last call, t0 quiet visits later. *)
Definition cutRow (n m t0:nat) : lin3e257_budget.fields :=
 quietRow (lin3e221_loop.level n) (2*((2*m+4)+2)) (startRow ((2*m+4)+2) (@lin3h17_e512_turn.refund LINE_ (lin3e221_loop.level n) (2*m+4))) t0.
End Line.
End lin3x03_quiet.

Module lin3h20_cycle.
Import lin3h15_base lin3h15_e505_step lin3h15_e525_depth lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_gate lin3x03_quiet.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Lemma start_three ka D z :
 let d:=D+2 in let G:=@lin3h17_e512_turn.refund LINE_ ka D in
 4<=ka -> D mod 2=0 -> rootLimit ka (2*d+3) ->
 bills ka (2*d) 3 (line ka (2*d) (startRow d G) z) (line ka (2*d+3) (lastRow ka d G) z).
Proof.
 intros d G K E H.
 destruct (@quiet_bill LINE_ ka D z 3 ltac:(lia) E (le_n _)
    (fun Q B=>@lin3h17_e546_cut.prior_limit LINE_ ka Q (2*d+3) ltac:(lia) (Nat.lt_le_incl _ _ B) H)) as [A _].
 rewrite quiet_three in A. exact A.
Qed.

Import lin3e20_zone lin3e223_place lin3e255_tick lin3e525_tick lin3e582_flow lin3e583_pass lin3e540_start
 lin3h15_e504_hist lin3h18_cycle lin3h52_root.
Variable fees : charges.
(* A call returns through its own row. Three quiet visits bring the
   same tail to the next call. This accounts for four visits per
   child step, with either choice of prices and either root line. *)
Theorem root_turn ka D a p z b e w :
 4<=ka -> D mod 2=0 -> rootLimit ka (2*(D+2)+3) ->
 rowStep fees (Pnx (upperP ka)) (amtD ka D) a p z b e w ->
 rowPlan fees (upperP ka) (due ka) (2*D+3) 4 a p (rowD ka D z) b e (rowD ka (D+2) w).
Proof.
 intros K E H R.
 pose proof (@lin3h17_e546_cut.prior_limit LINE_ ka (2*D+3) (2*(D+2)+3) ltac:(lia) ltac:(lia) H) as H3.
 exists b,e,(restart ka D w). split.
 - exact (transfer_route (@call_data LINE_ ka D z K E H3) R).
 - replace (S (2*D+3)) with (2*(D+2)) by lia. unfold rowD. rewrite Nat.add_sub.
   exact (bills_plan LINE_ fees ka _ 3 _ _ (start_three ka D w K E H) b e).
Qed.

End Line.
End lin3h20_cycle.

Module lin3h17_base.
Import lin3e223_place lin3e230_fire lin3e93_sweep lin3e20_zone lin3e508_dist.
Local Open Scope Z_scope.
Definition loadedW ka v :=
 256*p4 (third ka)<=Z.of_nat v /\
 2*(2+3072*(p4 (upperP ka)*p4 (upperP ka)))<=Z.of_nat v.
Lemma loaded_at ka h v : (third ka+4<=h)%nat -> p4 h<=Z.of_nat v -> loadedW ka v.
Proof.
 intros D L. pose proof (quad_le _ _ D) as B. rewrite quad_plus in B. change (p4 4) with 256 in B.
 assert (H:(upperP ka+upperP ka+7<=third ka)%nat) by (unfold third,Pnx;lia).
 pose proof (quad_le _ _ H) as X. rewrite !quad_plus in X. change (p4 7) with 16384 in X.
 pose proof (quad_pos (third ka)). split;lia.
Qed.
End lin3h17_base.

Module lin3h17_e595_birth.
Import lin3e288_reserve lin3e42_fast lin3e525_tick lin3e288_class lin3e255_tick lin3e38_fin lin3e223_place lin3e299_loose lin3e20_zone lin3e512_turn
 lin3e508_dist lin3e230_fire lin3e391_range lin3e297_interval lin3e38_sz lin3e93_sweep lin3h15_base lin3h15_e505_pay lin3h15_e525_plan lin3h16_e507_seq
 lin3h16_e512_range lin3h16_e512_turn lin3h16_e513_gap lin3h17_base lin3h17_e546_gate lin3h17_e512_turn lin3h17_e513_gap lin3h17_e514_place lin3h17_e515_fund
 lin3h17_e557_band lin3h18_cycle lin3h52_root lin3h15_e504_hist lin3h15_e505_step lin3e41_tow.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation lock_value := (@lin3h16_e513_gap.lock_value LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_lands := (@lin3h17_e595_range.regular_lands LINE_).
Local Opaque upperP.
Lemma priced_gaps ka d v :
 (4<=ka)%nat -> rootLimit ka (2*d+3) -> loadedW ka v ->
 120*p4 (third ka)<=rest ka d v.
Proof.
 intros K H (A & B).
 destruct (@lin3h18_call.root_prices LINE_ ka d K H) as ([C _] & [_ D] & Y & W & _).
 pose proof (bill_interval (upperP ka) (payout ka d) (fee ka d)
    (regA_PL ka 1 ltac:(lia)) Y W) as I.
 change (0<=cost ka d<=8*p4 (third ka)) in I.
 assert (X:Z.of_nat v<=2*saved ka d v).
 { unfold saved. rewrite lock_value.
   exact (lower_at (upperP ka) v (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)) (regA_PL ka 1 ltac:(lia)) B C D). }
 unfold rest. lia.
Qed.
Local Open Scope nat_scope.
Lemma loaded_rich k v :
 loadedW k v -> rich (upperP k) (N.of_nat (v-2)).
Proof. intros [_ B]. unfold rich. lia. Qed.
Lemma priced_birth k d v :
 4<=k -> d mod 2=0 -> rootLimit k (2*d+3) -> loadedW k v ->
 goesUp (upperP k) (due k (2*d+3)) (line k (2*d+3) (lastRow k d (N.of_nat (v-2))) [])
    (restart k d [placed k d v]).
Proof.
 intros K E W V.
 refine (lin3e673_carry.parent_up (@call_row LINE_ k d _ [] K E W (loaded_rich k v V)) (w:=[placed k d v]) _).
 pose proof (priced_gaps k d v K W V) as B.
 pose proof (lin3e508_dist.quad_pos (third k)) as U.
 pose proof (proj2 (proj2 (regA_PL k 1 ltac:(lia)))) as P.
 change (RegSz (Pnx (upperP k))) in P.
 pose proof (lin3e299_loose.toll_room _ P) as T. fold (third k) in T.
 change (goesUp (Pnx (upperP k)) (rest k d v) [] [placed k d v]).
 unfold placed,loose. apply rise_top;[unfold Pnx;lia|lia|lia].
Qed.
End Line.
End lin3h17_e595_birth.

Module lin3h17_e595_handoff.
Import lin3e42_fast lin3e288_class lin3e255_tick lin3e38_fin lin3e223_place lin3e34_tr lin3e227_room lin3e512_turn lin3h15_base lin3h15_e505_step
 lin3h17_base lin3h15_e525_depth lin3h15_e525_plan lin3h15_e505_clock lin3h16_e512_turn lin3h17_e512_turn lin3h17_e514_place lin3h18_cycle lin3h17_e595_birth.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Section Line.
Context {LINE_ : Line}.
(* Three quiet visits prepare the only carry. That carry creates the
   next row at date 7, then three more visits prepare its first call. *)
Theorem seven_calls k v :
 4<=k -> @lin3h17_e546_gate.rootLimit LINE_ k 11 -> loadedW k v ->
 let t:=@lastRow LINE_ k 4 (@refund LINE_ k 2) in
 @bills LINE_ k 4 7 (@line LINE_ k 4 (refreshed 2 v) []) (@line LINE_ k 11 t [@placed LINE_ k 2 v]) /\ ordinary 11 t.
Proof.
 intros K H L t.
 pose proof (@lin3h17_e546_cut.prior_limit LINE_ k 7 11 K ltac:(lia) H) as H7.
 destruct (@lin3x03_quiet.quiet_root LINE_ k 4 3 (refreshed 2 v) [] K
    (fun i I=>@lin3h17_e546_cut.prior_limit LINE_ k i 7 K ltac:(lia) H7)
    (conj eq_refl eq_refl) (@start_funds LINE_ k 2 _ ltac:(lia) (loaded_rich k v L)) ltac:(reflexivity))
    as (First & _ & _).
 pose proof (@priced_birth LINE_ k 2 v K eq_refl H7 L) as Birth.
 pose proof (@lin3h20_cycle.start_three LINE_ k 2 [@placed LINE_ k 2 v] K eq_refl H) as Last.
 rewrite (@lin3h15_e525_plan.amount_at LINE_) in Birth.
 split;[|exact (@last_clock LINE_ k 4 _ eq_refl)].
 destruct First as (z5 & A & z6 & B & z7 & C & ->).
 exists z5. split;[exact A|]. exists z6. split;[exact B|].
 eexists. split;[exact C|]. eexists. split;[|exact Last]. exact Birth.
Qed.
End Line.
End lin3h17_e595_handoff.

Module lin3e548_count.
Import lin3e221_loop lin3e525_relay lin3e546_gate lin3e92_crossz lin3e83_law lin3e547_unit lin3e547_bounds lin3e137_cnt lin3e224_margin lin3e221_next.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e203_ret.remains lin3e203_ret.exitCost lin3e529_send.pricePair lin3e223_place.bigToken
 lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e252_amount.budget4 lin3e9_unit.KR lin3e38_k2.kap2K lin3e38_k2.c2K.
Lemma stack_size n :
 let k:=level n in
 (pK k-2*Z.of_nat k-8<=4*Z.of_nat (cntA (S n) false))%Z.
Proof.
 intro k. pose proof (kL_closed (S n)) as L.
 pose proof (uK_l k ltac:(unfold k,level;lia)) as U. unfold uK in U. rewrite pK_l.
 replace (Z.of_nat k) with (Z.succ (Z.of_nat (S n+2))) in U by (unfold k,level;lia).
 rewrite Z.pow_succ_r in U by lia.
 unfold cntA. destruct (Nat.even (S n));unfold k,level in *;lia.
Qed.
Import lin3h05_origin.
Lemma room_bound o n Q :
 (36*Z.of_nat Q+257+2*Z.of_nat (level n)<=pK (level n))%Z -> roomAtO o n Q.
Proof.
 intro H. pose proof (stack_size n) as X. cbv zeta in X.
 unfold roomAtO,pairsO,indexO,countO,margin,smallIndex.
 unfold cntA in *. destruct o;cbn [lin3e368_origin.origin];destruct (Nat.even (S n));lia.
Qed.
Lemma early_room n Q : Q<=47 -> roomAt n Q.
Proof.
 intro H. apply (room_bound false n Q).
 pose proof (lin3e641_seed.budget_size (level n) ltac:(unfold level;lia)).
 pose proof (lin3e641_seed.age_floor (level n-4)). lia.
Qed.
(* A payment at q still leaves room for the date and ten more
   turns, even at the upper rate of 36 bits per turn. *)
Lemma ceiling_bound k q :
 6<=k -> rootLimit k q -> (36*Z.of_nat (q+11)+2*Z.of_nat k+206<=pK k)%Z.
Proof.
 intros K L. pose proof (lin3e641_seed.budget_size k ltac:(lia)).
 pose proof (lin3e550_first.age_six k K).
 pose proof (proj1 (root_bits k q ltac:(lia)) L). lia.
Qed.
End lin3e548_count.

Module lin3e582_step.
Import lin3e526_join.
Local Open Scope nat_scope.
Definition path_stop := path_stopO false.
End lin3e582_step.

Module lin3e559_return.
Import lin3e41_tow lin3e505_step lin3e540_touch lin3e281_clear lin3e551_read lin3e540_start lin3e526_test
 lin3e512_turn lin3e504_update lin3e504_hist lin3e504_class lin3e525_plan lin3e34_tr lin3e223_place.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
(* A single short exit clears the request and keeps exactly two writes.
   The returned token is arbitrary. *)
Lemma clear_request {o:lin3h15_base.Line} k j d v :
 4<=k -> dP d=upperP k ->
 zoneT [d] (cleared [d] [@lin3h16_e526_test.requestRow o k j] (@lin3h15_e504_hist.due o k 3) (Z.to_N v)) [] =
 @lin3h15_e505_step.line o k 4 (refreshed 2 (Z.to_nat v)) [].
Proof.
 intros K D. unfold lin3h16_e526_test.requestRow. rewrite (@lin3h16_e513_seed.first_shape o).
 cbn [zoneT cleared]. unfold empty_row,lin3e38_up.rsOf. cbn [lin3h15_e505_step.frame fst].
 rewrite D,(@lin3h15_e504_update.drop_row o k 3 2 _ K ltac:(lia)).
 replace (Z.to_N v-2)%N with (N.of_nat (Z.to_nat v-2)) by lia. reflexivity.
Qed.
End lin3e559_return.

Module lin3e602_step.
Import Individual62.
Local Open Scope nat_scope.
Lemma debit f t : (0<=t)%Z -> Z.to_nat (Z.of_nat f-t)<=f.
Proof. lia. Qed.
End lin3e602_step.

Module lin3e407_ledger.
Import lin3e203_ret Individual62 lin3r_rules lin3e105_skel lin3e366_drop lin3e366_train.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma bill_mod z p I : (exitCost z (valueD p I) mod 4=0)%Z.
Proof. unfold exitCost,valueD. rewrite p4S'. lia. Qed.
End lin3e407_ledger.

Module lin3e606_debit.
Import lin3e529_rows lin3e529_join lin3e407_ledger lin3e203_ret lin3e366_train lin3e279_rows lin3e602_drive.
Local Open Scope nat_scope.
Lemma price_mod ds ss r e :
 (snd (quote ds ss r e) mod 4=0)%Z.
Proof. apply bill_mod. Qed.
Lemma back_mod ds ss r e f :
 (2*power (sizeD (child_size ds) (e-2))<=Z.of_nat f)%Z ->
 fundedResult ds ss r e ->
 Z.to_nat (Z.of_nat f-snd (quote ds ss r e)) mod 4=f mod 4.
Proof.
 intros F (_ & C). eapply gap_mod;[|exact (price_mod ds ss r e)].
 rewrite Z2Nat.id by lia. reflexivity.
Qed.
End lin3e606_debit.

Module lin3e606_visit.
Import Individual62 lin3r_rules lin3e221_loop lin3e223_place lin3e476_step lin3e491_instances lin3e532_budget lin3e582_step lin3e602_drive
 lin3e227_relay lin3e529_join lin3e529_rows lin3e540_visit lin3e582_flow lin3e525_relay lin3e602_step
 lin3e606_debit lin3e540_touch.
Local Open Scope nat_scope.
Local Opaque lin3e203_ret.power lin3e93_sweep.p4 lin3e539_limit.reward balanceAt quote.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem marked_visit n bare u f Q a p z b e w c :
 let k:=level n in let i:=reserve_at bare u in
 roomAt n Q -> e+3<=i ->
 routeAt (upperP k) (atDate k Q) a p z b e w ->
 measured n bare u f Q a p z c ->
 exists g dst,g<=f /\ g mod 4=f mod 4 /\ c -[tm]->+ dst /\ measured n bare u g (S Q) b e w dst.
Proof.
 intros k i Room Credit V. destruct V as [db p z w A|d ds row ss p a b j e D Stop Scale|
    ds ss C x v p Scan Space].
 - intros (M & R & Eq & F).
   destruct (free_stepO false n R Q z w c Room F A) as (s & Y & X).
   exists f,s. split;[lia|]. split;[reflexivity|]. split;[exact Y|]. split;[exact M|].
   exists R. exact (conj Eq X).
 - intros (Money & R & Store & F).
   pose proof (short_grows j p) as G.
   destruct (spend _ _ _ _ G Credit Money) as [Funds Next].
   destruct (path_stop _ _ _ _ _ _ _ _ D Stop F) as (mid & A & H).
   destruct (restore_all n R Q a b p f (right_at bare u) mid Room Scale Store
     (right_finite bare u) Funds H) as (Paid & dst & T & B & Eq & Out).
   exists (Z.to_nat (Z.of_nat f-snd (quote a b (balanceAt k (20+8*Q) (3+2*Q)) p))),dst.
   split.
   + apply debit. exact (proj1 (proj2 Paid)).
   + split;[exact (back_mod _ _ _ _ _ Funds Paid)|]. split;[exact (progress_trans _ _ _ _ A B)|].
     split;[exact (credit_back _ _ _ _ _ _ _ G Money Paid)|].
     exists T. exact (conj Eq Out).
 - intro F. exact (marked_drive n Q ds ss C x v c p bare u f Room Space Credit Scan F).
Qed.
End Far.
End lin3e606_visit.

Module lin3e595_stop.
Import lin3h14_open lin3e221_loop lin3e223_place lin3e93_sweep lin3e230_cost lin3e42_fast lin3e525_tick lin3e257_gate lin3e38_fin
 lin3e526_stop lin3e503_direct lin3e20_zone lin3e255_tick
 lin3e391_range lin3e232_upper lin3e230_fire lin3e508_dist lin3e372_range lin3e506_start lin3e227_start lin3e526_child
 lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e505_pay lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan
 lin3h16_e512_range lin3h16_e513_gap lin3h16_e513_seed lin3h16_e526_test lin3h17_e546_gate lin3h17_e557_band.
Local Open Scope nat_scope.
Local Opaque due thirdGap.
Section Line.
Context {LINE_ : Line}.
Lemma opening_funds n j e :
 let k:=level n in
 4<=k -> rootLimit k 3 -> shortScale n e ->
 (p4 e<=Z.of_nat j<=16*p4 e)%Z ->
 fundsAt k 0 (initialFields j) /\
 (Z.of_nat j<=2*saved k 0 j /\ 2*saved k 0 j<p4 (third k))%Z.
Proof.
 intros k K T S0 [Y U]. pose proof (entry_bound n e j (proj1 S0) Y) as L. fold k in L.
 pose proof (lin3e288_class.max_width _ (root_ok k ltac:(lia))) as M.
 change (4*M2K k<=4^Z.of_nat (upperP k))%Z in M. split.
 { unfold fundsAt,frame,initialFields,writes. cbn [map seq].
   apply lin3e227_room.large_B0;[exact (regA_PL k 1 ltac:(lia))|exact M|lia]. }
 unfold saved. rewrite (@lin3h16_e513_gap.lock_value LINE_).
 destruct (@lin3h17_e557_band.actual_range LINE_ k (2*0) 0 3 K ltac:(lia) T eq_refl) as [A B].
 destruct (@lin3h17_e557_band.actual_range LINE_ k (2*0+1) 1 3 K ltac:(lia) T eq_refl) as [C D].
 split.
 - apply lower_at;[exact (regA_PL k 1 ltac:(lia))|exact L|exact A|lia].
 - assert (X:(4*exitPay k (2*0) 0<=4^Z.of_nat (upperP k))%Z) by lia.
   pose proof (frozen_upper k j _ _ ltac:(lia) X C) as H.
   pose proof (scale_sep n e S0) as G. cbv zeta in H,G. fold k in G.
   clear - H G U. lia.
Qed.

Lemma request_stop k j :
 let row:=requestRow k j in let d:=descriptor k in
 4<=k -> rootLimit k 3 ->
 (Z.of_nat j<=2*saved k 0 j /\ 2*saved k 0 j<p4 (third k))%Z -> fundsAt k 3 (firstRow k j) ->
 shortPath d [] row [] (due k 3).
Proof.
 intros row d K T [A B] F. unfold row,requestRow. rewrite (@lin3h16_e513_seed.first_shape LINE_) in F |- *.
 destruct (@lin3h18_call.request_scan LINE_ k 0 (N.of_nat (j-2)) K T (conj eq_refl eq_refl)) as [Scan E].
 destruct (@lin3h17_e595_range.regular_lands LINE_ k 0 K (@lin3h17_e557_band.at_four LINE_ k 0 K T)) as [Land Tight].
 assert (U:5<=upperP k) by (unfold upperP,Pnx;lia).
 cbn [shortPath frame]. split.
 - split;[exact Scan|]. split;[exact F|]. split.
   + pose proof (proj2 (proj2 Scan)) as X.
     assert (R:outR d (due k 3) (length (writes k 3 2))=exitPay k 3 2) by exact (eq_trans (eq_sym X) E).
     rewrite R. exact Land.
   + change (0<=saved k 0 j)%Z. lia.
 - split;[exact U|]. exact (conj Tight B).
Qed.

(* For either line, three ascents issue the first request. The same price
   interval pays for them and forces a short exit at date 3. *)
Theorem opening n j e :
 let k:=level n in
 4<=k -> rootLimit k 3 -> shortScale n e -> (p4 e<=Z.of_nat j<=16*p4 e)%Z ->
 bills k 0 3 (zStart k j) (line k 3 (firstRow k j) []) /\
 shortPath (descriptor k) [] (requestRow k j) [] (due k 3).
Proof.
 intros k K T S0 Y. destruct (opening_funds n j e K T S0 Y) as [F R].
 destruct (@lin3x03_quiet.quiet_root LINE_ k 0 3 (initialFields j) [] K
   (fun i I=>@lin3h17_e546_cut.prior_limit LINE_ k i 3 K ltac:(lia) T)
   (conj eq_refl eq_refl) F ltac:(reflexivity)) as (Pay & _ & Funds).
 exact (conj Pay (request_stop k j K T R Funds)).
Qed.
End Line.

End lin3e595_stop.

Module lin3e595_return.
Import Individual62 lin3e41_tow lin3e257_gate lin3e255_tick lin3e525_plan lin3e548_count lin3e550_scale lin3e540_entry lin3e540_touch lin3e526_stop
 lin3e281_clear lin3e227_start lin3e540_start lin3e540_visit lin3e476_step lin3e20_zone lin3e221_loop lin3e525_depth
 lin3e526_test lin3e372_range lin3e373_cost lin3e529_join lin3e529_rows lin3e506_start lin3e595_stop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma regular_inputs n j :
 let k:=level n in 4<=k -> lin3e506_start.reserve k j ->
 bills k 0 3 (zStart k j) (zoneT [descriptor k] [requestRow k j] []) /\
 shortPath (descriptor k) [] (requestRow k j) [] (atDate k 3).
Proof.
 intros k K [L H].
 refine (@opening false n j (firstHeight k) K (safe_early k 3 K ltac:(lia)) (regular_scale n) (conj _ H)).
 exact (Z.le_trans _ _ _ (lin3e216_room.compare_p4 (firstHeight k) _ (Nat.le_succ_diag_r _)) L).
Qed.
End Far.
End lin3e595_return.

Module lin3e490_ten.
Import lin3r_rules lin3e35_kap lin3e137_cnt lin3e494_cycle lin3e484_both lin3e360_open lin3e485_clock lin3e220_choice lin3e494_front
 lin3e220_merge lin3e213_pair lin3e365_merge lin3e365_start lin3e483_join lin3e361_rear lin3e222_guard lin3e222_pair lin3e222_child
 lin3e225_gap lin3e38_l1c lin3e38_cyc lin3e359_end lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Theorem saved_merge m R v h :
 let ka:=S m+2 in let w:=reserve10 ka in
 4<=ka -> (p4 (S (next_size (P0K ka)))<=Z.of_nat v)%Z ->
 exists b, Z.of_nat b=lin3e360_pair.leftE ka 4 v /\ (2*p4 (S (S (sizeM ka)))<=Z.of_nat b)%Z /\
 let g:=residueM ka 6 2 b in
 (4100<=w /\ Z.of_nat w=cycleGap ka 4 1) /\
 (ccUK ka<=Z.of_nat g /\ Z.of_nat (afterChild ka g)<=Z.of_nat v)%Z /\
 exists rho u, paidM ka 10 3 rho u /\
 start4_at m R v h -[tm]->+
 mergedM ka (from_index m 12) (stripe ka 10 1) w (olderGap ka g (suffix12 m R h)) rho u.
Proof.
 intros ka w K V. assert (H:3<=ka) by lia.
 assert (N:12<=cntA m false) by (pose proof (kL_ge m);unfold cntA;destruct (Nat.even m);lia).
 destruct (first_placement m 4 v K (le_S _ _ (lin3e205_pair.first_four ka K)) ltac:(lia)
   (Z.le_trans _ _ _ (funds_next ka H) V)) as (b & E & B & (_ & L) & First).
 pose proof (long_rear ka v b H V L) as Q.
 destruct (early_cycle ka 4 0 b (from_index m 12) (suffix12 m R h) _ K ltac:(lia) ltac:(lia) ltac:(lia) (le_n _) Q)
   as (W & (Fund & _) & rho & u & Paid & Run).
 exists b. split;[exact E|]. split;[exact Q|]. split;[exact W|]. split.
 - pose proof (shrink_merge ka 6 2 b H
     (lin3e221_blocks.rem_nonneg ka 6 2 H ltac:(lia) ltac:(unfold lin3e92_inv.expOK;lia))).
   pose proof (ccU_K ka H). pose proof (LpN_lin (2*lin3e35_kap.PK ka+3)).
   split;[exact Fund|unfold afterChild;lia].
 - exists rho,u. split;[exact Paid|]. specialize (First (lin3e359_return.trainE (next_size (P0K ka)) h R)).
   do 3 (rewrite from_pair in First by lia).
   exact (progress_trans _ _ _ _ First Run).
Qed.
End lin3e490_ten.
