(* 26 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From BusyCoq Require BB62 TM.
From L3 Require Import b2_to_e25_far2 c1_to_z09_cross d0_to_e12_ret d31_to_e16_pi e110_to_h08_path e111_to_e612_bound e126_to_e402_gate e17_to_f74_low
 e184_to_e227_upper e185_to_e650_third e197_bounds_to_dash e197_to_e213_contact e208_to_e371_end e213_to_e220_choice e213_to_e221_partial
 e221_to_e613_wide e222_to_e364_carry e224_to_e483_uniform e226_to_e354_exit e227_to_e335_child e227_to_e610_mature e229_to_e233_mark
 e229_to_e302_slope e229_to_e549_four e22_to_e55_even e231_to_x06_open e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes
 e252_to_e391_range e267_to_e581_range e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e290_to_e549_weight e30_to_e40_chk e318_to_e675_turn
 e343_to_e695_law e372_to_e595_return e38_to_e579_speed e39_to_w08_pow e409_to_h50_bridge e424_to_e581_prices e437_to_e566_core e445_to_i49_final
 e491_to_e706_join e492_to_e500_up e493_to_e497_balance e499_to_e512_hit e503_to_e538_tests e505_to_e537_single e506_cycle_to_wipe
 e509_amount_to_merge e516_to_e715_compare e522_to_e566_weight e536_to_e564_small e544_to_h24_row e547_to_h17_limit e554_to_e596_variation
 e557_to_e557_band e558_to_h89_step e570_to_e617_path e577_to_h36_gate e610_to_h07_all e639_to_h12_origin e645_to_x17_dig e674_to_i47_put
 e74_to_e196_spill e83_to_e89_tokj e84_to_zq_form e92_to_e509_factor h09_to_h50_depth h10_to_h24_exit h17_to_h17_e595_range h18_to_h32_touch
 h20_to_h30_restart h32_to_x21_row m1_to_m2_reent.
From L3 Require lin3x21_open.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3h17_e527_four.
Import lin3e512_turn lin3h15_base lin3h15_e525_plan lin3h16_e512_turn.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e504_age.aged lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD
 lin3e257_div.token lin3e257_div.bill lin3e9_unit.KR lin3e229_hit.hitValue lin3e237_value.price3 lin3e9_inv.btoks lin3e222_child.afterChild
 lin3e230_cost.thirdGap lin3e203_ret.power lin3e257_exit.exitR lin3e227_relay.balanceAt lin3h16_e507_seq.fee lin3h15_e504_hist.due.
Section Line.
Context {LINE_ : Line}.
Lemma three_calls ka d G z :
 calls ka (2*d) 3 (startRow d G) z (lastRow ka d G) z.
Proof.
 unfold lastRow. replace (2*d+1) with (S (2*d)) by lia.
 replace (2*d+2) with (S (S (2*d))) by lia.
 exists z. split;[reflexivity|]. exists z. split;[reflexivity|].
 exists z. split;[reflexivity|]. split;reflexivity.
Qed.
End Line.
End lin3h17_e527_four.

Module lin3h18_call.
Import Znumtheory Zpow_facts lin3e223_place lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h16_e512_turn lin3e41_tow lin3e20_zone lin3e288_reserve
 lin3e558_action lin3h15_e505_pay lin3h16_e507_seq lin3h16_e513_gap lin3h17_e515_fund lin3h17_e546_gate lin3h17_e557_band lin3e255_tick lin3e525_pass
 lin3e503_direct lin3e525_tick lin3e257_gate lin3h15_e504_class lin3e259_index lin3e38_fin.
Local Open Scope nat_scope.
Local Opaque exitPay due.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Opaque lin3e257_exit.exitR lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv
 lin3e0_fastphi.LpF lin3e257_div.token.
Lemma call_row ka d G :
 7<=ka -> rootLimit ka (2*d+3) -> rich (upperP ka) G ->
 ordinary (2*d+3) (lastRow ka d G) ->
 exists h, fullRow (root ka h h 3) (due ka (2*d+3)) (writes ka (2*d+3) (S (S d))) (fee ka d) (far ka d G).
Proof.
 intros K H F O. assert (K6:6<=ka) by lia.
 rewrite last_shape in O.
 pose proof (old_enough _ _ O) as M. change (S (S d)<=2*d+3) in M.
 pose proof (proj1 (limit_iff _ _ K6) H) as H'.
 pose proof (proj2 O) as X. change (S (S d)=markerAt 2 (2*d+3)) in X. rewrite <-X in H'.
 destruct (all_dates _ _ _ _ _ _ K6 H' O) as [L Fm].
 destruct (regular_gate ka d G K (at_four ka d K6 H) F) as (Fee & h & Pay).
 exists h.
 assert (U:4<=upperP ka) by (unfold upperP,Pnx;lia).
 assert (Y:lastPaid (upperP ka) (due ka (2*d+3)) (writes ka (2*d+3) (S (S d)))=exitPay ka (2*d+3) (S (S d)))
   by exact (last_out _ _ _ K6 M).
 split;[|split;[exact Fee|]].
 - split;[|split].
   + exact (conj (root_ok ka h h 3 ltac:(lia)) (conj U (lower_tested _ _ _ _ _ U L))).
   + change (merge_test (upperP ka) (D02K ka) (lastPaid (upperP ka) (due ka (2*d+3)) (writes ka (2*d+3) (S (S d))))).
     rewrite Y. exact Fm.
   + change (dP (root ka h h 3)) with (upperP ka). rewrite Y. unfold writes. rewrite map_length,seq_length.
Local Transparent exitPay.
unfold exitPay,outR. reflexivity.
Local Opaque exitPay.
- change (dP (root ka h h 3)) with (upperP ka). rewrite Y,far_save. exact Pay.
Qed.
Local Transparent lin3e257_exit.exitR lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv
 lin3e0_fastphi.LpF lin3e257_div.token.
End Line.
Import lin3e560_gap lin3h17_e512_turn lin3e536_flow lin3e521_scale lin3h16_e512_range lin3h17_e513_gap lin3h17_e546_all lin3e42_fast lin3e288_class.
Local Opaque lin3h15_e504_hist.due.
Section Line.
Context {LINE_ : Line}.
Local Notation lock_value := (@lin3h16_e513_gap.lock_value LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation actual_range := (@lin3h17_e557_band.actual_range LINE_).
Local Notation regular_lands := (@lin3h17_e595_range.regular_lands LINE_).
Lemma refund_rich ka d :
 7<=ka -> rootLimit ka (2*d+3) -> rich (upperP ka) (refund ka d).
Proof.
 intros K H. pose proof (at_four ka d ltac:(lia) H) as R.
 destruct (proj1 (regular_lands ka d K R)) as [Y [W _]].
 destruct R as (_ & _ & _ & _ & [X _]).
 exact (rich_return (upperP ka) (payout ka d) (fee ka d) (regA_PL ka 1 ltac:(lia)) X W).
Qed.
Lemma short_rest ka d z v :
 7<=ka -> rootLimit ka (2*d+3) ->
 spacing (Pnx (upperP ka)) z -> S (Pnx (upperP ka))+2<=z -> strongPrice z v ->
 narrowSeed (Pnx (upperP ka)) (rest ka d v).
Proof.
 intros K H Sp Lz P. assert (K6:6<=ka) by lia.
 pose proof (at_four ka d K6 H) as R.
 destruct (proj1 (regular_lands ka d K R)) as [Y [W _]].
 pose proof (max_width _ (root_ok ka 0 0 0 ltac:(lia))) as M.
 change (4*M2K ka<=4^Z.of_nat (upperP ka))%Z in M.
 pose proof (actual_range ka (2*d) d (2*d+3) K6 ltac:(lia) H
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as [A B].
 pose proof (actual_range ka (2*d+1) (S d) (2*d+3) K6 ltac:(lia) H
   ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)) as [A' B'].
 unfold rest,saved. rewrite lock_value.
 exact (proj2 (narrow_return (upperP ka) z v _ _ _ _
    (regA_PL ka 1 ltac:(lia)) Sp Lz P A ltac:(lia) A' ltac:(lia) Y W)).
Qed.
End Line.
End lin3h18_call.

Module lin3h18_cycle.
Import Znumtheory Zpow_facts lin3e223_place lin3e505_clock lin3h15_base lin3h15_e505_step lin3h16_e512_turn lin3e288_reserve.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Section Line.
Context {LINE_ : Line}.
Definition rowReady ka D G :=
 rich (upperP ka) G /\ ordinary (2*D+3) (lastRow ka D G) /\ fundsAt ka (2*D+3) (lastRow ka D G).
End Line.
Import lin3h15_e525_depth lin3h15_e525_plan lin3h17_e512_turn lin3h17_e527_four lin3h17_e528_scale lin3e20_zone lin3e525_tick lin3h15_e505_pay
 lin3h16_e507_seq lin3h17_e515_fund lin3h17_e546_gate lin3h17_e546_cut lin3h17_e557_band.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation priced_bills := (@lin3x03_u_e595_bills.priced_bills LINE_).
Local Notation refund_rich := (@lin3h18_call.refund_rich LINE_).
Theorem cycle_rise ka D G z z' :
 7<=ka -> rootLimit ka (2*D+7) -> rowReady ka D G ->
 Rise (Pnx (upperP ka)) (further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D G)) z z' ->
 bills ka (2*D+3) 4 (line ka (2*D+3) (lastRow ka D G) z) (line ka (2*D+7) (lastRow ka (D+2) (refund ka D)) z') /\
 rowReady ka (D+2) (refund ka D).
Proof.
 intros K H (F & O & B) R. assert (K6:6<=ka) by lia.
 assert (H3:rootLimit ka (2*D+3)) by exact (prior_limit ka (2*D+3) (2*D+7) K6 ltac:(lia) H).
 assert (C:calls ka (2*D+3) 4 (lastRow ka D G) z (lastRow ka (D+2) (refund ka D)) z').
 { change 4 with (S 3). cbn [calls]. exists z'. split.
   - rewrite last_shape. split;[|exact R].
     destruct (regular_gate ka D G K (at_four ka D K6 H3) F) as (_ & h & Pay).
     exists h,h,3. rewrite far_save. exact Pay.
   - rewrite restart_fields. replace (S (2*D+3)) with (2*(D+2)) by lia. replace (S (S D)) with (D+2) by lia.
     exact (three_calls ka (D+2) (refund ka D) z'). }
 destruct (priced_bills ka (2*D+3) 4 _ z _ z' K6 ltac:(replace (2*D+3+4) with (2*D+7) by lia;exact H) O B C) as (T & O' & B').
 replace (2*D+3+4) with (2*D+7) in T,O',B' by lia.
 split;[exact T|]. split;[exact (refund_rich ka D K H3)|].
 replace (2*(D+2)+3) with (2*D+7) by lia. exact (conj O' B').
Qed.
End Line.
End lin3h18_cycle.

Module lin3h17_prefix.
Import Znumtheory Zpow_facts lin3e223_place lin3e227_relay lin3h13_zone lin3h15_e525_depth.
Local Open Scope nat_scope.
Lemma bills_testsF ka q : forall Q z w a s g,
 @bills true ka Q q z w ->
 testActionsD (upperP ka) (fun J=>balanceAt ka (17+8*J) (2+2*J)) Q q a s g z a s g w.
Proof.
 induction q as [|q IH];intros Q z w a s g B.
 - cbn in B. subst w. repeat split.
 - destruct B as (t & R & B). exists a,s,g,t. split;[apply riseD;exact R|exact (IH _ _ _ _ _ _ B)].
Qed.
Lemma tests_app P fn j : forall k u a s g z b e h w b' e' h' w',
 testActionsD P fn u j a s g z b e h w -> testActionsD P fn (u+j) k b e h w b' e' h' w' ->
 testActionsD P fn u (j+k) a s g z b' e' h' w'.
Proof.
 induction j as [|j IH];intros k u a s g z b e h w b' e' h' w' T U.
 - destruct T as (-> & -> & -> & ->). rewrite Nat.add_0_r in U. exact U.
 - destruct T as (a1 & s1 & g1 & z1 & A & T). exists a1,s1,g1,z1. split;[exact A|].
   apply (IH k (S u) _ _ _ _ _ _ _ _ _ _ _ _ T). replace (S u+j) with (u+S j) by lia. exact U.
Qed.
End lin3h17_prefix.

Module lin3x06_young.
Import Individual62 lin3e20_asc lin3e224_rear lin3e226_train lin3r_rules lin3e197_span lin3e216_room lin3e137_cnt lin3e221_loop lin3e227_relay
 lin3e226_exit lin3e226_space lin3e227_start lin3e231_rear lin3b2_rle lin3e25_body lin3e20_zone lin3e93_sweep lin3e494_front lin3e492_quick
 lin3e225_contact lin3e360_open lin3e223_place lin3i26_tests.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma young_tests ka : lin3x21_open.openTest ka=true -> next_test_at ka 25 6 6=true /\ next_test_at ka 33 8 6=true.
Proof.
 intro H. unfold lin3x21_open.openTest in H. apply Bool.andb_true_iff in H. destruct H as [_ H]. apply Bool.andb_true_iff in H. exact H.
Qed.
Lemma stripe_gate_open ka : 20<=ka /\ lin3x21_open.openTest ka=true -> lin3e506_move.stripeGate ka 17 2.
Proof.
 intro K. unfold lin3e506_move.stripeGate,lin3e506_cycle.lowerCycle,lin3e506_cycle.lowerPair. cbv zeta.
 split;[apply lin3e508_gate.uniform_trail;lia|]. split.
 - split;[split;[apply lin3e508_gate.uniform_trail|apply lin3e509_merge.uniform_merge];lia|].
   split;[apply lin3e508_gate.uniform_trail;lia|]. split;[apply lin3e508_gate.uniform_trail|apply lin3e509_merge.uniform_merge];lia.
 - exists 6. split;[apply open_width;lia|exact (proj1 (young_tests ka (proj2 K)))].
Qed.
Lemma stripe_gate_zero ka : 20<=ka /\ lin3x21_open.openTest ka=true -> lin3e506_move.stripeGate ka 25 4.
Proof.
 intro K. unfold lin3e506_move.stripeGate,lin3e506_cycle.lowerCycle,lin3e506_cycle.lowerPair. cbv zeta.
 split;[apply lin3e508_gate.uniform_trail;lia|]. split.
 - split;[split;[apply lin3e508_gate.uniform_trail|apply lin3e509_merge.uniform_merge];lia|].
   split;[apply lin3e508_gate.uniform_trail;lia|]. split;[apply lin3e508_gate.uniform_trail|apply lin3e509_merge.uniform_merge];lia.
 - exists 6. split;[apply open_width;lia|exact (proj2 (young_tests ka (proj2 K)))].
Qed.
Lemma count_room n Q : 20<=level n -> Q<=1 -> 17+8*Q+24<=cntA (S n) false.
Proof.
 intros K H. pose proof (kL_ge (S n)). unfold cntA. unfold level in *. destruct (Nat.even (S n));lia.
Qed.
Theorem up_zero n Fb R z z' c :
 let ka:=level n in 20<=ka /\ lin3x21_open.openTest ka=true ->
 lin3h07_young.freeAtT n Fb R 0 z c -> lin3e577_tick.goesUp (upperP ka) (balanceAt ka 17 2) z z' ->
 exists dst, c -[tm]->+ dst /\ lin3h07_young.freeAtT n Fb R 1 z' dst.
Proof.
 intros ka K H T. unfold lin3h07_young.freeAtT in *. fold ka in H |- *.
 assert (D:0<lin3h07_young.first_dateT ka)
   by (apply Nat.nle_gt;rewrite lin3h07_young.correct_dateT;lia).
 rewrite (proj2 (Nat.ltb_lt _ _) D) in H.
 destruct (lin3e525_young.young_move n Fb c 17 2 z z' R ltac:(fold ka;lia) ltac:(lia)
    ltac:(fold ka;lia) ltac:(pose proof (count_room n 0 (proj1 K) ltac:(lia));lia) (stripe_gate_zero ka K) H
    (fun X=>ltac:(pose proof (T (Z.of_N X)) as W;rewrite N2Z.id in W;exact W)))
    as (dst & P & A & B).
 exists dst. split;[exact P|].
 change (17+8*1) with 25. change (2+2*1) with 4.
 destruct (1 <? lin3h07_young.first_dateT ka) eqn:J;[exact A|]. apply Nat.ltb_ge in J.
 exact (lin3h07_young.mature_atT n Fb 1 _ dst ltac:(fold ka;lia) J ltac:(fold ka;lia) A B).
Qed.
Theorem start_young n Fb b y r u x :
 let ka:=level n in
 let left:=highLeft (from_index (S n) Fb 25) (stripe ka 23 4) (bigToken u x) in
 20<=ka /\ lin3x21_open.openTest ka=true -> carryData ka 17 2 u x ->
 (p4 (exitSize n)<=Z.of_nat y)%Z -> lin3e25_body.Fin r ->
 exists Rt dst, tailAt n b r=den Rt 0inf /\ stackExit n left y b r -[tm]->+ dst /\
 lin3h07_young.freeAtT n Fb Rt 0 (zStart ka y) dst.
Proof.
 intros ka left K C Y R.
 assert (D0:2*(2+2)+5<=17 /\ 17+6<=12*ka) by lia.
 pose proof (proj1 (lin3e500_amount.amount_from_child ka 17 2 u x ltac:(lia) D0 C)) as U.
 rewrite <-(lin3e500_amount.saved_exact ka 17 2 u x ltac:(lia) D0 C) in U.
 assert (G:3<=y).
 { pose proof (compare_p4 1 (exitSize n) ltac:(unfold lin3e226_space.exitSize,trainExit;lia)) as P.
   change (4<=p4 (exitSize n))%Z in P. lia. }
 destruct (lin3e231_rear.saved_exact n y b r R) as (Rt & Tl & Z0). fold ka in Z0.
 assert (GE:ge2 [bigToken u x]).
 { constructor;[|constructor]. clear - U. pose proof (lin3e111_conv.p4_pos (upperP ka)). lia. }
 destruct (lin3e514_shift.shift_return n Fb 17 2 u x [bigToken u x] y
    (lin3e197_span.behind (exitSize n) b r) (denZ (upperP ka) (zStart ka y) Rt)
    ltac:(fold ka;lia) ltac:(lia) ltac:(fold ka;lia) ltac:(pose proof (count_room n 0 (proj1 K) ltac:(lia));lia)
    (stripe_gate_open ka K) C G GE) as (A & s & m & S1 & S2 & Run).
 { rewrite <-Z0. unfold lin3e227_above.savedRear. cbn [lin3e9_ret.gapsR]. reflexivity. }
 exists Rt. eexists. split;[exact Tl|]. split;[exact Run|].
 unfold lin3h07_young.freeAtT. fold ka.
 assert (D:0<lin3h07_young.first_dateT ka)
   by (apply Nat.nle_gt;rewrite lin3h07_young.correct_dateT;lia).
 rewrite (proj2 (Nat.ltb_lt _ _) D).
 split;[exact A|]. exists s,m. exact (conj S1 (conj S2 eq_refl)).
Qed.
End lin3x06_young.

Module lin3ex6u_c_x06_base.
Import Znumtheory Zpow_facts lin3r_rules lin3e221_loop lin3h07_all lin3e93_sweep lin3e227_relay lin3h05_origin lin3h07_free lin3h09_side
 lin3h15_e525_depth lin3h30_ladder lin3e223_place lin3h22_values lin3h17_prefix lin3h13_start lin3h13_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e39_inst.kapT lin3e39_inst.lamT.
Definition openLevel (ka:nat) : Prop := ka<=17 \/ 20<=ka /\ lin3x21_open.openTest ka=true.
Lemma step_zero n Fb tail (a:bool) s g z t c :
 let ka:=level n in openLevel ka -> lin3h05_origin.roomAtO true n 0 ->
 lin3e577_tick.goesUp (upperP ka) (balanceAt ka 17 2) z t ->
 lin3h09_side.irrFar n Fb a s g tail 0 z c ->
 exists dst:Q*tape, c -[tm]->+ dst /\ lin3h09_side.irrFar n Fb a s g tail 1 t dst.
Proof.
 intros ka Op Room U (F & R & Side & Free). destruct Op as [L|L].
 - rewrite <-lin3h07_all.free_true in Free.
   destruct (lin3h07_free.free_upO true n Fb R 0 z t c
     ltac:(intro H;exfalso;pose proof (proj2 (lin3h05_origin.correct_dateO true (level n) 0) ltac:(left;cbn [lin3e368_origin.origin];fold ka;lia)) as Y;lia)
     Room Free U) as (dst & Run & A).
   exists dst. split;[exact Run|]. rewrite lin3h07_all.free_true in A. exact (conj F (ex_intro _ R (conj Side A))).
 - destruct (lin3x06_young.up_zero n Fb R z t c ltac:(fold ka;tauto) Free U) as (dst & Run & A).
   exists dst. split;[exact Run|]. exact (conj F (ex_intro _ R (conj Side A))).
Qed.
Theorem rises_open n Fb tail (a:bool) s g z w (c:Q*tape) :
 let ka:=level n in openLevel ka -> lin3h05_origin.roomAtO true n 2 ->
 @lin3h15_e525_depth.bills true ka 0 3 z w -> (38*p4 s<=Z.of_nat g)%Z ->
 lin3h09_side.irrFar n Fb a s g tail 0 z c ->
 exists dst:Q*tape, c -[tm]->* dst /\ lin3h09_side.irrFar n Fb a s g tail 3 w dst.
Proof.
 intros ka Op Room B Res Far.
 destruct B as (t & R0 & B).
 pose proof (test_route _ _ _ _ _ _ _ _ _ _ (riseD _ _ a s g _ _ R0)) as T0.
 assert (U:lin3e577_tick.goesUp (upperP ka) (balanceAt ka 17 2) z t) by (first [exact R0|inversion T0;assumption]).
 destruct (step_zero n Fb tail a s g z t c Op (lin3h07_free.earlier_roomO true n 0 2 ltac:(lia) Room) U Far) as (c1 & R1 & F1).
 pose proof (bills_testsF ka 2 1 t w a s g B) as T.
 destruct (scheduleY n Fb tail 2 1 a s g t a s g w c1 ltac:(lia) ltac:(intros _;exact Room)
   (tests_route _ _ _ _ _ _ _ _ _ _ _ _ T) Res F1) as (dst & R2 & F2 & _).
 exists dst. split;[|exact F2]. exact (evstep_trans _ _ _ _ (progress_evstep _ _ _ R1) R2).
Qed.
End lin3ex6u_c_x06_base.

Module lin3h14_open.
Import lin3e227_relay lin3e223_place lin3e93_sweep.
Local Open Scope Z_scope.
Notation lineT ka J := (balanceAt ka (17+8*J) (2+2*J)) (only parsing).
Import lin3e216_room lin3e213_train lin3e214_end lin3e221_loop lin3e224_cross lin3e225_path lin3e226_train lin3e226_space.
Lemma entry_funds n y :
 let P:=upperP (level n) in
 p4 (exitSize n)<=Z.of_nat y -> 2048*(p4 P*p4 P)<=Z.of_N (N.of_nat (y-2)).
Proof.
 intros P Y.
 assert (Q:(S (S (S (S (S (S (S (P+P)))))))<=exitSize n)%nat).
 { unfold exitSize,trainExit,qHigh,childP. fold P. lia. }
 pose proof (compare_p4 _ _ Q) as H. rewrite !fourS,p4plus in H.
 pose proof (four_pos P) as F.
 assert (A:1<=p4 P*p4 P) by nia.
 clear - Y H A. lia.
Qed.
End lin3h14_open.

Module lin3h52_root.
Import lin3e257_div lin3e257_budget lin3e526_scan lin3e525_pass lin3e255_tick lin3h15_e504_class lin3h17_e546_all Znumtheory Zpow_facts lin3e223_place
 lin3h12_route lin3e512_turn lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan
 lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e527_four lin3e41_tow lin3e20_zone lin3e34_tr lin3e525_tick lin3e257_gate
 lin3e259_index lin3e38_fin lin3h15_e505_pay lin3h15_e505_clock lin3h16_e507_seq lin3h17_e515_fund lin3h17_e546_gate lin3h17_e546_cut
 lin3h17_e557_band lin3h18_cycle.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Transparent outR lin3e530_ledger.inputAt lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Local Lemma outR_ext d e r n : dlam d=dlam e -> dkap d=dkap e -> lin3e257_gate.outR d r n=lin3e257_gate.outR e r n.
Proof. intros A B. unfold lin3e257_gate.outR. rewrite A,B. reflexivity. Qed.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span.
Lemma root_outD ka Q i j k m :
 exitPay ka Q m=lin3e257_gate.outR (root ka i j k) (due ka Q) m.
Proof. unfold exitPay. apply outR_ext; reflexivity. Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_div.token
 lin3e257_exit.exitR lin3e573_order.valueAt lin3e570_row.rowPrice lin3e570_row.rowIn lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2
 lin3e20_zone.Pnx lin3e35_kap.P0K lin3e83_law.pK lin3e223_place.upperP lin3e573_land.hitAt lin3e580_sound.allGate lin3e573_order.capital lin3e9_inv.mZ
 lin3e516_order.odd_at lin3e38_lvl.PL lin3e570_row.rowFund lin3e270_range.span.
End Line.
Local Opaque lin3e227_relay.balanceAt exitPay due.
Section Line.
Context {LINE_ : Line}.
Local Notation amount_at := (@lin3h15_e525_plan.amount_at LINE_).
Lemma bills_routeD ka q : forall Q z w a s g,
 bills ka Q q z w ->
 routeActionsD (upperP ka) (due ka) Q q a s g z a s g w.
Proof.
 induction q as [|q IH];intros Q z w a s g B.
 - cbn in B. subst w. repeat split.
 - destruct B as (t & R & B). exists a,s,g,t. rewrite amount_at.
   split;[apply ascendD;exact (rise_sound _ _ _ _ R)|exact (IH _ _ _ _ _ _ B)].
Qed.
End Line.
Import lin3h12_route lin3e512_turn lin3e505_clock lin3h16_e512_turn lin3h17_e512_turn lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Theorem route_tick ka Q m G g gf a p y z b e h w :
 let v:fields:=(m,G,Some g,Some gf) in
 6<=ka -> rootLimit ka Q -> ordinary Q v -> fundsAt ka Q v ->
 (exists i j k, enough (root ka i j k) (exitPay ka Q m) g gf) ->
 routeAtD (Pnx (upperP ka)) (further (upperP ka) (exitPay ka Q m) g gf) a p y z b e h w ->
 fundsAt ka (S Q) (advance ka Q v) /\
 routeAtD (upperP ka) (due ka Q) a p y (line ka Q v z) b e h (line ka (S Q) (advance ka Q v) w).
Proof.
 intros v K H O B (i & j & k & Pay) A. unfold v in *. clear v.
 pose proof (old_enough Q _ O) as M. change (m<=Q) in M.
 apply (proj1 (limit_iff _ _ K)) in H.
 pose proof (proj2 O) as X. change (m=markerAt 2 Q) in X. rewrite <-X in H.
 destruct (all_dates _ _ _ _ _ _ K H O) as [L F].
 assert (P4:4<=upperP ka) by (unfold upperP,Pnx;lia).
 assert (W:budgeted (root ka i j k) (due ka Q) (writes ka Q m))
   by exact (conj (root_ok ka i j k ltac:(lia)) (conj P4 (lower_tested _ _ _ _ _ P4 L))).
 set (rs:=writes ka Q m) in *.
 assert (Y:lastPaid (upperP ka) (due ka Q) rs=exitPay ka Q m) by exact (last_out _ _ _ K M).
 destruct B as (E & B). subst G.
 split.
 { destruct Pay as (_ & _ & U & J).
   change (B0of (upperP ka) (M2K ka)<=token (upperP ka) (exitPay ka Q m) g-2)%Z in J.
   change (2<=token (upperP ka) (exitPay ka Q m) g)%Z in U.
   change (B0of (upperP ka) (M2K ka)<=Z.of_N (Z.to_N (token (upperP ka) (exitPay ka Q m) g)-2))%Z. lia. }
 assert (Len:length rs=m) by (unfold rs,writes;rewrite map_length,seq_length;reflexivity).
 rewrite <-Y in F,Pay,A.
 assert (S1:scanned (root ka i j k) (due ka Q) rs).
 { split;[exact W|]. split;[exact F|].
   change (dP (root ka i j k)) with (upperP ka). rewrite Len,Y. exact (root_outD ka Q i j k m). }
 pose proof (lin3h50_lift.transfer_routeD (root ka i j k) (due ka Q) rs g gf a p y z b e h w S1 B
   (lin3e583_call.prior_pay _ _ _ _ Pay) A) as R.
 change (dP (root ka i j k)) with (upperP ka) in R.
 unfold afterCarry in R. rewrite Y in R. unfold rs in R. rewrite drop_row in R by assumption.
 exact R.
Qed.
End Line.
Import lin3h12_route lin3e512_turn lin3h16_e512_turn lin3h17_e512_turn lin3e20_zone lin3h15_e505_clock.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation priced_bills := (@lin3x03_u_e595_bills.priced_bills LINE_).
Local Notation refund_rich := (@lin3h18_call.refund_rich LINE_).
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Theorem root_liftD ka D G a p y z b e h w :
 7<=ka -> rootLimit ka (2*D+7) -> rowReady ka D G ->
 routeAtD (Pnx (upperP ka)) (further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D G)) a p y z b e h w ->
 routeActionsD (upperP ka) (due ka) (2*D+3) 4 a p y (line ka (2*D+3) (lastRow ka D G) z)
   b e h (line ka (2*D+7) (lastRow ka (D+2) (refund ka D)) w) /\
 rowReady ka (D+2) (refund ka D).
Proof.
 intros K H (F & O & B) R. assert (K6:6<=ka) by lia.
 assert (H3:rootLimit ka (2*D+3)) by exact (prior_limit ka (2*D+3) (2*D+7) K6 ltac:(lia) H).
 assert (H4:rootLimit ka (2*D+4)) by exact (prior_limit ka (2*D+4) (2*D+7) K6 ltac:(lia) H).
 destruct (regular_gate ka D G K (at_four ka D K6 H3) F) as (_ & h0 & Pay).
 rewrite <-far_save in Pay.
 pose proof (next_ordinary ka (2*D+3) _ O) as O1.
 revert O B O1. rewrite last_shape. intros O B O1.
 destruct (route_tick ka (2*D+3) (S (S D)) _ (fee ka D) (far ka D G) a p y z b e h w K6 H3 O B
   (ex_intro _ h0 (ex_intro _ h0 (ex_intro _ 3 Pay))) R) as (B1 & T1).
 assert (RF:advance ka (2*D+3) (S (S D),(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (fee ka D),Some (far ka D G))=
   startRow (D+2) (refund ka D)).
 { rewrite <-last_shape,restart_fields. replace (D+2) with (S (S D)) by lia. reflexivity. }
 rewrite RF in B1,T1,O1.
 pose proof (three_calls ka (D+2) (refund ka D) w) as C.
 replace (S (2*D+3)) with (2*(D+2)) in B1,T1,O1 by lia.
 destruct (priced_bills ka (2*(D+2)) 3 _ w _ w K6 ltac:(replace (2*(D+2)+3) with (2*D+7) by lia;exact H) O1 B1 C) as (T & O' & B').
 replace (2*(D+2)+3) with (2*D+7) in T,O',B' by lia.
 split.
 - exists b,e,h,(line ka (2*(D+2)) (startRow (D+2) (refund ka D)) w). split;[exact T1|].
   replace (S (2*D+3)) with (2*(D+2)) by lia. exact (bills_routeD ka 3 _ _ _ b e h T).
 - split;[exact (refund_rich ka D K H3)|].
   replace (2*(D+2)+3) with (2*D+7) by lia. exact (conj O' B').
Qed.
End Line.
End lin3h52_root.

Module lin3h52_chain.
Import lin3r_rules Znumtheory Zpow_facts lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3h09_side lin3h12_route lin3h15_base
 lin3h15_e504_hist lin3h15_e505_step lin3h15_e525_plan lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3e20_zone lin3h14_open lin3e525_tick
 lin3h15_e505_pay lin3h16_e507_seq lin3h17_e546_gate lin3h17_e546_cut lin3h18_cycle lin3h13_start lin3h52_root.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR lin3e530_ledger.inputAt lin3e257_exit.exitR.
Lemma actions_extD P f f' k : forall u a s g z b e h w,
 (forall i, u<=i<u+k -> f i=f' i) ->
 routeActionsD P f u k a s g z b e h w -> routeActionsD P f' u k a s g z b e h w.
Proof.
 induction k as [|k IH];intros u a s g z b e h w E T;[exact T|].
 destruct T as (a1 & s1 & g1 & z1 & St & T). exists a1,s1,g1,z1.
 rewrite <-(E u ltac:(lia)). split;[exact St|].
 apply IH;[|exact T]. intros i Hi. apply E. lia.
Qed.
Local Opaque lin3e227_relay.balanceAt exitPay due.
Section Line.
Context {LINE_ : Line}.
Definition amtD ka D : Z :=
 further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D (refund ka (D-2))).
Definition rowD ka D (z:list lev) : list lev := line ka (2*D+3) (lastRow ka D (refund ka (D-2))) z.
Lemma amtD_eq ka D : amtD ka D=
 further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D (refund ka (D-2))).
Proof. reflexivity. Qed.
Lemma rowD_eq ka D z : rowD ka D z=line ka (2*D+3) (lastRow ka D (refund ka (D-2))) z.
Proof. reflexivity. Qed.
End Line.
Lemma due_lineT ka J : @due true ka J=lineT ka J.
Proof. rewrite (@lin3h15_e525_plan.amount_at true). reflexivity. Qed.
Import lin3h12_route lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3h15_e505_pay.exitPay.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation root_liftD := (@lin3h52_root.root_liftD LINE_).
Theorem root_chainD ka q : forall D u (fn:nat->Z) a p y z b e h w,
 7<=ka -> 2<=D ->
 rootLimit ka (2*(D+2*q)+3) -> rowReady ka D (refund ka (D-2)) ->
 (forall i, i<q -> fn (u+i)=amtD ka (D+2*i)) ->
 routeActionsD (Pnx (upperP ka)) fn u q a p y z b e h w ->
 routeActionsD (upperP ka) (due ka) (2*D+3) (4*q) a p y (rowD ka D z) b e h (rowD ka (D+2*q) w) /\
 rowReady ka (D+2*q) (refund ka (D+2*q-2)).
Proof.
 induction q as [|q IH];intros D u fn a p y z b e h w K D2 H Y E T.
 - destruct T as (-> & -> & -> & ->). replace (D+2*0) with D by lia.
   split;[exact (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))|exact Y].
 - destruct T as (a1 & s1 & g1 & z1 & St & T). assert (K6:6<=ka) by lia.
   pose proof (E 0 ltac:(lia)) as E0. replace (u+0) with u in E0 by lia. replace (D+2*0) with D in E0 by lia.
   rewrite E0,amtD_eq in St.
   destruct (root_liftD ka D (refund ka (D-2)) a p y z a1 s1 g1 z1 K
     (prior_limit ka (2*D+7) (2*(D+2*S q)+3) K6 ltac:(lia) H) Y St) as (A1 & Y1).
   assert (X:D+2-2=D) by lia.
   destruct (IH (D+2) (S u) fn a1 s1 g1 z1 b e h w K ltac:(lia)) as (A2 & Y2).
   + replace (2*(D+2+2*q)+3) with (2*(D+2*S q)+3) by lia. exact H.
   + rewrite X. exact Y1.
   + intros i Hi. replace (S u+i) with (u+S i) by lia. replace (D+2+2*i) with (D+2*S i) by lia. apply E. lia.
   + exact T.
   + replace (D+2*S q) with (D+2+2*q) by lia. split;[|exact Y2]. rewrite !rowD_eq in *.
     replace (4*S q) with (4+4*q) by lia.
     refine (actions_joinD _ _ 4 (2*D+3) (4*q) _ _ _ _ _ _ _ _ _ _ _ _ A1 _).
     rewrite X in A2. replace (2*D+3+4) with (2*(D+2)+3) by lia.
     replace (2*D+7) with (2*(D+2)+3) by lia. exact A2.
Qed.
End Line.
Import lin3h12_route lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3h15_e504_hist.due.
Theorem root_runG n FbN tail q (fn:nat->Z) u D a p y z b e h w (mid:Q*tape) :
 let ka:=level n in
 7<=ka -> (0<q -> roomAtO true n (2*D+3+4*q-1)) ->
 2<=D -> @rootLimit true ka (2*(D+2*q)+3) -> @rowReady true ka D (@refund true ka (D-2)) ->
 (forall i, i<q -> fn (u+i)=@amtD true ka (D+2*i)) ->
 routeActionsD (Pnx (upperP ka)) fn u q a p y z b e h w ->
 (38*p4 e<=Z.of_nat y)%Z ->
 irrFar n FbN a p y tail (2*D+3) (@rowD true ka D z) mid ->
 exists (dst:Q*tape), mid -[tm]->* dst /\ irrFar n FbN b e h tail (2*(D+2*q)+3) (@rowD true ka (D+2*q) w) dst /\
  @rowReady true ka (D+2*q) (@refund true ka (D+2*q-2)) /\
  (Z.of_nat y-24*p4 e<=Z.of_nat h)%Z /\ h<=y.
Proof.
 intros ka K Room D2 L Y E T Res Far.
 destruct (@lin3h52_chain.root_chainD true ka q D u fn a p y z b e h w ltac:(lia) D2 L Y E T) as (A & Y2).
 destruct (scheduleY n FbN tail (4*q) (2*D+3) a p y _ b e h _ mid
     ltac:(fold ka;pose proof I;lia) ltac:(intro Hq;apply Room;lia)
     (actions_extD _ _ _ _ _ _ _ _ _ _ _ _ _ (fun i _=>due_lineT ka i) A) Res Far) as (dst & Run & Far2 & Lo & Hi).
 exists dst. split;[exact Run|]. replace (2*D+3+4*q) with (2*(D+2*q)+3) in Far2 by lia.
 exact (conj Far2 (conj Y2 (conj Lo Hi))).
Qed.
End lin3h52_chain.

Module lin3h17_base.
Import lin3e223_place lin3e230_fire lin3e93_sweep.
Local Open Scope Z_scope.
Definition loadedW ka v :=
 256*p4 (third ka)<=Z.of_nat v /\
 2*(2+3072*(p4 (upperP ka)*p4 (upperP ka)))<=Z.of_nat v.
Lemma wide_load ka v : (6<=ka)%nat -> loadedW ka v ->
 256*p4 (third ka)<=Z.of_nat v /\
 2*(2+3072*(p4 (upperP ka)*p4 (upperP ka)))<=Z.of_nat v.
Proof. intros _ H. exact H. Qed.
End lin3h17_base.

Module lin3h17_top.
Import lin3e20_zone lin3e512_turn lin3h15_base lin3h15_e525_root lin3h15_e525_plan lin3h16_e512_turn lin3h17_e512_turn lin3h17_e527_four.
Section Line.
Context {LINE_ : Line}.
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Lemma top_four ka d G z :
 call ka (2*d+3) (lastRow ka d G) [] z ->
 calls ka (2*d) 4 (startRow d G) [] (startRow (S (S d)) (refund ka d)) z.
Proof.
 intro C. destruct (three_calls ka d G []) as (a & V & b & X & y & Y & E & ->).
 exists a. split;[exact V|]. exists b. split;[exact X|]. exists (@nil lev). split;[exact Y|].
 cbn [calls]. rewrite E. replace (S (S (S (2*d)))) with (2*d+3) by lia.
 exists z. split;[exact C|]. rewrite restart_fields. auto.
Qed.
End Line.
End lin3h17_top.

Module lin3h17_e595_birth.
Import lin3e288_reserve lin3e42_fast lin3e525_tick lin3e288_class lin3e255_tick lin3e38_fin lin3e223_place lin3e299_loose lin3e20_zone
 lin3e514_refresh lin3e512_turn lin3e508_dist lin3e230_fire lin3e391_range lin3e297_interval lin3e38_sz lin3e93_sweep lin3h15_base lin3h15_e505_pay
 lin3h15_e525_plan lin3h16_e507_seq lin3h16_e512_range lin3h16_e512_turn lin3h16_e513_gap lin3h17_base lin3h17_e546_gate lin3h17_e512_turn
 lin3h17_e513_gap lin3h17_e514_place lin3h17_e515_fund lin3h17_e557_band lin3h17_top.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lastPaid lin3e257_div.token lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K exitPay.
Local Transparent lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation lock_value := (@lin3h16_e513_gap.lock_value LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation top_four := (@lin3h17_top.top_four LINE_).
Local Notation regular_lands := (@lin3h17_e595_range.regular_lands LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Opaque upperP.
Lemma priced_gaps ka d v :
 (7<=ka)%nat -> rootLimit ka (2*d+3) -> loadedW ka v ->
 120*p4 (third ka)<=rest ka d v.
Proof.
 intros K H L. assert (K6:(6<=ka)%nat) by lia.
 destruct (wide_load ka v K6 L) as [A B].
 pose proof (at_four ka d K6 H) as R.
 destruct (proj1 (regular_lands ka d K R)) as [Y [W _]].
 pose proof (bill_interval (upperP ka) (payout ka d) (fee ka d)
    (regA_PL ka 1 ltac:(lia)) Y W) as I.
 change (0<=cost ka d<=8*p4 (third ka)) in I.
 destruct R as (C & _ & D & _).
 pose proof (max_width _ (root_ok ka 0 0 0 ltac:(lia))) as M.
 change (4*M2K ka<=4^Z.of_nat (upperP ka)) in M.
 assert (X:Z.of_nat v<=2*saved ka d v).
 { unfold saved. rewrite lock_value.
   exact (lower_at (upperP ka) v (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)) (regA_PL ka 1 ltac:(lia)) B C ltac:(lia)). }
 unfold rest. lia.
Qed.
Local Open Scope nat_scope.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_exit.exitR
 lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
Lemma priced_birth k d v :
 7<=k -> rootLimit k (2*d+3) -> loadedW k v ->
 calls k (2*d) 4 (refreshed d v) [] (startRow (S (S d)) (refund k d)) [placed k d v].
Proof.
 intros K W V. apply top_four. rewrite last_shape. split.
 - assert (F:rich (upperP k) (N.of_nat (v-2))).
   { pose proof (proj2 (wide_load k v ltac:(lia) V)). unfold rich. lia. }
   destruct (regular_gate k d _ K (at_four k d ltac:(lia) W) F) as (_ & h & Pay).
   exists h,h,3. rewrite far_save. exact Pay.
 - pose proof (priced_gaps k d v K W V) as B.
   pose proof (lin3e508_dist.quad_pos (third k)) as U.
   pose proof (proj2 (proj2 (regA_PL k 1 ltac:(lia)))) as P.
   change (RegSz (Pnx (upperP k))) in P.
   pose proof (lin3e299_loose.toll_room _ P) as T. fold (third k) in T.
   change (Rise (Pnx (upperP k)) (rest k d v) [] [placed k d v]).
   unfold placed,loose. apply RiseTop;[unfold Pnx;lia|lia|lia].
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3e257_exit.exitR
 lin3b1_jump.LpN lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
End Line.
End lin3h17_e595_birth.

Module lin3h17_e595_handoff.
Import lin3e42_fast lin3e288_class lin3e255_tick lin3e38_fin lin3e223_place lin3e34_tr lin3e227_room lin3e514_refresh lin3h15_base lin3h15_e505_step
 lin3h17_base.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3h15_e505_pay.exitPay.
Local Transparent lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Lemma regular_bank k v :
 7<=k -> loadedW k v -> fundsAt k 4 (refreshed 2 v).
Proof.
 intros K L. pose proof (proj2 (wide_load k v ltac:(lia) L)) as B.
 change (B0of (upperP k) (M2K k)<=Z.of_N (N.of_nat (v-2)))%Z.
 apply large_B0.
 - exact (regA_PL k 1 ltac:(lia)).
 - exact (max_width _ (root_ok k 0 0 0 ltac:(lia))).
 - lia.
Qed.
End Line.
End lin3h17_e595_handoff.

Module lin3h18_twelve.
Import Znumtheory Zpow_facts lin3e35_kap lin3e221_loop lin3e223_place lin3e230_fire lin3e512_turn lin3h15_e505_step lin3h17_e512_turn lin3e20_zone
 lin3e537_cross lin3e520_gaps lin3e41_fin lin3e224_cross lin3e225_path lin3e226_space lin3e226_train lin3e219_path lin3e201_apply lin3h18_touch.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Lemma sizes_gap n : exitSize n+4<=third (level n).
Proof.
 destruct (lin3e201_apply.sizes n) as (T & E & _). pose proof (lin3e219_path.depth_formula n) as D.
 unfold third,exitSize,trainExit,qHigh,childP,upperP,Pnx,PK,level,lin3e197_dash.wide in *. lia.
Qed.
Definition topAdmit ka := loneAdmission (d3K ka 0 0 0) (callAmount ka 4 (@refund true ka 2)).
Definition twelveZone ka (v:nat) : list lev :=
 @lin3h15_e505_step.line true ka 12 (startRow 6 (@refund true ka 4)) (fresh v).
Import lin3e514_refresh lin3e505_clock lin3h15_e525_plan lin3h16_e512_turn lin3h17_base lin3h17_limit lin3h17_e514_place lin3h17_e527_four
 lin3h17_e528_scale lin3h17_e595_handoff.
Lemma prefix_ordinary ka v :
 9<=ka -> loadedW ka v ->
 ordinary 11 (@lin3h16_e512_turn.lastRow true ka 4 (@refund true ka 2)).
Proof.
 intros K L.
 assert (C:@calls true ka 4 7 (refreshed 2 v) [] (@lin3h16_e512_turn.lastRow true ka 4 (@refund true ka 2)) [@placed true ka 2 v]).
 { exact (@append_calls true ka 4 3 4 _ _ _ _ _ _
    (@lin3h17_e595_birth.priced_birth true ka 2 v ltac:(lia) (origin_small ka 7 ltac:(lia) ltac:(lia)) L)
    (@three_calls true ka 4 (@refund true ka 2) [@placed true ka 2 v])). }
 destruct (@lin3x03_u_e595_bills.priced_bills true ka 4 7 (refreshed 2 v) [] _ _ ltac:(lia)
   (origin_small ka 11 ltac:(lia) ltac:(lia)) (conj eq_refl eq_refl) (@regular_bank true ka v ltac:(lia) L) C) as (_ & O & _).
 exact O.
Qed.
End lin3h18_twelve.

Module lin3h20_adm.
Import Znumtheory Zpow_facts lin3e38_k2 lin3k_phi lin3e93_sweep lin3h15_base lin3e288_reserve lin3e549_weight lin3e549_fee lin3e549_error
 lin3e549_field lin3e238_range lin3e554_factor lin3e516_digit lin3e554_guard lin3e40_l3 lin3e41_fin lin3e39_inst lin3e537_cross lin3e504_age
 lin3e508_dist lin3e257_measured lin3e20_zone lin3e9_inv lin3e237_amount lin3e514_deficit lin3e223_place lin3e525_pass lin3e34_tr lin3e302_pure
 lin3e27_geo lin3e15_inst lin3h15_e504_hist lin3h15_e504_band lin3h15_e505_survive lin3h17_e512_turn lin3h17_e515_fund lin3h17_e546_order
 lin3h17_e546_cut lin3h17_e546_gate lin3h17_e549_bounds.
Local Open Scope nat_scope.
Local Opaque kap2K due lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Local Open Scope Z_scope.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation refund_rich := (@lin3h18_call.refund_rich LINE_).
Local Opaque lam3 kap3K budget3 aged.
Lemma amount_mass ka : (7<=ka)%nat -> rootLimit ka 11 ->
 vL lam3 (kap3K ka) (lin3h20_admt.firstAmount ka)=factor (upperP ka) lam2*vL lam2 (kap2K ka) (lin3h20_admt.core0 ka 0).
Proof.
 intros K L. assert (K6:(6<=ka)%nat) by lia.
 assert (E:lin3h20_admt.firstAmount ka=toRow (lowD ka 3) (nextCore (lowD ka 3) (lin3h20_admt.core0 ka 0)) (paidGap (lowD ka 3) (lin3h20_admt.core0 ka 0))).
 { rewrite <-(lin3h20_admt.core0_next ka 0),<-(lin3h20_admt.refund_core ka 0 K6). exact (lin3h20_admt.amount_row ka 1 (refund ka 2) K6). }
 assert (R:rich (upperP ka) (paidGap (lowD ka 3) (lin3h20_admt.core0 ka 0))).
 { rewrite <-(lin3h20_admt.refund_core ka 0 K6). apply (refund_rich ka 2 K).
   exact (prior_limit ka (2*2+3) 11 K6 ltac:(lia) L). }
 pose proof (lin3h20_admt.root_ready_cycle ka 0 _ K6 L R) as C.
 pose proof (ordinary_mass _ _ _ C (lin3e551_gap.restored_token _ _ R)) as M.
 rewrite <-E,lin3e578_head.as_upper in M. exact M.
Qed.
Lemma amount_exact ka : (7<=ka)%nat -> rootLimit ka 11 ->
 lin3h20_admt.firstAmount ka=budget3 ka (lin3h20_admt.core0 ka 0).
Proof.
 intros K L. pose proof (amount_mass ka K L) as M.
 pose proof (triple_factor ka (lin3h20_admt.core0 ka 0) ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,<-M in T. pose proof lam3_ge as G. unfold vL in T.
 apply (Z.mul_reg_l _ _ (lam3-1));lia.
Qed.
Lemma amount_band ka : (7<=ka)%nat -> rootLimit ka 24 ->
 lo3K ka<=lin3h20_admt.firstAmount ka<=M3K ka.
Proof.
 intros K H. assert (K6:(6<=ka)%nat) by lia.
 rewrite (amount_exact ka K (prior_limit ka 11 24 K6 ltac:(lia) H)).
 exact (proj1 (third_range ka _ ltac:(lia) (lin3h20_admt.core_tiny ka K6 H))).
Qed.
Theorem amount_adm ka : (7<=ka)%nat -> rootLimit ka 24 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 loneAdmission (d3K ka 0 0 0) (lin3h20_admt.firstAmount ka).
Proof.
 intros K H Hd. assert (K6:(6<=ka)%nat) by lia.
 pose proof (amount_band ka ltac:(lia) H) as Band.
 pose proof (amount_mass ka ltac:(lia) (prior_limit ka 11 24 K6 ltac:(lia) H)) as Mv. rewrite (lin3h22_values.core_mass ka 0 K6) in Mv.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (lin3x17_row.value_any ka (lin3h20_admt.firstAmount ka) _ K6 Mv (lin3x17_row.occurs_wt 0) Band) as [Land Merge].
 split;[|exact Merge].
 split;[exact (lvg3_T ka ltac:(lia))|]. split;[exact H4|].
 change (tested (ucz3 lin3k_phi.pA) (upstairs ka) (lo3K ka) (M3K ka) (lin3h20_admt.firstAmount ka) []).
 apply (proj2 (test_equiv _ _ _ _ _ H4)). split;[constructor|].
 change (newL (upstairs ka) (lin3h20_admt.firstAmount ka) []) with [lin3h20_admt.firstAmount ka].
 constructor;[exact (conj Band Land)|constructor].
Qed.
End Line.
Import Znumtheory Zpow_facts lin3h17_limit.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3h15_e504_hist.due.
Theorem top_amount ka : (9<=ka)%nat -> loneAdmission (d3K ka 0 0 0) (@lin3h20_admt.firstAmount true ka).
Proof.
 intro K.
 pose proof (lin3h17_limit.origin_small ka 24 ltac:(lia) ltac:(lia)) as H.
 pose proof (lin3h20_admt.origin_digit ka ltac:(lia)) as D.
 exact (@lin3h20_adm.amount_adm true ka ltac:(lia) H D).
Qed.
Theorem top_adm ka : (9<=ka)%nat -> lin3h18_twelve.topAdmit ka.
Proof.
 intro K. unfold lin3h18_twelve.topAdmit. rewrite lin3h20_admt.amount_call. exact (top_amount ka K).
Qed.
End lin3h20_adm.

Module lin3ex6u_c_h22_values.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e93_sweep lin3h15_base lin3e41_tow lin3e288_reserve lin3e503_direct lin3e549_weight lin3e549_fee
 lin3e549_error lin3e549_field lin3e238_range lin3e554_factor lin3e40_l3 lin3e41_fin lin3e39_inst lin3e257_measured lin3e20_zone lin3e514_deficit
 lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h15_e504_band lin3h15_e505_survive lin3h17_e512_turn lin3h17_e515_fund
 lin3h17_e546_order lin3h17_e546_cut lin3h17_e546_gate lin3h17_e549_bounds lin3e522_exact lin3h22_values.
Local Open Scope nat_scope.
Local Opaque kap2K due lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Local Open Scope Z_scope.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation refund_rich := (@lin3h18_call.refund_rich LINE_).
Local Opaque lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged.
Lemma call_mass ka u : (7<=ka)%nat -> rootLimit ka (4*S (S u)+3) ->
 vL lam3 (kap3K ka) (amountAt ka u)=factor (upperP ka) lam2*vL lam2 (kap2K ka) (lin3h20_admt.core0 ka u).
Proof.
 intros K L. assert (K6:(6<=ka)%nat) by lia.
 assert (E:amountAt ka u=toRow (lowD ka 3) (nextCore (lowD ka 3) (lin3h20_admt.core0 ka u)) (paidGap (lowD ka 3) (lin3h20_admt.core0 ka u))).
 { rewrite <-(lin3h20_admt.core0_next ka u),<-(lin3h20_admt.refund_core ka u K6). exact (lin3h20_admt.amount_row ka (S u) (refund ka (2*u+2)) K6). }
 assert (R:rich (upperP ka) (paidGap (lowD ka 3) (lin3h20_admt.core0 ka u))).
 { rewrite <-(lin3h20_admt.refund_core ka u K6). apply (refund_rich ka (2*u+2) K).
   exact (prior_limit ka (2*(2*u+2)+3) (4*S (S u)+3) K6 ltac:(lia) L). }
 pose proof (lin3h20_admt.root_ready_cycle ka u _ K6 L R) as C.
 pose proof (ordinary_mass _ _ _ C (lin3e551_gap.restored_token _ _ R)) as M.
 rewrite <-E,lin3e578_head.as_upper in M. exact M.
Qed.
Lemma value_band ka v c : (7<=ka)%nat -> rootLimit ka 40 ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)) ->
 wt 0<=c<=wt 4 -> lo3K ka<=v<=M3K ka.
Proof.
 intros K H E [C0 C4]. assert (K6:(6<=ka)%nat) by lia.
 pose proof (lin3h20_adm.amount_band ka K (prior_limit ka 24 40 K6 ltac:(lia) H)) as [Lo _].
 pose proof (lin3h20_adm.amount_mass ka K (prior_limit ka 11 40 K6 ltac:(lia) H)) as MA.
 rewrite core_mass in MA by exact K6.
 pose proof (third_range ka _ ltac:(lia) (core_tiny_at ka 4 K6 H)) as [[_ Hi] _].
 pose proof (third_range ka _ ltac:(lia) (lin3h20_admt.core_tiny ka K6 (prior_limit ka 24 40 K6 ltac:(lia) H))) as [_ P0].
 rewrite <-(lin3h20_adm.amount_exact ka K (prior_limit ka 11 40 K6 ltac:(lia) H)),MA in P0.
 pose proof (triple_factor ka (lin3h20_admt.core0 ka 4) ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,core_mass in T by exact K6.
 pose proof lam3_ge as G. pose proof (wt_pos 0) as W0.
 revert E MA T P0. generalize (vL lam2 (kap2K ka) (due ka 0)). generalize (factor (upperP ka) lam2).
 intros f m E MA T P0.
 assert (Y:0<=f*m).
 { replace (f*(wt 0*m)) with (wt 0*(f*m)) in P0 by ring. exact (proj1 (Z.mul_nonneg_cancel_l _ _ W0) P0). }
 replace (f*(c*m)) with (c*(f*m)) in E by ring. replace (f*(wt 0*m)) with (wt 0*(f*m)) in MA by ring.
 replace (f*(wt 4*m)) with (wt 4*(f*m)) in T by ring.
 pose proof (Z.mul_le_mono_nonneg_r _ _ _ Y C0) as A0. pose proof (Z.mul_le_mono_nonneg_r _ _ _ Y C4) as A4.
 rewrite <-E in A0,A4. rewrite <-MA in A0. rewrite <-T in A4. unfold vL in A0,A4.
 split.
 - apply (Z.le_trans _ _ _ Lo). apply (Z.mul_le_mono_pos_l _ _ (lam3-1));lia.
 - apply (fun X=>Z.le_trans _ _ _ X Hi). apply (Z.mul_le_mono_pos_l _ _ (lam3-1));lia.
Qed.
Theorem value_tests ka v c : (7<=ka)%nat -> rootLimit ka 40 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)) ->
 wt 0<=c<=wt 4 -> lin3x17_row.occurs c ->
 lo3K ka<=v<=M3K ka /\ upper_land (upstairs ka) (Z.to_N v) /\
 merge_test (dP (d3K ka 0 0 0)) (dD0 (d3K ka 0 0 0)) v.
Proof.
 intros K H Hd E C Q.
 pose proof (value_band ka v c ltac:(lia) H E C) as Band.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (lin3x17_row.value_any ka v c ltac:(lia) E Q Band) as [Land Merge].
 split;[exact Band|]. split;[exact Land|exact Merge].
Qed.
Lemma amount_value ka u : (7<=ka)%nat -> rootLimit ka (4*S (S u)+3) ->
 vL lam3 (kap3K ka) (amountAt ka u)=factor (upperP ka) lam2*(wt u*vL lam2 (kap2K ka) (due ka 0)).
Proof. intros K L. rewrite (call_mass ka u K L),core_mass by lia. reflexivity. Qed.
Lemma mixed_value ka u : (7<=ka)%nat -> rootLimit ka (4*S (S (S u))+3) ->
 vL lam3 (kap3K ka) (4*amountAt ka (S u)-3*amountAt ka u)=
 factor (upperP ka) lam2*((4*wt (S u)-3*wt u)*vL lam2 (kap2K ka) (due ka 0)).
Proof.
 intros K L. pose proof (amount_value ka (S u) K L) as A.
 pose proof (amount_value ka u K (prior_limit ka (4*S (S u)+3) (4*S (S (S u))+3) ltac:(lia) ltac:(lia) L)) as B.
 unfold vL in *. lia.
Qed.
End Line.
End lin3ex6u_c_h22_values.

Module lin3h20_cycle.
Import Znumtheory Zpow_facts lin3e38_fin lin3e223_place lin3e512_turn lin3e20_zone lin3e34_tr lin3e227_room lin3e288_class lin3e288_reserve
 lin3e255_tick lin3e42_fast lin3e525_tick lin3h13_zone lin3h15_base lin3h15_e505_step lin3h16_e512_turn lin3h17_e512_turn lin3h17_prefix lin3h18_touch.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Section Line.
Context {LINE_ : Line}.
Lemma start_funds ka d G : 3<=ka -> rich (upperP ka) G -> fundsAt ka (2*d) (startRow d G).
Proof.
 intros K R. change (B0of (upperP ka) (M2K ka)<=Z.of_N G)%Z.
 apply large_B0.
 - exact (regA_PL ka 1 ltac:(lia)).
 - exact (max_width _ (root_ok ka 0 0 0 ltac:(lia))).
 - unfold rich in R. lia.
Qed.
End Line.
Lemma tests_join P fn j k u m n a s g z b e h w b' e' h' w' :
 m=u+j -> n=j+k ->
 testActionsD P fn u j a s g z b e h w -> testActionsD P fn m k b e h w b' e' h' w' ->
 testActionsD P fn u n a s g z b' e' h' w'.
Proof. intros -> ->. apply tests_app. Qed.
Lemma call_amount ka D G : callAmount ka D G=
 further (upperP ka) (@lin3h15_e505_pay.exitPay true ka (2*D+3) (S (S D))) (@lin3h16_e507_seq.fee true ka D) (@lin3h16_e512_turn.far true ka D G).
Proof. reflexivity. Qed.
Definition rowAt ka (D:nat) (z:list lev) : list lev := @lin3h15_e505_step.line true ka (2*D+3) (@lin3h16_e512_turn.lastRow true ka D (@lin3h17_e512_turn.refund true ka (D-2))) z.
Import Znumtheory Zpow_facts lin3e512_turn lin3e505_clock lin3h15_e525_depth lin3h16_e512_turn lin3h17_e527_four lin3h17_e546_gate lin3h18_cycle.
Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation priced_bills := (@lin3x03_u_e595_bills.priced_bills LINE_).
Lemma start_three ka d G z :
 6<=ka -> rootLimit ka (2*d+3) -> ordinary (2*d) (startRow d G) -> rich (upperP ka) G ->
 bills ka (2*d) 3 (line ka (2*d) (startRow d G) z) (line ka (2*d+3) (lastRow ka d G) z) /\
 rowReady ka d G.
Proof.
 intros K H O R.
 destruct (priced_bills ka (2*d) 3 _ z _ z K H O (start_funds ka d G ltac:(lia) R) (three_calls ka d G z)) as (B & O' & F').
 exact (conj B (conj R (conj O' F'))).
Qed.
End Line.
Import lin3e227_relay lin3e20_zone lin3e520_gaps lin3h13_zone lin3h17_e512_turn lin3h17_limit lin3h18_twelve.
Local Opaque balanceAt.
Lemma twentyseven_bills ka (tok:nat) (z1 z2 z3:list lev) :
 9<=ka ->
 Rise (Pnx (upperP ka)) (callAmount ka 6 (@lin3h17_e512_turn.refund true ka 4)) (fresh tok) z1 ->
 Rise (Pnx (upperP ka)) (callAmount ka 8 (@lin3h17_e512_turn.refund true ka 6)) z1 z2 ->
 Rise (Pnx (upperP ka)) (callAmount ka 10 (@lin3h17_e512_turn.refund true ka 8)) z2 z3 ->
 @bills true ka 12 3 (twelveZone ka tok) (rowAt ka 6 (fresh tok)) /\
 @bills true ka 15 4 (rowAt ka 6 (fresh tok)) (rowAt ka 8 z1) /\
 @bills true ka 19 4 (rowAt ka 8 z1) (rowAt ka 10 z2) /\
 @bills true ka 23 4 (rowAt ka 10 z2) (rowAt ka 12 z3).
Proof.
 intros K R1 R2 R3.

 pose proof (@lin3h18_call.refund_rich true ka 4 ltac:(lia) (origin_small ka (2*4+3) ltac:(lia) ltac:(lia))) as Ri.
 rewrite call_amount in R1,R2,R3.
 destruct (@lin3h20_cycle.start_three true ka 6 _ (fresh tok) ltac:(lia) (origin_small ka (2*6+3) ltac:(lia) ltac:(lia))
   ltac:(split;reflexivity) Ri) as (B0 & Y0).
 destruct (@lin3h18_cycle.cycle_rise true ka 6 _ _ z1 ltac:(lia) (origin_small ka (2*6+7) ltac:(lia) ltac:(lia)) Y0 R1) as (B1 & Y1).
 replace (6+2) with 8 in B1,Y1 by reflexivity.
 destruct (@lin3h18_cycle.cycle_rise true ka 8 _ _ z2 ltac:(lia) (origin_small ka (2*8+7) ltac:(lia) ltac:(lia)) Y1 R2) as (B2 & Y2).
 replace (8+2) with 10 in B2,Y2 by reflexivity.
 destruct (@lin3h18_cycle.cycle_rise true ka 10 _ _ z3 ltac:(clear - K;lia) (origin_small ka (2*10+7) ltac:(clear - K;lia) ltac:(clear;lia)) Y2 R3) as (B3 & _).
 replace (10+2) with 12 in B3 by reflexivity.
 replace (2*6) with 12 in B0 by reflexivity. replace (2*6+3) with 15 in B0,B1 by reflexivity.
 replace (2*6+7) with 19 in B1 by reflexivity. replace (2*8+3) with 19 in B2 by reflexivity.
 replace (2*8+7) with 23 in B2 by reflexivity. replace (2*10+3) with 23 in B3 by reflexivity.
 replace (2*10+7) with 27 in B3 by reflexivity.
 unfold twelveZone,rowAt.
 replace (6-2) with 4 by reflexivity. replace (8-2) with 6 by reflexivity.
 replace (10-2) with 8 by reflexivity. replace (12-2) with 10 by reflexivity.
 replace (2*6+3) with 15 by reflexivity. replace (2*8+3) with 19 by reflexivity.
 replace (2*10+3) with 23 by reflexivity. replace (2*12+3) with 27 by reflexivity.
 exact (conj B0 (conj B1 (conj B2 B3))).
Qed.
Theorem twentyseven_tests ka (tok:nat) (z1 z2 z3:list lev) (a:bool) (s g:nat) :
 9<=ka ->
 Rise (Pnx (upperP ka)) (callAmount ka 6 (@lin3h17_e512_turn.refund true ka 4)) (fresh tok) z1 ->
 Rise (Pnx (upperP ka)) (callAmount ka 8 (@lin3h17_e512_turn.refund true ka 6)) z1 z2 ->
 Rise (Pnx (upperP ka)) (callAmount ka 10 (@lin3h17_e512_turn.refund true ka 8)) z2 z3 ->
 testActionsD (upperP ka) (fun J=>balanceAt ka (17+8*J) (2+2*J)) 12 15 a s g (twelveZone ka tok) a s g (rowAt ka 12 z3).
Proof.
 intros K R1 R2 R3. destruct (twentyseven_bills ka tok z1 z2 z3 K R1 R2 R3) as (B0 & B1 & B2 & B3).
 pose proof (bills_testsF ka 3 12 _ _ a s g B0) as T0.
 pose proof (bills_testsF ka 4 15 _ _ a s g B1) as T1.
 pose proof (bills_testsF ka 4 19 _ _ a s g B2) as T2.
 pose proof (bills_testsF ka 4 23 _ _ a s g B3) as T3.
 pose proof (tests_join _ _ 3 4 12 15 7 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl T0 T1) as U1.
 pose proof (tests_join _ _ 7 4 12 19 11 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl U1 T2) as U2.
 exact (tests_join _ _ 11 4 12 23 15 _ _ _ _ _ _ _ _ _ _ _ _ eq_refl eq_refl U2 T3).
Qed.
End lin3h20_cycle.

Module lin3i36_line.
Import Znumtheory Zpow_facts lin3e221_loop lin3e223_place lin3h05_origin lin3e41_tow lin3e20_zone lin3e34_tr lin3h15_e505_step lin3h16_e512_turn
 lin3h17_e512_turn lin3h17_e546_gate lin3h18_touch lin3h18_cycle lin3h20_cycle.
Local Open Scope nat_scope.
Local Notation lv := lin3e34_tr.lvOf.
Local Notation freeAtT := lin3h07_young.freeAtT.
Local Opaque lin3e227_relay.balanceAt.
Section Line.
Variable (n:nat).
Local Notation ka := (level n).
Local Notation up := (upperP (level n)).
Local Notation rfd D := (@lin3h17_e512_turn.refund true (level n) D).
Definition callV (FbN:N) : lin3e636_ports.visitState :=
 fun R u z c => freeAtT n FbN R (2*(2*u+4)+3) (rowAt ka (2*u+4) z) c /\ @rowReady true ka (2*u+4) (rfd (2*u+4-2)).
Definition callG (u:nat) : Z := callAmount ka (2*u+4) (rfd (2*u+4-2)).
Lemma call_flexible (FbN:N) : lin3e666_tail.flexible (Pnx up) (callV FbN).
Proof.
 intros R j z c T w [H Y] E. split;[|exact Y].
 unfold rowAt,lin3h15_e505_step.line in *. rewrite (@lin3h16_e512_turn.last_shape true) in *.
 cbn [lin3h15_e505_step.frame] in *.
 unfold lin3h07_young.freeAtT,lin3e20_zone.denZ in *. cbv zeta in *.
 cbn [lin3e20_zone.runsZ lv lin3e34_tr.lvOf] in *. rewrite <-E. exact H.
Qed.
End Line.
Definition botDate (l:lin3h53_stack.rowsT) (hTop:nat) : nat :=
 match l with [] => hTop | (_,_,h)::_ => lin3e565_seed.thirdDate h end.
Fixpoint aligned (l:lin3h53_stack.rowsT) (hTop:nat) : Prop :=
 match l with [] => True | (_,_,h)::l' => h=botDate l' hTop /\ aligned l' hTop end.
Fixpoint rowsOf (l:lin3h53_stack.rowsT) : list (ldat*Z) :=
 match l with [] => [] | (d,r,_)::l' => (d,r)::rowsOf l' end.
Theorem stack_state (l:lin3h53_stack.rowsT) : forall (A:lin3e636_ports.visitState) R z t c hTop,
 aligned l hTop -> lin3h53_stack.stackOver l z t -> A R (botDate l hTop) z c ->
 lin3i36_visit.stackV A (rowsOf l) R hTop t c.
Proof.
 induction l as [|[[d r] h] l IH];intros A R z t c hTop Al St H.
 - cbn in St. subst z. exact H.
 - destruct Al as [Eh Al]. destruct St as (y & O & St). cbn [rowsOf lin3i36_visit.stackV].
   apply (IH _ R y t c hTop Al St). exists z. rewrite <-Eh. exact (conj O H).
Qed.
End lin3i36_line.

Module lin3h56_root.
Import lin3e257_budget lin3e526_scan lin3e525_pass lin3e255_tick lin3h15_e504_class lin3h17_e546_all Znumtheory Zpow_facts lin3e213_train
 lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3h07_free lin3h09_side lin3h12_route lin3e505_clock lin3h15_base lin3h15_e504_hist
 lin3h15_e505_step lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3e233_train lin3e41_tow lin3e20_zone lin3e279_rows lin3h09_down
 lin3h13_price lin3h14_open lin3e525_tick lin3e257_gate lin3e259_index lin3h15_e505_pay lin3h16_e507_seq lin3h17_e515_fund lin3h17_e546_gate
 lin3h17_e546_cut lin3h17_e557_band lin3h18_cycle lin3h13_start lin3h52_root lin3h52_chain lin3h56_fact.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt exitPay due.
Local Transparent outR lin3e530_ledger.inputAt lin3e257_exit.exitR.
Lemma fact_cases c P r a j t : (j<=c -> stateFact c P r a j t) -> stateFact c P r a j t.
Proof.
 intro H. split.
 - intros Ea d ds row ss p E1 E2 E3 SP Sc Cap.
   refine (proj1 (H _) Ea d ds row ss p E1 E2 E3 SP Sc Cap). unfold lin3e233_train.z3 in Cap. lia.
 - intros Ea ds ss C x v p E1 E2 Dr Sc Rg X0 X1 Cap.
   refine (proj2 (H _) Ea ds ss C x v p E1 E2 Dr Sc Rg X0 X1 Cap). unfold lin3e242_limit.finalSize in Cap. lia.
Qed.
Theorem far_factD n Fb tail Q a s g z mid c :
 let ka:=level n in
 (Q<first_dateO true ka -> 1<=Q) -> roomAtO true n Q ->
 (forall e, s+2<=e<=c -> (32*p4 e<=Z.of_nat g)%Z) ->
 irrFar n Fb a s g tail Q z mid ->
 stateFact c (upperP ka) (lineT ka Q) a s z.
Proof.
 intros ka Young Room Pay Far. split.
 - intros -> d ds row ss p -> -> E H Sc Cap.
   set (f0:=3+lin3e233_train.z3 (lin3e279_rows.child_size (d::ds)) p) in *.
   assert (L:S (S p)<f0) by (unfold f0,lin3e233_train.z3;lia).
   pose proof (Pay f0 ltac:(unfold f0,lin3e233_train.z3 in *;lia)) as Pay2.
   pose proof (lin3h09_down.paidG_eq p) as Pd. assert (Mo:=lin3h12_route.four_le p f0 ltac:(clear - L;lia)).
   pose proof (four_pos f0) as Po.
   assert (Paid:lin3h09_down.paidG p<=g) by (clear - Pd Mo Po Pay2;lia).
   assert (High:(16*p4 f0<=Z.of_nat g)%Z) by (clear - Po Pay2;lia).
   exact (proj1 (lin3h13_price.exit_priced n Fb Q d ds row ss mid p g tail E Sc Paid High Young Room H Far)).
 - intros -> ds ss C x v p -> -> Dr Sc Rg X0 X1 Cap.
   pose proof (Pay (lin3e242_limit.finalSize (PEof C) p) ltac:(unfold lin3e242_limit.finalSize,PEof in *;lia)) as Pay2.
   pose proof (lin3h12_token.frozen_cap n Fb false (S p) g tail Q ds ss C x v mid p Rg X0 X1 Sc Dr Far) as Hi.
   destruct Far as (F & R & Side & Free).
   destruct (lin3h09_frozen.frozen_round n Fb R Q ds ss C x v mid p g tail Young Room Sc Pay2 F Dr Side Free)
     as (y & b & T & dst & (Ye & Yv) & _).
   cbv zeta in Hi. rewrite <-Ye in Hi |- *.
   exact (lin3h13_price.band_frozen (S (p+PEof C)) (lin3e242_limit.finalSize (PEof C) p) (Z.of_nat y) eq_refl Yv Hi).
Qed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Line.
Context {LINE_ : Line}.
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation root_outD := (@lin3h52_root.root_outD LINE_).
Lemma fact_tick ka Q m G g gf c a p z :
 let v:fields:=(m,G,Some g,Some gf) in
 6<=ka -> rootLimit ka Q -> ordinary Q v -> fundsAt ka Q v ->
 (exists i j k, enough (root ka i j k) (exitPay ka Q m) g gf) ->
 stateFact c (upperP ka) (due ka Q) a p (line ka Q v z) ->
 stateFact c (Pnx (upperP ka)) (further (upperP ka) (exitPay ka Q m) g gf) a p z.
Proof.
 intros v K H O B (i & j & k & Pay). unfold v in *. clear v.
 pose proof (old_enough Q _ O) as M. change (m<=Q) in M.
 apply (proj1 (limit_iff _ _ K)) in H.
 pose proof (proj2 O) as X. change (m=markerAt 2 Q) in X. rewrite <-X in H.
 destruct (all_dates _ _ _ _ _ _ K H O) as [L F].
 assert (P4:4<=upperP ka) by (unfold upperP,Pnx;lia).
 assert (W:budgeted (root ka i j k) (due ka Q) (writes ka Q m))
   by exact (conj (root_ok ka i j k ltac:(lia)) (conj P4 (lower_tested _ _ _ _ _ P4 L))).
 set (rs:=writes ka Q m) in *.
 assert (Y:lastPaid (upperP ka) (due ka Q) rs=exitPay ka Q m) by exact (last_out _ _ _ K M).
 destruct B as (E & B). subst G.
 assert (Len:length rs=m) by (unfold rs,writes;rewrite map_length,seq_length;reflexivity).
 rewrite <-Y in F,Pay |- *.
 assert (S1:scanned (root ka i j k) (due ka Q) rs).
 { split;[exact W|]. split;[exact F|].
   change (dP (root ka i j k)) with (upperP ka). rewrite Len,Y. exact (root_outD ka Q i j k m). }
 pose proof (transfer_factD c (root ka i j k) (due ka Q) rs g gf a p z S1 B
   (lin3e583_call.prior_pay _ _ _ _ Pay)) as R.
 change (dP (root ka i j k)) with (upperP ka) in R. intro A. apply R.
 exact A.
Qed.
End Line.
Import lin3h12_route lin3e20_zone.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Notation root_chainD := (@lin3h52_chain.root_chainD LINE_).
Lemma fact_lift ka D G c a p z :
 7<=ka -> rootLimit ka (2*D+3) -> rowReady ka D G ->
 stateFact c (upperP ka) (due ka (2*D+3)) a p (line ka (2*D+3) (lastRow ka D G) z) ->
 stateFact c (Pnx (upperP ka)) (further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D G)) a p z.
Proof.
 intros K H3 (F & O & B). assert (K6:6<=ka) by lia.
 destruct (regular_gate ka D G K (at_four ka D K6 H3) F) as (_ & h0 & Pay).
 rewrite <-far_save in Pay.
 revert O B. rewrite last_shape. intros O B.
 exact (fact_tick ka (2*D+3) (S (S D)) _ (fee ka D) (far ka D G) c a p z K6 H3 O B
   (ex_intro _ h0 (ex_intro _ h0 (ex_intro _ 3 Pay)))).
Qed.
Theorem cover_rootD ka c N M D u (fn:nat->Z) a p y z :
 7<=ka -> 2<=D ->
 rootLimit ka (2*(D+2*M)+3) -> rowReady ka D (refund ka (D-2)) ->
 (forall k, k<=M -> fn (u+k)=amtD ka (D+2*k)) -> 2*D+3+4*M<N ->
 coveredD c (upperP ka) (due ka) N (2*D+3) a p y (rowD ka D z) ->
 coveredD c (Pnx (upperP ka)) fn (u+M) u a p y z.
Proof.
 intros K D2 H Y E HN C q a1 j g t L U. assert (K6:6<=ka) by lia.
 destruct (root_chainD ka q D u fn a p y z a1 j g t K D2
   (prior_limit ka (2*(D+2*q)+3) (2*(D+2*M)+3) K6 ltac:(lia) H) Y (fun k Hk=>E k ltac:(lia)) U) as (A & Y2).
 pose proof (C (4*q) a1 j g _ ltac:(lia) A) as Z0.
 rewrite (E q ltac:(lia)),amtD_eq.
 apply (fact_lift ka (D+2*q) (refund ka (D+2*q-2)) c a1 j t K
   (prior_limit ka (2*(D+2*q)+3) (2*(D+2*M)+3) K6 ltac:(lia) H) Y2).
 rewrite rowD_eq in Z0. replace (2*D+3+4*q) with (2*(D+2*q)+3) in Z0 by lia. exact Z0.
Qed.
End Line.
End lin3h56_root.

Module lin3ex6_early.
Import Znumtheory Zpow_facts lin3e213_train lin3e221_loop lin3e93_sweep lin3e223_place lin3h05_origin lin3h07_free lin3h09_side lin3h12_route
 lin3h14_open lin3h13_start lin3h56_fact lin3h56_root.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3h15_e505_pay.exitPay lin3h15_e504_hist.due.
Local Transparent lin3e257_gate.outR lin3e530_ledger.inputAt lin3e257_exit.exitR.
Theorem far_coveredD n Fb tail Q N a s g z mid c :
 let ka:=level n in
 (1<=Q)%nat -> roomAtO true n N ->
 (38*p4 c<=Z.of_nat g)%Z ->
 irrFar n Fb a s g tail Q z mid ->
 coveredD c (upperP ka) (fun J=>lineT ka J) N Q a s g z.
Proof.
 intros ka Yg Room Res Far q a1 j g1 t L A. apply fact_cases. intro Jc.
 destruct (scheduleY n Fb tail q Q a s g z a1 j g1 t mid ltac:(fold ka;pose proof I;lia)
   ltac:(intro Hq;apply (earlier_roomO true n (Q+q-1) N);[lia|exact Room]) A
   ltac:(pose proof (lin3h12_route.four_le j c Jc);lia) Far) as (dst & _ & Far2 & Lo & Hi).
 apply (far_factD n Fb tail (Q+q) a1 j g1 t dst c ltac:(fold ka;pose proof I;lia)
   (earlier_roomO true n (Q+q) N ltac:(lia) Room));[|exact Far2].
 intros e He.
 pose proof (lin3h12_route.four_lt j (S j) ltac:(lia)) as M1.
 pose proof (lin3h12_route.four_le (S (S j)) e ltac:(lia)) as M2.
 pose proof (lin3h12_route.four_lt (S j) (S (S j)) ltac:(lia)) as M3.
 pose proof (lin3h12_route.four_le e c ltac:(lia)) as M4.
 pose proof (four_pos j). lia.
Qed.
End lin3ex6_early.

Module lin3i32_tok.
Import lin3e20_zone lin3e229_hit lin3e230_cost lin3e41_tow lin3e42_fast lin3e34_tr lin3e288_class lin3e525_tick lin3e526_scan lin3e551_read
 lin3e558_quiet lin3e565_seed lin3e566_stream lin3e570_row lin3e570_quiet lin3e570_slots lin3e570_lift lin3e570_ready lin3e570_block lin3e570_chain
 lin3e566_core lin3e257_budget lin3e258_forecast lin3e274_return lin3e281_clear lin3e280_gap lin3e582_tick lin3e582_route lin3e582_child lin3e582_flow
 lin3e582_path lin3e552_scan lin3e561_cash lin3e583_lift lin3e583_block lin3e93_sweep lin3h50_lift lin3h53_stack.
Local Notation routeActionsD := lin3h12_route.routeActionsD.
Local Notation shortPath := lin3e582_path.shortPath.
Local Notation child_size := lin3e279_rows.child_size.
Local Notation cleared := lin3e281_clear.cleared.
Definition exitTok (P:nat) (r:Z) (j:nat) (z:list lev) (wf:N->list lev) : Prop :=
 exists d ds row ss, dP d=P /\ shortPath d ds row ss r /\ child_size (d::ds)=j /\
  z=zoneT (d::ds) (row::ss) [] /\ forall a, wf a=zoneT (d::ds) (cleared (d::ds) (row::ss) r a) [].
Lemma tok_top d r rs x g gf :
 let P:=dP d in let s:lst:=(rs,sixGap P,Some g,Some gf) in
 5<=P -> scanned d r rs -> lastPaid P r rs=x -> (4100<=g)%N -> route P x g ->
 (4*hitValue P x (Z.of_N g)<=p4 (2*S P+2))%Z ->
 (0<=thirdGap P gf /\ 2*thirdGap P gf<p4 (S (Pnx P)))%Z ->
 exitTok P r (S (Pnx P)) [lvOf P s] (fun a=>[lvOf P (empty_row d r s a)]).
Proof.
 intros P s U B <- F J R [A D].
 unfold P in J,R. rewrite (proj2 (proj2 B)) in J,R.
 assert (T:shortPath d [] s [] r).
 { split;[|exact (conj U (conj R D))]. exact (conj B (conj (conj eq_refl F) (conj J A))). }
 exists d,(@nil ldat),s,(@nil lst). split;[reflexivity|]. split;[exact T|]. split;[reflexivity|]. split;[reflexivity|].
 intro a. reflexivity.
Qed.
Lemma tok_transfer d r rs g gf j z wf :
 let P:=dP d in let s:lst:=(rs,sixGap P,Some g,Some gf) in
 scanned d r rs -> (4100<=g)%N -> reserved d (lastPaid P r rs) g gf ->
 exitTok (Pnx P) (further P (lastPaid P r rs) g gf) j z wf ->
 exitTok P r j (lvOf P s::z) (fun a=>lvOf P (afterCarry P r rs g)::wf a).
Proof.
 intros P s S1 J Pay (f & ds & row & ss & D & S0 & Ej & Ez & Ew).
 assert (C:readyRow d r rs (sixGap P) g gf).
 { split;[exact S1|]. split;[exact (conj eq_refl J)|].
   rewrite <-(proj2 (proj2 S1)). exact (conj (proj1 Pay) (proj1 (proj2 Pay))). }
 destruct S1 as (B & F & L).
 assert (T:further P (lastPaid P r rs) g gf=forecast d r (brief s)).
 { unfold P,s. rewrite L. reflexivity. }
 assert (U:afterCarry P r rs g=empty_row d r s (coin d r s)).
 { unfold P,s,afterCarry. rewrite L. reflexivity. }
 exists d,(f::ds),s,(row::ss). split;[reflexivity|]. split.
 { rewrite T in S0. exact (conj C (conj D S0)). }
 split;[exact Ej|]. split;[rewrite Ez;reflexivity|].
 intro a. rewrite (Ew a),U,T. reflexivity.
Qed.
Lemma tok_four d r h G z t j wf (a:bool) (p y:nat) :
 RegA (dP d) -> h mod 4=1 -> routeGate d r h G -> emptySlots d r h G z t ->
 exitTok (Pnx (dP d)) (sentAt d r h G) j t wf ->
 exists s wf', routeActionsD (dP d) (rowIn d r) h 3 a p y z a p y s /\
   exitTok (dP d) (rowIn d r (h+3)) j s wf' /\
   forall x, emptySlots d r (h+4) (keptAt d r h) (wf' x) (wf x).
Proof.
 intros R H (F & L & B) (A & E & T) V.
 destruct (row_three d r h G z a p (fun u U=>F u ltac:(lia)) A E) as (s & W & J & Y & D).
 rewrite (row_slots d r h G H) in D.
 pose proof (row_view _ _ _ _ _ _ _ J D) as Z0. rewrite Y,T in Z0.
 assert (C:(4100<=feeAt d r h)%N).
 { pose proof (proj2 J) as O. rewrite Z0 in O. apply read_stock in O. exact (proj2 O). }
 pose proof (row_slots_paid d r (h+3) (F (h+3) ltac:(lia))) as Q.
 pose proof (proj1 (proj2 (proj1 (proj1 Q)))) as M.
 pose proof (proj1 (price_position d r (h+3) M)) as LP.
 pose proof (max_width d (proj1 (proj1 Q))) as MW.
 pose proof (credited _ _ _ (proj1 Q)) as J0.
 unfold sentAt in V. rewrite <-LP in L,V.
 pose proof (return_reserve (dP d) (dM d) _ (feeAt d r h) R MW J0 (proj1 (proj2 L))) as Z1.
 assert (Dd:reserved d (lastPaid (dP d) (rowIn d r (h+3)) (rowList d r (h+3))) (feeAt d r h) (savedAt d r h G))
   by exact (conj L (conj B Z1)).
 pose proof (tok_transfer d _ _ _ _ j t wf Q C Dd V) as U.
 rewrite <-Z0 in U.
 exists s. eexists. split;[exact (proj2 (rows_still _ _ _ _ _ _ _ _ _ y W))|]. split;[exact U|].
 intro x. replace (h+4) with (S (h+3)) by lia.
 assert (O1:observed (dP d) (rowIn d r (h+3)) s
   (lvOf (dP d) (afterCarry (dP d) (rowIn d r (h+3)) (rowList d r (h+3)) (feeAt d r h))::wf x)).
 { rewrite Z0. eapply keeping;[reflexivity|exact (proj1 Q)]. }
 pose proof (route_stock d _ _ _ _ (wf x) Dd) as K.
 pose proof (hold_row _ _ _ _ _ M J O1 K) as I0.
 split;[exact I0|]. split;[|reflexivity].
 apply (row_clock _ _ _ _ _ I0). eexists. unfold afterCarry,keptAt. rewrite visible_row,<-LP. reflexivity.
Qed.
Lemma tok_one d r h z t j wf (a:bool) (p y:nat) :
 RegA (dP d) -> (forall i,i<=S h -> routePaid d r i) ->
 overRow d r h z t ->
 exitTok (Pnx (dP d)) (childClock d r h) j t wf ->
 exists s wf', routeActionsD (dP d) (rowIn d r) (thirdDate h) 3 a p y z a p y s /\
   exitTok (dP d) (rowIn d r (thirdDate h+3)) j s wf' /\
   forall x, overRow d r (S h) (wf' x) (wf x).
Proof.
 intros R F T V. unfold overRow in *.
 replace (thirdDate (S h)) with (thirdDate h+4) by (unfold thirdDate;lia).
 replace (thirdDate h) with (localDate (S h)) in * by (unfold thirdDate,localDate;lia).
 rewrite <-(route_sent d r h R F) in V.
 destruct (tok_four d r (localDate (S h)) (rowGap d r h) z t j wf a p y R
   ltac:(unfold localDate;symmetry;apply (Nat.mod_unique _ _ (2+h));lia)
   (route_gate d r h R (F h ltac:(lia)) (F (S h) ltac:(lia))) T V) as (s & wf' & A & B & E).
 exists s,wf'. split;[exact A|]. split;[exact B|].
 intro x. rewrite <-kept_gap by exact (proj1 (proj2 (route_lv _ _ _ (F h ltac:(lia))))). exact (E x).
Qed.
Lemma botU_moved (l:rowsT) u0 k : botU (moved l k) (u0+k)=botU l u0+cnt l k.
Proof.
 destruct l as [|[[d r] h] l'];[reflexivity|]. cbn [moved botU cnt]. unfold thirdDate. lia.
Qed.
Lemma botP_moved (l:rowsT) P0 k : botP (moved l k) P0=botP l P0.
Proof. destruct l as [|[[d r] h] l'];reflexivity. Qed.
Lemma botF_moved (l:rowsT) f0 k : botF (moved l k) f0=botF l f0.
Proof. destruct l as [|[[d r] h] l'];reflexivity. Qed.
Lemma cnt_moved (l:rowsT) k q : cnt (moved l k) q=cnt l q.
Proof. induction l as [|[[d r] h] l' IH];[reflexivity|]. cbn [moved cnt]. rewrite IH. reflexivity. Qed.
Lemma cnt_add (l:rowsT) k q : cnt l (k+q)=cnt l k+cnt l q.
Proof. rewrite !cnt_len. lia. Qed.
Lemma cnt_pos (l:rowsT) q : 1<=q -> 1<=cnt l q.
Proof. intro H. rewrite cnt_len. pose proof (Nat.pow_nonzero 4 (length l) ltac:(lia)). nia. Qed.
Lemma linked_moved (l:rowsT) P0 f0 u0 k q : linked l P0 f0 u0 (k+q) -> linked (moved l k) P0 f0 (u0+k) q.
Proof.
 induction l as [|[[d r] h] l' IH];[exact (fun x=>x)|].
 intros (RA & Pay & EP & Ein & Lk). cbn [moved linked].
 split;[exact RA|]. split.
 { intros i Hi. apply Pay. rewrite cnt_moved in Hi. rewrite cnt_add. lia. }
 split;[rewrite botP_moved;exact EP|]. split;[|exact (IH Lk)].
 intros i Hi. rewrite cnt_moved in Hi. rewrite botF_moved,botU_moved.
 replace (botU l' u0+cnt l' k+i) with (botU l' u0+(cnt l' k+i)) by lia.
 replace (h+cnt l' k+i) with (h+(cnt l' k+i)) by lia. apply Ein. rewrite cnt_add. lia.
Qed.
Lemma moved_moved (l:rowsT) k q : moved (moved l k) q=moved l (k+q).
Proof.
 induction l as [|[[d r] h] l' IH];[reflexivity|]. cbn [moved]. rewrite IH,cnt_moved,cnt_add. f_equal. f_equal. lia.
Qed.
Theorem tok_stack (l:rowsT) (a:bool) (p y:nat) : forall P0 f0 u0 j z t wf,
 linked l P0 f0 u0 1 -> stackOver l z t -> exitTok P0 (f0 u0) j t wf ->
 exists s wf', routeActionsD (botP l P0) (botF l f0) (botU l u0) (cnt l 1-1) a p y z a p y s /\
   exitTok (botP l P0) (botF l f0 (botU l u0+(cnt l 1-1))) j s wf' /\
   forall x, stackOver (moved l 1) (wf' x) (wf x).
Proof.
 induction l as [|[[d r] h] l' IH];intros P0 f0 u0 j z t wf Lk St V.
 - cbn [stackOver] in St. subst t. exists z,wf. cbn [botP botF botU cnt moved stackOver].
   split;[repeat split;reflexivity|]. split;[rewrite Nat.add_0_r;exact V|]. intro x. reflexivity.
 - destruct Lk as (RA & Pay & EP & Ein & Lk). destruct St as (y0 & O & St).
   destruct (IH P0 f0 u0 j y0 t wf Lk St V) as (s1 & wf1 & A1 & V1 & St1).
   pose proof (cnt_pos l' 1 (le_n _)) as C1. set (c1:=cnt l' 1-1) in *. assert (Ec:cnt l' 1=S c1) by (unfold c1;lia). clearbody c1.
   rewrite EP in A1,V1.
   pose proof (actions_shiftD _ _ (childClock d r) c1 _ h _ _ _ _ _ _ _ _
     (fun i Hi=>Ein i ltac:(lia)) A1) as A1'.
   destruct (route_chainD d r h c1 z y0 a p y a p y s1 RA (fun i Hi=>Pay i ltac:(lia)) O A1') as (w & A2 & O2).
   rewrite (Ein c1 ltac:(lia)) in V1.
   destruct (tok_one d r (h+c1) w s1 j wf1 a p y RA (fun i Hi=>Pay i ltac:(lia)) O2 V1) as (s & wf' & A3 & V3 & O3).
   exists s,wf'. cbn [botP botF botU cnt moved stackOver].
   replace (4*cnt l' 1-1) with (4*c1+3) by lia.
   split.
   { apply (lin3h12_route.actions_joinD _ _ (4*c1) _ 3 _ _ _ _ a p y w _ _ _ _ A2).
     replace (thirdDate h+4*c1) with (thirdDate (h+c1)) by (unfold thirdDate;lia). exact A3. }
   split.
   { replace (thirdDate h+(4*c1+3)) with (thirdDate (h+c1)+3) by (unfold thirdDate;lia). exact V3. }
   intro x. exists (wf1 x). split;[|exact (St1 x)].
   replace (h+cnt l' 1) with (S (h+c1)) by lia. exact (O3 x).
Qed.
End lin3i32_tok.

Module lin3i32_root.
Import lin3e257_div lin3e257_budget lin3e526_scan lin3e525_pass lin3e255_tick lin3h15_e504_class Znumtheory Zpow_facts lin3e223_place lin3h12_route
 lin3e512_turn lin3e505_clock lin3h15_base lin3h15_e504_hist lin3h15_e504_update lin3h15_e505_step lin3h15_e525_depth lin3h16_e511_scale
 lin3h16_e512_turn lin3h17_e512_turn lin3h17_e527_four lin3e41_tow lin3e20_zone lin3e34_tr lin3e525_tick lin3e257_gate lin3e259_index lin3e38_fin
 lin3h15_e505_pay lin3h15_e505_clock lin3h16_e507_seq lin3h17_e515_fund lin3h17_e546_gate lin3h17_e546_cut lin3h17_e557_band lin3h18_cycle
 lin3h52_root lin3i32_tok.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt exitPay due.
Local Transparent outR lin3e530_ledger.inputAt lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation root_outD := (@lin3h52_root.root_outD LINE_).
Theorem tok_tick ka Q m G g gf jc z wf :
 let v:fields:=(m,G,Some g,Some gf) in
 6<=ka -> rootLimit ka Q -> ordinary Q v -> fundsAt ka Q v ->
 (exists i j k, enough (root ka i j k) (exitPay ka Q m) g gf) ->
 exitTok (Pnx (upperP ka)) (further (upperP ka) (exitPay ka Q m) g gf) jc z wf ->
 fundsAt ka (S Q) (advance ka Q v) /\
 exitTok (upperP ka) (due ka Q) jc (line ka Q v z) (fun a=>line ka (S Q) (advance ka Q v) (wf a)).
Proof.
 intros v K H O B (i & j & k & Pay) A. unfold v in *. clear v.
 pose proof (old_enough Q _ O) as M. change (m<=Q) in M.
 apply (proj1 (limit_iff _ _ K)) in H.
 pose proof (proj2 O) as X. change (m=markerAt 2 Q) in X. rewrite <-X in H.
 destruct (all_dates _ _ _ _ _ _ K H O) as [L F].
 assert (P4:4<=upperP ka) by (unfold upperP,Pnx;lia).
 assert (W:budgeted (root ka i j k) (due ka Q) (writes ka Q m))
   by exact (conj (root_ok ka i j k ltac:(lia)) (conj P4 (lower_tested _ _ _ _ _ P4 L))).
 set (rs:=writes ka Q m) in *.
 assert (Y:lastPaid (upperP ka) (due ka Q) rs=exitPay ka Q m) by exact (last_out _ _ _ K M).
 destruct B as (E & B). subst G.
 split.
 { destruct Pay as (_ & _ & U & J).
   change (B0of (upperP ka) (M2K ka)<=token (upperP ka) (exitPay ka Q m) g-2)%Z in J.
   change (2<=token (upperP ka) (exitPay ka Q m) g)%Z in U.
   change (B0of (upperP ka) (M2K ka)<=Z.of_N (Z.to_N (token (upperP ka) (exitPay ka Q m) g)-2))%Z. lia. }
 assert (Len:length rs=m) by (unfold rs,writes;rewrite map_length,seq_length;reflexivity).
 rewrite <-Y in F,Pay,A.
 assert (S1:scanned (root ka i j k) (due ka Q) rs).
 { split;[exact W|]. split;[exact F|].
   change (dP (root ka i j k)) with (upperP ka). rewrite Len,Y. exact (root_outD ka Q i j k m). }
 pose proof (tok_transfer (root ka i j k) (due ka Q) rs g gf jc z wf S1 B
   (lin3e583_call.prior_pay _ _ _ _ Pay) A) as R.
 change (dP (root ka i j k)) with (upperP ka) in R.
 unfold afterCarry in R. rewrite Y in R. unfold rs in R. rewrite drop_row in R by assumption.
 exact R.
Qed.
End Line.
Import lin3h12_route lin3e512_turn lin3e505_clock lin3h15_e525_plan lin3h16_e512_turn lin3h17_e512_turn lin3e20_zone lin3h15_e505_clock.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Transparent lin3e257_gate.outR.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation at_four := (@lin3h17_e557_band.at_four LINE_).
Local Notation regular_gate := (@lin3h17_e595_range.regular_gate LINE_).
Local Notation restart_fields := (@lin3h17_e512_turn.restart_fields LINE_).
Local Notation three_calls := (@lin3h17_e527_four.three_calls LINE_).
Local Notation priced_bills := (@lin3x03_u_e595_bills.priced_bills LINE_).
Local Notation refund_rich := (@lin3h18_call.refund_rich LINE_).
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation bills_routeD := (@lin3h52_root.bills_routeD LINE_).
Theorem tok_root ka D G jc z wf :
 7<=ka -> rootLimit ka (2*D+7) -> rowReady ka D G ->
 exitTok (Pnx (upperP ka)) (further (upperP ka) (exitPay ka (2*D+3) (S (S D))) (fee ka D) (far ka D G)) jc z wf ->
 exitTok (upperP ka) (due ka (2*D+3)) jc (line ka (2*D+3) (lastRow ka D G) z)
   (fun a=>line ka (2*(D+2)) (startRow (D+2) (refund ka D)) (wf a)) /\
 (forall x (b:bool) (s g:nat), routeActionsD (upperP ka) (due ka) (2*(D+2)) 3 b s g
    (line ka (2*(D+2)) (startRow (D+2) (refund ka D)) (wf x)) b s g
    (line ka (2*D+7) (lastRow ka (D+2) (refund ka D)) (wf x))) /\
 rowReady ka (D+2) (refund ka D).
Proof.
 intros K H (F & O & B) R. assert (K6:6<=ka) by lia.
 assert (H3:rootLimit ka (2*D+3)) by exact (prior_limit ka (2*D+3) (2*D+7) K6 ltac:(lia) H).
 assert (H4:rootLimit ka (2*D+4)) by exact (prior_limit ka (2*D+4) (2*D+7) K6 ltac:(lia) H).
 destruct (regular_gate ka D G K (at_four ka D K6 H3) F) as (_ & h0 & Pay).
 rewrite <-far_save in Pay.
 pose proof (next_ordinary ka (2*D+3) _ O) as O1.
 revert O B O1. rewrite last_shape. intros O B O1.
 destruct (tok_tick ka (2*D+3) (S (S D)) _ (fee ka D) (far ka D G) jc z wf K6 H3 O B
   (ex_intro _ h0 (ex_intro _ h0 (ex_intro _ 3 Pay))) R) as (B1 & T1).
 assert (RF:advance ka (2*D+3) (S (S D),(6*lin3e0_fastphi.LpF (upperP ka))%N,Some (fee ka D),Some (far ka D G))=
   startRow (D+2) (refund ka D)).
 { rewrite <-last_shape,restart_fields. replace (D+2) with (S (S D)) by lia. reflexivity. }
 rewrite RF in B1,T1,O1.
 replace (S (2*D+3)) with (2*(D+2)) in B1,T1,O1 by lia.
 assert (Bl:forall x, exists T:bills ka (2*(D+2)) 3 (line ka (2*(D+2)) (startRow (D+2) (refund ka D)) (wf x))
      (line ka (2*D+7) (lastRow ka (D+2) (refund ka D)) (wf x)),
    ordinary (2*D+7) (lastRow ka (D+2) (refund ka D)) /\ fundsAt ka (2*D+7) (lastRow ka (D+2) (refund ka D))).
 { intro x. pose proof (three_calls ka (D+2) (refund ka D) (wf x)) as C.
   destruct (priced_bills ka (2*(D+2)) 3 _ (wf x) _ (wf x) K6
     ltac:(replace (2*(D+2)+3) with (2*D+7) by lia;exact H) O1 B1 C) as (T & O' & B').
   replace (2*(D+2)+3) with (2*D+7) in T,O',B' by lia. exists T. exact (conj O' B'). }
 split;[exact T1|]. split.
 - intros x b s g. destruct (Bl x) as (T & _). exact (bills_routeD ka 3 _ _ _ b s g T).
 - destruct (Bl 0%N) as (_ & O' & B').
   split;[exact (refund_rich ka D K H3)|].
   replace (2*(D+2)+3) with (2*D+7) by lia. exact (conj O' B').
Qed.
End Line.
End lin3i32_root.

Module lin3ex6u_c_h24_two.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e93_sweep lin3h15_base lin3e238_range lin3e554_guard lin3e524_pass lin3e40_l3 lin3e41_fin lin3e39_inst
 lin3e257_exit lin3e20_zone lin3e514_deficit lin3e223_place lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate
 lin3e525_tick lin3h22_values lin3h22_rises lin3e288_reserve lin3e271_full lin3h24_two.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K due exitR lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged hold ownOf keep save train_cost.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Lemma mass_sign ka : (7<=ka)%nat -> rootLimit ka 40 ->
 0<=factor (upperP ka) lam2*vL lam2 (kap2K ka) (due ka 0).
Proof.
 intros K H. assert (K6:(6<=ka)%nat) by lia.
 pose proof (lin3h20_adm.amount_mass ka K (prior_limit ka 11 40 K6 ltac:(lia) H)) as MA.
 rewrite core_mass in MA by exact K6.
 pose proof (third_range ka _ ltac:(lia) (lin3h20_admt.core_tiny ka K6 (prior_limit ka 24 40 K6 ltac:(lia) H))) as [_ P0].
 rewrite <-(lin3h20_adm.amount_exact ka K (prior_limit ka 11 40 K6 ltac:(lia) H)),MA in P0.
 pose proof (wt_pos 0) as W0. revert P0.
 generalize (vL lam2 (kap2K ka) (due ka 0)). generalize (factor (upperP ka) lam2). intros f m P0.
 replace (f*(wt 0*m)) with (wt 0*(f*m)) in P0 by ring. exact (proj1 (Z.mul_nonneg_cancel_l _ _ W0) P0).
Qed.
Lemma out_two ka : (7<=ka)%nat -> rootLimit ka (4*S (S 4)+3) ->
 let x2:=amountAt ka 2 in let x3:=amountAt ka 3 in let x4:=amountAt ka 4 in
 exitR lam3 (kap3K ka) x4 2=4*(4*x4-3*x3)-3*(4*x3-3*x2).
Proof.
 intros K H x2 x3 x4. assert (K6:(6<=ka)%nat) by lia.
 pose proof (lin3ex6u_c_h22_values.amount_value ka 4 K H) as A4.
 pose proof (lin3ex6u_c_h22_values.amount_value ka 3 K (prior_limit ka (4*S (S 3)+3)%nat (4*S (S 4)+3)%nat K6 ltac:(lia) H)) as A3.
 pose proof (lin3ex6u_c_h22_values.amount_value ka 2 K (prior_limit ka (4*S (S 2)+3)%nat (4*S (S 4)+3)%nat K6 ltac:(clear;lia) H)) as A2.
 fold x2 x3 x4 in A2,A3,A4. clearbody x2 x3 x4.
 apply (exit_two_alg lam3 (kap3K ka) x2 x3 x4 (factor (upperP ka) lam2*(wt 2*vL lam2 (kap2K ka) (due ka 0))) lam3_ge).
 - exact A2.
 - rewrite A3,(wt_step 2). ring.
 - rewrite A4,(wt_step 3),(wt_step 2). ring.
Qed.
Theorem three_states ka G : (7<=ka)%nat -> rootLimit ka 40 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 readyGap (d3K ka 0 0 0) ([],G,None,None) ->
 let C:=upstairs ka in let x1:=amountAt ka 1 in let x2:=amountAt ka 2 in let x3:=amountAt ka 3 in
 let b:=4*x2-3*x1 in let c:=4*x3-3*x2 in
 exists z1 z2,
  Rise C x1 [lvOf C ([],G,None,None)] z1 /\ Rise C x2 z1 z2 /\
  Rise C x3 z2 [lvOf C ([x3;c],sixGap C,Some (train_cost C b c),Some (save C G x1 b))] /\
  readyGap (d3K ka 0 0 0) ([x3;c],sixGap C,Some (train_cost C b c),Some (save C G x1 b)).
Proof.
 intros K H Hd G0 C x1 x2 x3 b c. assert (K6:(6<=ka)%nat) by lia. assert (K7:(7<=ka)%nat) by lia.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 assert (PL:forall Q, (Q<=40)%nat -> rootLimit ka Q) by (intros Q HQ;exact (prior_limit ka Q 40 K6 HQ H)).
 assert (WR:forall u, (u<=4)%nat -> wt 0<=wt u<=wt 4) by (intros u Hu;split;apply wt_mono;lia).
 destruct (lin3ex6u_c_h22_values.value_tests ka x1 (wt 1) K H Hd (lin3ex6u_c_h22_values.amount_value ka 1 K7 (PL (4*S (S 1)+3)%nat ltac:(lia))) (WR 1%nat ltac:(lia)) (lin3x17_row.occurs_wt 1))
   as (B1 & L1 & _).
 destruct (lin3ex6u_c_h22_values.value_tests ka x2 (wt 2) K H Hd (lin3ex6u_c_h22_values.amount_value ka 2 K7 (PL (4*S (S 2)+3)%nat ltac:(lia))) (WR 2%nat ltac:(lia)) (lin3x17_row.occurs_wt 2))
   as (B2 & L2 & _).
 destruct (lin3ex6u_c_h22_values.value_tests ka x3 (wt 3) K H Hd (lin3ex6u_c_h22_values.amount_value ka 3 K7 (PL (4*S (S 3)+3)%nat ltac:(clear - Hd;lia))) (WR 3%nat ltac:(clear - Hd;lia)) (lin3x17_row.occurs_wt 3))
   as (B3 & L3 & _).
 destruct (lin3ex6u_c_h22_values.value_tests ka (4*x2-3*x1) _ K H Hd (lin3ex6u_c_h22_values.mixed_value ka 1 K7 (PL (4*S (S (S 1))+3)%nat ltac:(lia))) (mixed_range 1 ltac:(lia)) (lin3x17_row.occurs_mixed 1))
   as (B12 & L12 & M12).
 destruct (lin3ex6u_c_h22_values.value_tests ka (4*x3-3*x2) _ K H Hd (lin3ex6u_c_h22_values.mixed_value ka 2 K7 (PL (4*S (S (S 2))+3)%nat ltac:(lia))) (mixed_range 2 ltac:(lia)) (lin3x17_row.occurs_mixed 2))
   as (B23 & L23 & _).
 set (d:=d3K ka 0 0 0) in *.
 assert (T:forall r rs, allowedG (upstairs ka) (lo3K ka) (M3K ka) r rs -> budgeted d r rs).
 { intros r rs A. split;[exact (lvg3_T ka ltac:(lia))|]. split;[exact H4|].
   exact (proj2 (test_equiv _ _ _ _ _ H4) A). }
 assert (T1:budgeted d x1 []).
 { apply T. split;[constructor|]. rewrite newL_none. constructor;[exact (conj B1 L1)|constructor]. }
 assert (T2:budgeted d x2 [x1]).
 { apply T. split;[constructor;[exact B1|constructor]|]. rewrite newL_one.
   constructor;[exact (conj B2 L2)|]. constructor;[exact (conj B12 L12)|constructor]. }
 assert (T3:budgeted d x3 [x2]).
 { apply T. split;[constructor;[exact B2|constructor]|]. rewrite newL_one.
   constructor;[exact (conj B3 L3)|]. constructor;[exact (conj B23 L23)|constructor]. }
 destruct (place_first d x1 G [] T1 G0) as (R1 & G1).
 destruct (merge_second d x2 x1 _ [] T2 G1 M12) as (R2 & G2).
 destruct (place_third d x3 x2 _ _ [] T3 G2) as (R3 & G3).
 exists [lvOf C ([x1],sixGap C,Some (hold C G x1),None)].
 exists [lvOf C ([x2],ownOf C b,None,Some (keep C (hold C G x1) b))].
 rewrite (save_keep C G x1 b),(cost_hold C b c).
 split;[exact R1|]. split;[exact R2|]. split;[exact R3|exact G3].
Qed.
End Line.
End lin3ex6u_c_h24_two.

Module lin3ex6u_c_x06_w_h17_prefix.
Import Znumtheory Zpow_facts lin3e514_refresh lin3h15_e505_step lin3h15_e525_depth lin3h15_e525_plan lin3h16_e512_turn lin3h17_base lin3h17_limit
 lin3h17_e512_turn lin3h17_e514_place lin3h17_e527_four lin3h17_e528_scale lin3h17_e595_handoff.
Local Open Scope nat_scope.
Theorem origin_prefix ka v :
 9<=ka -> loadedW ka v ->
 @bills true ka 4 7 (@line true ka 4 (refreshed 2 v) [])
   (@line true ka 11 (@lin3h16_e512_turn.lastRow true ka 4 (@refund true ka 2)) [@placed true ka 2 v]).
Proof.
 intros K L.
 assert (C:@calls true ka 4 7 (refreshed 2 v) [] (@lin3h16_e512_turn.lastRow true ka 4 (@refund true ka 2)) [@placed true ka 2 v]).
 { exact (@append_calls true ka 4 3 4 _ _ _ _ _ _
    (@lin3h17_e595_birth.priced_birth true ka 2 v ltac:(lia) (origin_small ka 7 ltac:(lia) ltac:(lia)) L)
    (@three_calls true ka 4 (@refund true ka 2) [@placed true ka 2 v])). }
 destruct (@lin3x03_u_e595_bills.priced_bills true ka 4 7 (refreshed 2 v) [] _ _ ltac:(lia)
   (origin_small ka 11 ltac:(lia) ltac:(lia)) (conj eq_refl eq_refl) (@regular_bank true ka v ltac:(lia) L) C) as (T & _).
 exact T.
Qed.
End lin3ex6u_c_x06_w_h17_prefix.

Module lin3h22_blank.
Import Znumtheory Zpow_facts lin3e93_sweep lin3e223_place lin3e508_dist lin3e560_gap lin3h17_e512_turn lin3e20_zone lin3e34_tr lin3e41_fin
 lin3e213_train lin3h18_touch lin3h20_cycle.
Local Open Scope nat_scope.
Lemma fresh_ready ka p tok : 3<=ka -> 2*Pnx (upperP ka)+5<=p -> strongPrice p tok ->
 lin3e525_tick.readyGap (lin3e41_fin.d3K ka 0 0 0) ([],N.of_nat (tok-2),None,None).
Proof.
 intros K HP [Lo _].
 change (lin3e34_tr.B0of (Pnx (upperP ka)) (lin3e40_l3.M3K ka)<=Z.of_N (N.of_nat (tok-2)))%Z.
 apply lin3e227_room.large_B0.
 - exact (lin3e42_fast.regA_PL ka 2 K).
 - unfold lin3e40_l3.M3K.
   pose proof (Z.mul_div_le (4^Z.of_nat (lin3e38_lvl.PL ka 2)-(12*Z.of_nat (lin3e38_lvl.PL ka 2)+16)) 4 ltac:(lia)) as A.
   change (Z.of_nat (Pnx (upperP ka))) with (Z.of_nat (lin3e38_lvl.PL ka 2)). lia.
 - set (C:=Pnx (upperP ka)) in *.
   pose proof (quad_le (S (S (S (S (S (S (C+C))))))) (S p) ltac:(lia)) as A.
   rewrite !fourS,quad_plus in A. rewrite fourS in Lo.
   pose proof (quad_pos C) as B. rewrite nat_N_Z.
   assert (X:(1<=p4 C*p4 C)%Z) by (apply (Z.mul_le_mono_nonneg 1 _ 1);lia).
   revert A X Lo. generalize (p4 C*p4 C)%Z. generalize (p4 p). intros a b A X Lo. lia.
Qed.
Lemma amount_calls ka :
 callAmount ka 6 (@lin3h17_e512_turn.refund true ka 4)=@lin3h22_values.amountAt true ka 1 /\
 callAmount ka 8 (@lin3h17_e512_turn.refund true ka 6)=@lin3h22_values.amountAt true ka 2 /\
 callAmount ka 10 (@lin3h17_e512_turn.refund true ka 8)=@lin3h22_values.amountAt true ka 3.
Proof. rewrite !call_amount. unfold lin3h22_values.amountAt. split;[reflexivity|]. split;reflexivity. Qed.
End lin3h22_blank.

Module lin3h24_blank.
Import Znumtheory Zpow_facts lin3e233_mark lin3e233_train lin3e20_zone lin3e242_limit lin3e288_reserve lin3e525_tick lin3h24_nine.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Lemma exit_sizes (e C:nat) : e+3<=C ->
 let E:=e+S C+3 in let E2:=finalSize (PEof C) (E-1) in let p:=S (E-1+PEof C) in
 2*C+6<=p /\ p+4<=4*C+9 /\ lin3e233_mark.scales3 (S (4*C+8)) (E2-2) /\ E2=S (S (E2-2)) /\
 3+lin3e233_train.z3 (S (4*C+8)) (E2-2)=e+7*C+21 /\ E<=E2 /\ E2<=e+7*C+21.
Proof. intros H E E2 p. unfold lin3e233_mark.scales3,lin3e233_train.z3,p,E2,finalSize,PEof,E. lia. Qed.
Lemma two_state ka (tok:nat) :
 ([@lin3h22_values.amountAt true ka 3;(4*@lin3h22_values.amountAt true ka 3-3*@lin3h22_values.amountAt true ka 2)%Z],
  lin3e525_tick.sixGap (lin3e514_deficit.upstairs ka),
  Some (lin3e271_full.train_cost (lin3e514_deficit.upstairs ka) (4*@lin3h22_values.amountAt true ka 2-3*@lin3h22_values.amountAt true ka 1)%Z
     (4*@lin3h22_values.amountAt true ka 3-3*@lin3h22_values.amountAt true ka 2)%Z),
  Some (lin3e288_reserve.save (lin3e514_deficit.upstairs ka) (N.of_nat (tok-2)) (@lin3h22_values.amountAt true ka 1)
     (4*@lin3h22_values.amountAt true ka 2-3*@lin3h22_values.amountAt true ka 1)%Z))=rowTwoState ka tok.
Proof. reflexivity. Qed.
Import lin3e223_place lin3h15_e504_hist lin3e255_tick lin3e520_gaps lin3h16_e512_turn lin3h17_e512_turn lin3h17_limit lin3h18_touch lin3h18_cycle
 lin3h20_cycle.
Lemma ready_twelve ka (tok:nat) (z1 z2 z3:list lev) :
 9<=ka ->
 Rise (Pnx (upperP ka)) (callAmount ka 6 (@lin3h17_e512_turn.refund true ka 4)) (fresh tok) z1 ->
 Rise (Pnx (upperP ka)) (callAmount ka 8 (@lin3h17_e512_turn.refund true ka 6)) z1 z2 ->
 Rise (Pnx (upperP ka)) (callAmount ka 10 (@lin3h17_e512_turn.refund true ka 8)) z2 z3 ->
 @lin3h18_cycle.rowReady true ka 12 (@lin3h17_e512_turn.refund true ka 10).
Proof.
 intros K R1 R2 R3.

 pose proof (@lin3h18_call.refund_rich true ka 4 ltac:(lia) (lin3h17_limit.origin_small ka (2*4+3) ltac:(lia) ltac:(lia))) as Ri.
 rewrite call_amount in R1,R2,R3.
 destruct (@lin3h20_cycle.start_three true ka 6 _ (fresh tok) ltac:(lia) (lin3h17_limit.origin_small ka (2*6+3) ltac:(lia) ltac:(lia))
   ltac:(split;reflexivity) Ri) as (B0 & Y0).
 destruct (@lin3h18_cycle.cycle_rise true ka 6 _ _ z1 ltac:(lia) (lin3h17_limit.origin_small ka (2*6+7) ltac:(lia) ltac:(lia)) Y0 R1) as (B1 & Y1).
 replace (6+2) with 8 in B1,Y1 by reflexivity.
 destruct (@lin3h18_cycle.cycle_rise true ka 8 _ _ z2 ltac:(lia) (lin3h17_limit.origin_small ka (2*8+7) ltac:(lia) ltac:(lia)) Y1 R2) as (B2 & Y2).
 replace (8+2) with 10 in B2,Y2 by reflexivity.
 destruct (@lin3h18_cycle.cycle_rise true ka 10 _ _ z3 ltac:(lia) (lin3h17_limit.origin_small ka (2*10+7) ltac:(lia) ltac:(lia)) Y2 R3) as (_ & Y3).
 exact Y3.
Qed.
Lemma first_full ka : 9<=ka ->
 @lin3h18_cycle.rowReady true ka 12 (@lin3h17_e512_turn.refund true ka 10) ->
 exists h, lin3e558_action.fullRow (lin3e255_tick.root ka h h 3) (@lin3h15_e504_hist.due true ka 27) (@lin3h15_e504_class.writes true ka 27 14)
   (@lin3h16_e507_seq.fee true ka 12) (@lin3h16_e512_turn.far true ka 12 (@lin3h17_e512_turn.refund true ka 10)).
Proof.
 intros K (Ri & Or & _).
 exact (@lin3h18_call.call_row true ka 12 _ ltac:(lia)
   (lin3h17_limit.origin_small ka (2*12+3) ltac:(lia) ltac:(lia)) Ri Or).
Qed.
End lin3h24_blank.
