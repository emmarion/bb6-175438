(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d31_to_e16_pi e126_to_e402_gate e17_to_f74_low e184_to_e227_upper e197_bounds_to_dash e197_to_e213_contact e208_to_e371_end
 e213_to_e221_partial e221_to_e613_wide e222_to_e364_carry e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature e229_to_e233_mark
 e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e252_to_e391_range e267_to_e581_range e272_to_e501_sheet
 e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e30_to_e40_chk e343_to_e695_law e365_to_e491_fund e38_to_e579_speed e39_to_w08_pow e491_to_e706_join
 e499_to_e512_hit e503_to_e538_tests e512_to_e595_gate e527_to_e595_birth e536_to_e564_small e544_to_h24_row e547_to_h17_limit e557_to_e557_band
 e83_to_e89_tokj e84_to_zq_form e92_to_e509_factor m1_to_m2_reent.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e372_range.
Import lin3e228_free lin3e227_upper lin3e223_place lin3e221_loop lin3e229_facts lin3e224_cross lin3e371_drain lin3e371_end lin3e213_train
 lin3e225_short lin3e224_guard lin3e216_room lin3e366_join lin3e359_end lin3e38_fin lin3e35_kap lin3e20_zone lin3e209_supply lin3e233_train
 lin3e222_child lin3e222_guard lin3e366_train lin3e226_space lin3e226_train lin3e225_path lin3e218_return lin3e217_train lin3e201_apply lin3e197_dash
 lin3e230_tight lin3e230_cost lin3e230_fire lin3e232_short lin3e232_upper lin3e93_sweep.
Local Open Scope nat_scope.
Definition shortScale n e :=
 let ka:=level n in exitSize n<=e /\ e+3<=third ka.
Lemma regular_scale n : shortScale n (throughD (level n) (depthD (level n))).
Proof.
 pose proof (proj1 (proj2 (older_sizes n))) as D.
 pose proof (proj1 (proj2 (lin3e201_apply.sizes n))) as S0a.
 unfold lin3e197_dash.wide in S0a.
 unfold shortScale,exitSize,trainExit,childP,depth,third,throughD,endHeight,
   depthD,sizeD,z3,above,childWidth,spanD,next_size,end_size,tsize,qHigh,upperP,Pnx,PK,level. lia.
Qed.
Local Open Scope Z_scope.
Lemma scale_sep n e : shortScale n e ->
 let ka:=level n in
 2*(16*p4 e+32*p4 (upperP ka))<p4 (third ka).
Proof.
 intros (B & J) ka.
 assert (R:(S (S (upperP ka))<=e)%nat) by (unfold exitSize,trainExit,qHigh in B;unfold ka;lia).
 pose proof (compare_p4 (S (S (S e))) (third ka) ltac:(fold ka in J;lia)) as L.
 pose proof (compare_p4 _ _ R) as M.
 rewrite !fourS in L. rewrite !fourS in M. pose proof (four_pos (upperP ka)). lia.
Qed.
Local Opaque upperP lin3e38_up.newLv bigSix thirdGap.
End lin3e372_range.

Module lin3e513_arrive.
Import lin3e504_hist lin3e502_date lin3e374_dates lin3e227_relay.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e38_k2.c2K lin3e257_div.bill lin3e223_place.upperP
 balanceAt.
Lemma third_date ka : due ka 3=balanceAt ka 44 9.
Proof. unfold lin3h15_e504_hist.due,lin3h15_base.irr,remB. rewrite (proj1 (dated_indices 3)),(proj2 (dated_indices 3)). reflexivity. Qed.
End lin3e513_arrive.

Module lin3e513_seed.
Local Open Scope nat_scope.
Notation firstRow := (@lin3h16_e513_seed.firstRow false).
Notation first_shape := (@lin3h16_e513_seed.first_shape false).
End lin3e513_seed.

Module lin3e525_entry.
Import lin3e20_zone lin3e223_place lin3e505_step lin3e366_join lin3e371_drain lin3e371_row lin3e370_initial lin3e506_start lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e504_age.aged lin3h15_e504_hist.due
 lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Lemma first_funds ka j : 6<=ka ->
 (p4 (S (throughD ka (depthD ka)))<=Z.of_nat j)%Z ->
 fundsAt ka 0 (initialFields j).
Proof.
 intros K J. assert (Z:10<=depthD ka) by
  (pose proof (proj1 (wideD ka)) as H;unfold upperP,Pnx in H;lia).
 exact (upper_space ka (depthD ka) j ltac:(lia) Z J).
Qed.
End lin3e525_entry.

Module lin3e559_fund.
Import Individual62 lin3e227_relay lin3e540_touch.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma same_date k : atDate k 3=lin3e227_relay.balanceAt k (20+8*(0+3)) (3+2*(0+3)).
Proof. unfold atDate. reflexivity. Qed.
End lin3e559_fund.

Module lin3e560_limit.
Import lin3e41_tow lin3e42_fast lin3e213_train lin3e526_stop lin3e529_join lin3e279_rows lin3e233_mark lin3e366_train lin3e529_rows lin3e203_ret
 lin3e38_lvl lin3e560_mass lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Theorem short_cap k i d ds row ss r e :
 let z:=sizeD (lin3e279_rows.child_size (d::ds)) (e-2) in
 let pr:=quote (d::ds) (row::ss) r e in
 (3<=k)%nat -> dP d=PL k i -> stops d ds row ss r ->
 scales3 (lin3e279_rows.child_size (d::ds)) (e-2) ->
 snd pr<=power z -> fst pr<=80*p4 z.
Proof.
 revert i d row ss r. induction ds as [|f fs IH];intros i d row ss r z pr K E T L M.
 - destruct ss as [|t ts].
   + exact (last_cap d r row e (eq_ind_r RegA (regA_PL k i K) E) T L M).
   + destruct row as [[[rs G] [g|]] [gf|]];try contradiction. exact (False_rect _ (proj2 T)).
 - destruct row as [[[rs G] [g|]] [gf|]];try contradiction.
   destruct ss as [|t ts];[exact (False_rect _ (proj2 T))|].
   destruct T as (_ & D & A).
   assert (U:dP f=PL k (S i)) by (rewrite D,E;reflexivity).
   exact (IH (S i) f t ts _ K U A L M).
Qed.
Theorem short_price k i d ds row ss r e :
 let z:=sizeD (lin3e279_rows.child_size (d::ds)) (e-2) in
 let v:=Z.to_nat (fst (quote (d::ds) (row::ss) r e)) in
 (3<=k)%nat -> dP d=PL k i -> stops d ds row ss r ->
 scales3 (lin3e279_rows.child_size (d::ds)) (e-2) ->
 fundedResult (d::ds) (row::ss) r e ->
 p4 (S z)<=Z.of_nat v<=80*p4 z.
Proof.
 intros z v K E T L [B [_ M]]. pose proof (short_cap _ _ _ _ _ _ _ _ K E T L M) as H.
 fold z in B,H. pose proof (four_pos (S z)). unfold v. rewrite Z2Nat.id by lia. auto.
Qed.
End lin3e560_limit.

Module lin3e560_power.
Import Individual62 lin3e41_tow lin3e227_relay lin3e223_place lin3e526_stop lin3e279_rows lin3e476_step lin3e221_loop lin3e525_relay lin3e525_depth
 lin3e529_join lin3e560_limit lin3e560_gap lin3e371_row lin3e233_mark lin3e366_train lin3e529_rows lin3e525_bridge lin3e491_instances lin3e255_depth.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Section Far. Context {ic:lin3e476_step.Far}.
Theorem return_price depth n Fb R Q q z d ds row ss c e h bare u r :
 let k:=level n in let j:=lin3e279_rows.child_size (d::ds) in let y:=sizeD j (e-2) in
 6<=k -> 3<=depth -> q<turns depth -> roomAt n (Q+q) ->
 r=lin3e227_relay.balanceAt k (20+8*(Q+q)) (3+2*(Q+q)) ->
 bills k Q q z (zoneT (d::ds) (row::ss) []) ->
 dP d=upperP k -> stops d ds row ss r -> scales3 j (e-2) ->
 stored e h (right_at bare u) R -> (2*lin3e203_ret.power y<=Z.of_nat h)%Z ->
 freeAt n Fb R Q z c ->
 strongPrice y (Z.to_nat (fst (quote (d::ds) (row::ss) r e))).
Proof.
 intros k j y K D I M -> Pay Eq Stop Scale Store Budget F.
 pose proof (proj1 (depth_restart depth n Fb R Q q z d ds row ss c e h (right_at bare u)
    D I M Pay Eq Stop Scale Store (right_finite bare u) Budget F)) as Paid.
 exact (short_price k 1 d ds row ss _ e ltac:(lia) Eq Stop Scale Paid).
Qed.
End Far.
End lin3e560_power.

Module lin3x03_u_e595_bills.
Import lin3e41_tow lin3e257_div lin3e525_tick lin3e259_index lin3e38_fin lin3e223_place lin3e34_tr lin3e20_zone lin3e505_clock lin3e505_raw
 lin3e525_pass lin3e255_tick lin3e41_cyc lin3h15_base lin3h15_e504_hist lin3h15_e504_class lin3h15_e504_update lin3h15_e505_pay lin3h15_e505_step
 lin3h15_e505_clock lin3h15_e525_depth lin3h15_e525_root lin3h15_e525_plan lin3h17_e546_gate lin3h17_e546_cut.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid token lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K exitPay due.
Local Transparent lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Local Notation rewrite_row := (@lin3h15_e504_update.rewrite_row LINE_).
Local Notation drop_row := (@lin3h15_e504_update.drop_row LINE_).
Local Notation last_out := (@lin3h15_e505_pay.last_out LINE_).
Local Notation next_ordinary := (@lin3h15_e505_clock.next_ordinary LINE_).
Local Notation amount_at := (@lin3h15_e525_plan.amount_at LINE_).
Local Notation all_dates := (@lin3x03_u_e546_all.all_dates LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Theorem priced_tick ka Q v z z' :
 6<=ka -> rootLimit ka Q -> ordinary Q v -> fundsAt ka Q v ->
 call ka Q v z z' ->
 fundsAt ka (S Q) (advance ka Q v) /\
 Rise (upperP ka) (due ka Q) (line ka Q v z) (line ka (S Q) (advance ka Q v) z').
Proof.
 intros K H O B C.
 pose proof (old_enough Q _ O) as M.
 destruct v as [[[m G] a] b]. change (m<=Q) in M.
   apply (proj1 (limit_iff _ _ K)) in H.
   pose proof (proj2 O) as X. change (m=markerAt 2 Q) in X. rewrite <-X in H.
   destruct (all_dates _ _ _ _ _ _ K H O) as [L F].
   assert (P4:4<=upperP ka) by (unfold upperP,Pnx;lia).
   pose proof (lvk2_K ka ltac:(lia)) as D. fold (upperP ka) in D.
   assert (W:forall i j k,budgeted (root ka i j k) (due ka Q) (writes ka Q m)).
   { assert (U:4<=upperP ka) by (unfold upperP,Pnx;lia).
     intros i j k. exact (conj (root_ok ka i j k ltac:(lia)) (conj U (lower_tested _ _ _ _ _ U L))). }
   set (rs:=writes ka Q m) in *.
   destruct a as [g|].
   + assert (Y:lastPaid (upperP ka) (due ka Q) rs=exitPay ka Q m)
       by exact (last_out _ _ _ K M).
     destruct b as [gf|];destruct B as (E & B);subst G.
     * destruct C as ((i & j & k & Pay) & A).
       split.
       { destruct Pay as (_ & _ & U & J).
         change (B0of (upperP ka) (M2K ka)<=token (upperP ka) (exitPay ka Q m) g-2)%Z in J.
         change (2<=token (upperP ka) (exitPay ka Q m) g)%Z in U.
         change (B0of (upperP ka) (M2K ka)<=Z.of_N (Z.to_N (token (upperP ka) (exitPay ka Q m) g)-2))%Z. lia. }
       rewrite <-Y in F,Pay,A.
       pose proof (RiseCarry (root ka i j k) (due ka Q) rs g gf z z' (W i j k)
           (conj eq_refl B) F Pay A) as R.
       change (dP (root ka i j k)) with (upperP ka) in R.
       unfold afterCarry in R. rewrite Y in R. unfold rs in R. rewrite drop_row in R by assumption.
       exact R.
     * change (z'=z) in C. subst z'. split.
       { pose proof (raw_merge _ _ _ _ _ _ _ _ _ _ D P4 0%Z _ _ g z (conj eq_refl B) L) as T.
         cbv zeta in T. unfold rs in T. fold (upperP ka) in T. rewrite (last_out ka Q m K M),drop_row in T by assumption. exact (proj2 (T F)). }
       rewrite <-Y in F.
       pose proof (RiseMerge (root ka 0 0 0) (due ka Q) rs g z (W 0 0 0) (conj eq_refl B) F) as R.
       change (dP (root ka 0 0 0)) with (upperP ka) in R.
       unfold mgS,rs in R. rewrite last_out,drop_row in R by assumption. exact R.
   + change (z'=z) in C. subst z'.
     split.
     { pose proof (raw_place _ _ _ _ _ _ _ _ _ _ D P4 0%Z _ _ G b z B L) as T.
       cbv zeta in T. unfold rs in T. fold (upperP ka) in T. rewrite (last_out ka Q m K M),rewrite_row in T by assumption. exact (proj2 T). }
     pose proof (RisePlace (root ka 0 0 0) (due ka Q) rs G b z (W 0 0 0) B) as R.
     change (dP (root ka 0 0 0)) with (upperP ka) in R.
     unfold plS,rs in R. rewrite last_out,rewrite_row in R by assumption. exact R.
Qed.
Theorem priced_bills ka Q q v z w z' :
 6<=ka -> rootLimit ka (Q+q) -> ordinary Q v -> fundsAt ka Q v ->
 calls ka Q q v z w z' ->
 bills ka Q q (line ka Q v z) (line ka (Q+q) w z') /\
 ordinary (Q+q) w /\ fundsAt ka (Q+q) w.
Proof.
 intros K. revert Q v z. induction q as [|q IH];intros Q v z H O B C.
 - destruct C as [-> ->]. rewrite Nat.add_0_r. exact (conj eq_refl (conj O B)).
 - destruct C as (t & A & U).
   destruct (priced_tick ka Q v z t K (prior_limit ka Q (Q+S q) K ltac:(lia) H) O B A) as [F Step].
   rewrite amount_at in Step.
   replace (Q+S q) with (S Q+q) in * by lia.
   destruct (IH (S Q) _ t H (next_ordinary ka Q v O) F U) as [L Y].
   split;[exists (line ka (S Q) (advance ka Q v) t);exact (conj Step L)|exact Y].
Qed.
End Line.
End lin3x03_u_e595_bills.

Module lin3e595_bills.
Import lin3e41_tow lin3e257_div lin3e525_tick lin3e259_index lin3e504_update lin3e505_pay lin3e546_gate lin3e546_cut lin3e38_fin lin3e223_place
 lin3e504_hist lin3e34_tr lin3e20_zone lin3e504_class lin3e525_depth lin3e525_root lin3e525_plan lin3e505_clock lin3e505_step lin3e505_raw
 lin3e525_pass lin3e546_all lin3e255_tick lin3e41_cyc.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lastPaid token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K lin3h15_e504_hist.due.
Local Transparent lin3e257_exit.exitR.
Notation priced_tick := (@lin3x03_u_e595_bills.priced_tick false).
Theorem priced_bills ka Q q v z w z' :
 6<=ka -> rootLimit ka (Q+q) -> ordinary Q v -> fundsAt ka Q v ->
 calls ka Q q v z w z' ->
 bills ka Q q (line ka Q v z) (line ka (Q+q) w z') /\
 ordinary (Q+q) w /\ fundsAt ka (Q+q) w.
Proof.
 intros K. revert Q v z. induction q as [|q IH];intros Q v z H O B C.
 - destruct C as [-> ->]. rewrite Nat.add_0_r. exact (conj eq_refl (conj O B)).
 - destruct C as (t & A & U).
   destruct (priced_tick ka Q v z t K (prior_limit ka Q (Q+S q) K ltac:(lia) H) O B A) as [F Step].
   rewrite amount_at in Step.
   replace (Q+S q) with (S Q+q) in * by lia.
   destruct (IH (S Q) _ t H (next_ordinary ka Q v O) F U) as [L Y].
   split;[exists (line ka (S Q) (advance ka Q v) t);exact (conj Step L)|exact Y].
Qed.
End lin3e595_bills.

Module lin3e595_stop.
Import lin3e230_cost lin3e42_fast lin3e525_tick lin3e257_gate lin3e227_relay lin3e230_tight lin3e505_pay lin3e546_gate lin3e38_fin lin3e223_place
 lin3e550_scale lin3e526_stop lin3e503_direct lin3e504_hist lin3e20_zone lin3e557_band lin3e504_class lin3e505_step lin3e525_pass lin3e546_all
 lin3e255_tick lin3e513_gap lin3e391_range lin3e232_upper lin3e230_fire lin3e508_dist lin3e224_cross lin3e370_initial lin3e371_drain lin3e371_end
 lin3e372_range lin3e221_loop lin3e366_join lin3e513_arrive lin3e506_start lin3e526_test lin3e513_seed lin3e512_range lin3e273_merge lin3e595_gate
 lin3e595_range lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e257_div.token lin3e39_inst.lam3 lin3e39_inst.kap3K lin3h15_e504_hist.due lin3e257_exit.exitR lin3h16_e507_seq.fee thirdGap.
Local Transparent lin3h16_e512_range.payout.
Lemma priced_limits n j :
 let ka:=level n in (6<=ka)%nat -> lin3e506_start.reserve ka j ->
 Z.of_nat j<=2*lin3e513_gap.saved ka 0 j /\ 2*lin3e513_gap.saved ka 0 j<p4 (third ka).
Proof.
 intros ka K [Y U].
 pose proof (wideD ka) as [W _].
 assert (D:(upperP ka+upperP ka+7<=throughD ka (depthD ka))%nat)
   by (unfold throughD,endHeight,qHigh;lia).
 pose proof (quad_le _ _ D) as X. rewrite !quad_plus in X. change (p4 7) with 16384 in X.
 pose proof (quad_pos (upperP ka)).
 assert (L:2*(2+3072*(p4 (upperP ka)*p4 (upperP ka)))<=Z.of_nat j)
   by (rewrite quad_step in Y;nia).
 destruct (draw_band ka 0 0 K ltac:(lia) ltac:(lia)) as [D0 D1].
 destruct (draw_band ka 1 1 K ltac:(lia) ltac:(lia)) as [E0 E1].
 unfold lin3h16_e513_gap.saved. rewrite lock_value.
 pose proof (lower_at _ _ _ _ (regA_PL ka 1 ltac:(lia)) L D0 E1) as B.
 pose proof (frozen_upper ka j _ _ ltac:(lia) D1 E0) as C. cbv zeta in C.
 pose proof (scale_sep n _ (regular_scale n)) as A. cbv zeta in A. fold ka in A.
 split;[exact B|].
 change (2*thirdGap (upperP ka) (frozen (upperP ka) j (exitPay ka 0 0) (exitPay ka 1 1))<p4 (third ka)).
 clear - A C U. lia.
Qed.
Local Open Scope nat_scope.
Definition firstD ka := root ka (paymentWidth ka 0) (paymentWidth ka 0) 3.
Local Opaque Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN
 lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
Lemma priced_stop n j :
 let ka:=level n in let row:=requestRow ka j in let d:=firstD ka in
 6<=ka -> lin3e506_start.reserve ka j -> fundsAt ka 3 (firstRow ka j) ->
 stops d [] row [] (balanceAt ka 44 9).
Proof.
 intros ka row d K R F. unfold row,lin3h16_e526_test.requestRow. rewrite first_shape in F |- *.
 rewrite <-third_date. set (rs:=writes ka 3 2) in *.
 assert (U:5<=upperP ka) by (unfold upperP,Pnx;lia).
 assert (K6:6<=ka) by lia.
 pose proof (safe_small ka 3 K6 ltac:(lia)) as S0.
 pose proof (proj1 (limit_iff _ _ K6) S0) as H.
 destruct (all_dates ka 3 2 0%N (Some 0%N) (Some 0%N) K6 H (conj eq_refl eq_refl)) as [Law Merge].
 change (merge_test (upperP ka) (D02K ka) (payout ka 0)) in Merge.
 destruct (regular_lands ka 0 K (at_four ka 0 K6 S0)) as ((L & V & W) & Tight).
 destruct (priced_limits n j K6 R) as [A B]. fold ka in A,B.
 pose proof (last_out ka 3 2 K6 ltac:(lia)) as E.
 fold rs in E.
 assert (E0:exitPay ka 3 2=payout ka 0) by reflexivity. rewrite E0 in E.
 assert (X:outR d (due ka 3) (length rs)=payout ka 0).
 { unfold rs,lin3h15_e504_class.writes. rewrite length_map,length_seq. unfold lin3h16_e512_range.payout,lin3h15_e505_pay.exitPay,outR. reflexivity. }
 cbn [stops lin3h15_e505_step.frame]. fold rs.
 split.
 - split.
   + split.
     * exact (conj (root_ok ka (paymentWidth ka 0) (paymentWidth ka 0) 3 ltac:(lia))
         (conj (Nat.le_trans 4 5 _ ltac:(lia) U) (lower_tested (upperP ka) _ _ _ _ ltac:(lia) Law))).
     * change (merge_test (upperP ka) (D02K ka) (lastPaid (upperP ka) (due ka 3) rs) /\
          lastPaid (upperP ka) (due ka 3) rs=outR d (due ka 3) (length rs)).
       unfold lastPaid. rewrite E,X. auto.
   + split;[exact F|]. rewrite X. split.
     * split;[exact L|]. split;[exact V|]. unfold lin3e273_merge.gate. apply Bool.orb_true_iff. left. exact W.
     * change (0<=lin3e513_gap.saved ka 0 j)%Z. lia.
 - split;[exact U|]. exact (conj Tight B).
Qed.
Local Transparent Nat.add Nat.mul Nat.pow Nat.sub Z.add Z.mul Z.pow Z.sub N.add N.mul N.pow N.sub Z.of_nat Z.to_nat N.to_nat N.of_nat Z.to_N Z.of_N
 lin3e9_unit.KR lin3e227_upper.tollL lin3r13_psi.psi lin3e27_merge.OGc lin3e27_merge.PEc lin3m2_ahalf.cOv lin3e0_fastphi.LpF lin3b1_jump.LpN
 lin3e93_sweep.p4 lin3e27_geo.vL lin3e27_geo.lam2 lin3e35_kap.P0K lin3e83_law.pK lin3e9_inv.mZ lin3e38_lvl.PL lin3e270_range.span.
End lin3e595_stop.

Module lin3e595_return.
Import Individual62 lin3e41_tow lin3e257_gate lin3e255_tick lin3e525_plan lin3e548_count lin3e550_scale lin3e540_entry lin3e540_touch lin3e526_stop
 lin3e281_clear lin3e227_start lin3e540_start lin3e540_visit lin3e476_step lin3e20_zone lin3e221_loop lin3e558_chain lin3e559_bill lin3e525_depth
 lin3e525_entry lin3e526_test lin3e513_seed lin3e373_cost lin3e532_budget lin3e529_join lin3e529_rows lin3e230_fire lin3e506_start lin3e559_fund
 lin3e595_stop lin3e595_bills.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma regular_inputs n j :
 let k:=level n in 6<=k -> lin3e506_start.reserve k j ->
 bills k 0 3 (zStart k j) (zoneT [firstD k] [requestRow k j] []) /\
 stops (firstD k) [] (requestRow k j) [] (atDate k 3).
Proof.
 intros k K B. assert (K6:6<=k) by lia. pose proof (proj1 B) as Y.
 pose proof (first_funds k j ltac:(lia) Y) as F.
 assert (C:calls k 0 3 (initialFields j) [] (firstRow k j) []).
 { exists (@nil lev). split;[reflexivity|]. exists (@nil lev). split;[reflexivity|].
   exists (@nil lev). split;[reflexivity|]. split;reflexivity. }
 destruct (priced_bills k 0 3 (initialFields j) [] (firstRow k j) [] K6 (safe_small k 3 K6 ltac:(lia))
    (conj eq_refl eq_refl) F C) as (Pay & _ & Funds).
 exact (conj Pay (priced_stop n j K B Funds)).
Qed.
Import lin3e41_inv.
Lemma same_quote k s r e :
 quote [descriptor k] [s] r e=quote [firstD k] [s] r e.
Proof.
 destruct s as [[[rs G] [g|]] [gf|]];cbv beta iota zeta delta [quote outR lin3h16_e526_test.descriptor firstD root d2T dP dlam dkap];reflexivity.
Qed.
Lemma same_rows k s r e :
 newRows [descriptor k] [s] r e=newRows [firstD k] [s] r e.
Proof.
 unfold newRows. rewrite same_quote. cbn [cleared zoneT]. unfold empty_row. reflexivity.
Qed.
Theorem regular_opening n j :
 let k:=level n in 6<=k -> lin3e506_start.reserve k j -> openingFour k j.
Proof.
 intros k K B. destruct (regular_inputs n j K B) as [Pay Stop].
 unfold openingFour,firstReturn. rewrite same_rows.
 exact (before_visit k 0 3 true (firstHeight k) _ _ _ _ _ Pay
    (shortVisit k 3 (firstD k) [] (requestRow k j) [] (firstHeight k)
      eq_refl Stop (scales_jump k))).
Qed.
Import lin3e560_gap lin3e560_power.
Theorem regular_priced n Fb i j c :
 let k:=level n in 6<=k -> jump_at k+3<=i -> lin3e506_start.reserve k j ->
 stage n Fb i 0 true (firstHeight k) (zStart k j) c ->
 strongPrice (jump_at k) (firstToken k j).
Proof.
 intros k K L H (R & (f & bare & u & Idx & Money & Store) & F).
 destruct (regular_inputs n j ltac:(fold k;lia) H) as (Pay & Stop).
 assert (B:firstHeight k<jump_at k) by
    exact (short_grows (lin3e230_fire.third k) (firstHeight k)).
 pose proof (proj1 (spend _ _ _ _ B L Money)) as Budget.
 assert (K6:6<=k) by lia.
 unfold firstToken,lin3e559_bill.firstValue. rewrite same_quote.
 exact (return_price 5 n Fb R 0 3 (zStart k j) (firstD k) [] (requestRow k j) [] c
   (firstHeight k) f bare u (atDate k 3) K6 ltac:(lia) ltac:(change (3<4);lia)
   (earlier_room n 3 4 ltac:(lia) (proj2 (ceiling_count n 3 K6 (safe_small k 3 K6 ltac:(lia)))))
   (same_date k) Pay eq_refl Stop
   (scales_jump k) Store Budget F).
Qed.
End Far.
End lin3e595_return.
