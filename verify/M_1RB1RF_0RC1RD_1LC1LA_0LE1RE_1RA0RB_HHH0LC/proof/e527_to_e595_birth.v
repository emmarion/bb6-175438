(* 6 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d31_to_e16_pi e126_to_e402_gate e17_to_f74_low e184_to_e227_upper e208_to_e371_end e221_to_e613_wide e222_to_e364_carry
 e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e232_to_e493_land
 e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e27_to_e28_merge e27_to_xv8_fall e30_to_e40_chk e38_to_e579_speed
 e39_to_w08_pow e491_to_e706_join e499_to_e512_hit e512_to_e595_gate e557_to_e557_band e92_to_e509_factor.
From L3 Require lin3e514_link.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e527_four.
Import lin3e525_plan lin3e512_turn.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e504_age.aged lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD
 lin3e257_div.token lin3e257_div.bill lin3e9_unit.KR lin3e229_hit.hitValue lin3e237_value.price3 lin3e9_inv.btoks lin3e222_child.afterChild
 lin3e230_cost.thirdGap lin3h16_e507_seq.fee lin3e203_ret.power lin3e257_exit.exitR lin3e227_relay.balanceAt lin3h15_e504_hist.due.
Lemma three_calls ka d G z :
 calls ka (2*d) 3 (startRow d G) z (lastRow ka d G) z.
Proof.
 unfold lin3h16_e512_turn.lastRow. replace (2*d+1) with (S (2*d)) by lia.
 replace (2*d+2) with (S (S (2*d))) by lia.
 exists z. split;[reflexivity|]. exists z. split;[reflexivity|].
 exists z. split;[reflexivity|]. split;reflexivity.
Qed.
End lin3e527_four.

Module lin3h17_e557_hit.
Import lin3e41_tow lin3e229_hit lin3e271_full lin3e42_fast lin3e255_tick lin3e257_measured lin3e223_place lin3h15_base lin3h15_e505_pay
 lin3h16_e507_bill lin3h16_e507_seq lin3h17_e557_band lin3h17_e516_origin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K exitPay.
Local Transparent lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Local Notation rise_mark := (@lin3h17_e516_origin.rise_mark LINE_).
Lemma long_hit ka d x :
 (6<=ka)%nat -> gateRange ka d ->
 hitValue (upperP ka) x (Z.of_N (fee ka d))=realHit ka d x.
Proof.
 intros K (_ & (B & _) & _ & (C & _) & _).
 change (hitValue (dP (lowD ka 3)) x
    (Z.of_N (train_cost (dP (lowD ka 3)) (exitPay ka (2*d+1) (S d)) (exitPay ka (2*d+2) (S d))))=realHit ka d x).
 rewrite (train_price (lowD ka 3) _ _ (root_ok ka (ka+5) (ka+6) 3 ltac:(lia)) B C).
 change (dP (lowD ka 3)) with (upperP ka).
 rewrite hit_closed by (exact (proj1 (regA_PL ka 1 ltac:(lia)))).
 replace (2*d+1)%nat with (S d+d)%nat by lia. replace (2*d+2)%nat with (S d+S d)%nat by lia.
 rewrite !rise_mark by exact K. reflexivity.
Qed.
End Line.
End lin3h17_e557_hit.

Module lin3e557_hit.
Import lin3e41_tow lin3e229_hit lin3e271_full lin3e42_fast lin3e227_upper lin3e255_tick lin3e257_measured lin3e505_pay lin3e223_place lin3e507_seq
 lin3e507_bill lin3e557_band lin3e516_origin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Notation long_hit := (@lin3h17_e557_hit.long_hit false).
Lemma cost_floor f b c : LvD f -> 0<=b -> 0<=c ->
 (4100<=train_cost (dP f) b c)%N.
Proof.
 intros D B C. apply N2Z.inj_le. rewrite train_price by assumption.
 destruct D as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & A & _).
 set (P:=dP f) in *. fold (tollL P) in A.
 assert (L:0<=(128*4^Z.of_nat P+1)*b).
 { apply Z.mul_nonneg_nonneg;[pose proof (Z.pow_nonneg 4 (Z.of_nat P) ltac:(lia));lia|exact B]. }
 unfold hitCost. lia.
Qed.
End lin3e557_hit.

Module lin3e559_launch.
Import lin3e20_zone lin3e512_turn lin3e527_four lin3e525_root lin3e525_plan.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma top_four ka d G z :
 call ka (2*d+3) (lastRow ka d G) [] z ->
 calls ka (2*d) 4 (startRow d G) [] (startRow (S (S d)) (refund ka d)) z.
Proof.
 intro C. destruct (three_calls ka d G []) as (a & V & b & X & y & Y & E & ->).
 exists a. split;[exact V|]. exists b. split;[exact X|]. exists (@nil lev). split;[exact Y|].
 cbn [calls]. rewrite E. replace (S (S (S (2*d)))) with (2*d+3) by lia.
 exists z. split;[exact C|]. rewrite restart_fields. auto.
Qed.
End lin3e559_launch.

Module lin3e595_range.
Import lin3e41_tow lin3e229_hit lin3e288_reserve lin3e42_fast lin3e288_class lin3e257_gate lin3e224_cross lin3e255_tick lin3e505_pay lin3e38_fin
 lin3e223_place lin3e274_return lin3e507_seq lin3e507_bill lin3e557_band lin3e516_origin lin3e557_hit lin3e513_tight lin3e595_gate lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma regular_lands ka d :
 (6<=ka)%nat -> gateRange ka d ->
 let x:=exitPay ka (2*d+3) (S (S d)) in
 let h:=paymentWidth ka d in
 lands (root ka h h 3) x (fee ka d) /\ 4*hitValue (upperP ka) x (Z.of_N (fee ka d))<=p4 (qHigh ka).
Proof.
 intros K T x h. pose proof (long_hit ka d x ltac:(lia) T) as E.
 pose proof T as (_ & B & _ & [C U] & [_ W]).
 pose proof (max_width _ (root_ok ka 0 0 0 ltac:(lia))) as M.
 change (4*M2K ka<=4^Z.of_nat (upperP ka)) in M.
 pose proof (hit_band (upperP ka) _ _ x (proj1 (regA_PL ka 1 ltac:(lia))) B C
    ltac:(lia) ltac:(unfold x;lia)) as A.
 assert (I:4*hitValue (upperP ka) x (Z.of_N (fee ka d))<=p4 (qHigh ka)).
 { rewrite E. unfold lin3h16_e507_bill.realHit. apply tight_hit;[exact (proj1 (regA_PL ka 1 ltac:(lia)))| | |unfold x;lia].
   - pose proof (proj1 B) as X. replace (2*d+1)%nat with (S d+d)%nat in X by lia. rewrite rise_mark in X by lia. exact X.
   - replace (2*d+2)%nat with (S d+S d)%nat in C by lia. rewrite rise_mark in C by lia. exact C. }
 split;[|exact I].
 replace (2*d+1)%nat with (S d+d)%nat in A by lia.
 replace (2*d+2)%nat with (S d+S d)%nat in A by lia.
 assert (L0:(6<=ka)%nat) by lia. rewrite !rise_mark in A by exact L0.
 fold (realHit ka d x) in A. destruct (regular_payment ka d K) as (L & H).
 unfold lands. cbv zeta.
 change (dP (root ka h h 3)) with (upperP ka).
 rewrite E. split;[exact (proj1 A)|]. split;[exact (proj2 A)|].
 exact (eq_trans (charge_window ka d h h 3 x L0 L (proj1 A)) H).
Qed.
Lemma regular_gate ka d G :
 (6<=ka)%nat -> gateRange ka d -> rich (upperP ka) G ->
 let y:=exitPay ka in let x:=y (2*d+3)%nat (S (S d)) in
 (4100<=fee ka d)%N /\
 exists h, enough (root ka h h 3) x (fee ka d)
   (save (upperP ka) G (y (2*d)%nat d) (y (2*d+1)%nat (S d))).
Proof.
 intros K R F y x.
 pose proof (proj1 (regular_lands _ _ K R)) as L. set (h:=paymentWidth ka d) in *.
 destruct R as (A & [B _] & Y & [C _] & [X _]).
 assert (D:LvD (root ka h h 3)) by (apply root_ok;lia).
 pose proof (max_width _ D) as M. change (4*M2K ka<=4^Z.of_nat (upperP ka)) in M.
 pose proof (regA_PL ka 1 ltac:(lia)) as S0.
 split;[exact (cost_floor _ _ _ D B C)|].
 exists h. split;[exact L|]. split.
 - exact (rich_gap (upperP ka) G (y (2*d)%nat d) (y (2*d+1)%nat (S d)) S0 F A ltac:(unfold y;lia)).
 - exact (return_reserve (upperP ka) (M2K ka) x (fee ka d) S0 M X (proj1 (proj2 L))).
Qed.
End lin3e595_range.

Module lin3e595_birth.
Import lin3e288_reserve lin3e42_fast lin3e525_tick lin3e288_class lin3e255_tick lin3e505_pay lin3e546_gate lin3e38_fin lin3e223_place lin3e299_loose
 lin3e476_step lin3e20_zone lin3e507_seq lin3e557_band lin3e366_train lin3e514_refresh lin3e514_link lin3e514_place lin3e512_turn lin3e513_gap
 lin3e508_dist lin3e230_fire lin3e525_plan lin3e559_launch lin3e373_return lin3e233_train lin3e224_cross lin3e371_drain lin3e371_end lin3e391_range
 lin3e297_interval lin3e38_sz lin3e595_range lin3e515_fund lin3e512_range lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lin3e39_inst.lam3 lin3e39_inst.kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma regular_load ka v : (6<=ka)%nat -> loaded ka v ->
 256*p4 (third ka)<=Z.of_nat v /\
 2*(2+3072*(p4 (upperP ka)*p4 (upperP ka)))<=Z.of_nat v.
Proof.
 intros K Low. unfold loaded in Low.
 assert (D:(third ka+4<=S (jump_at ka))%nat).
 { unfold jump_at,jumpSize,sizeD,z3,throughD,endHeight,third,qHigh,upperP,Pnx. lia. }
 pose proof (quad_le _ _ D) as B. rewrite quad_plus in B. change (p4 4) with 256 in B.
 assert (H:(upperP ka+upperP ka+7<=third ka)%nat) by (unfold third,Pnx;lia).
 pose proof (quad_le _ _ H) as X. rewrite !quad_plus in X. change (p4 7) with 16384 in X.
 pose proof (quad_pos (third ka)). split;lia.
Qed.
Local Opaque upperP.
Lemma priced_gaps ka d v :
 (6<=ka)%nat -> rootLimit ka (2*d+3) -> loaded ka v ->
 120*p4 (third ka)<=lin3e513_gap.rest ka d v.
Proof.
 intros K H L. assert (K6:(6<=ka)%nat) by lia.
 destruct (regular_load ka v K6 L) as [A B].
 pose proof (at_four ka d K6 H) as R.
 destruct (proj1 (regular_lands ka d K R)) as [Y [W _]].
 pose proof (bill_interval (upperP ka) (payout ka d) (fee ka d)
    (regA_PL ka 1 ltac:(lia)) Y W) as I.
 change (0<=lin3e513_gap.cost ka d<=8*p4 (third ka)) in I.
 destruct R as (C & _ & D & _).
 pose proof (max_width _ (root_ok ka 0 0 0 ltac:(lia))) as M.
 change (4*M2K ka<=4^Z.of_nat (upperP ka)) in M.
 assert (X:Z.of_nat v<=2*lin3e513_gap.saved ka d v).
 { unfold lin3h16_e513_gap.saved. rewrite lock_value.
   exact (lower_at (upperP ka) v (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)) (regA_PL ka 1 ltac:(lia)) B C ltac:(lia)). }
 unfold lin3h17_e513_gap.rest. lia.
Qed.
Local Open Scope nat_scope.
Lemma priced_birth k d v :
 6<=k -> rootLimit k (2*d+3) -> loaded k v ->
 calls k (2*d) 4 (refreshed d v) [] (startRow (S (S d)) (refund k d)) [placed k d v].
Proof.
 intros K W V. apply top_four. rewrite last_shape. split.
 - assert (F:rich (upperP k) (N.of_nat (v-2))).
   { pose proof (proj2 (regular_load k v ltac:(lia) V)). unfold rich. lia. }
   destruct (regular_gate k d _ K (at_four k d ltac:(lia) W) F) as (_ & h & Pay).
   exists h,h,3. rewrite far_save. exact Pay.
 - pose proof (priced_gaps k d v K W V) as B.
   pose proof (lin3e508_dist.quad_pos (third k)) as U.
   pose proof (proj2 (proj2 (regA_PL k 1 ltac:(lia)))) as P.
   change (RegSz (Pnx (upperP k))) in P.
   pose proof (lin3e299_loose.toll_room _ P) as T. fold (third k) in T.
   change (Rise (Pnx (upperP k)) (lin3e513_gap.rest k d v) [] [placed k d v]).
   unfold lin3h17_e514_place.placed,loose. apply RiseTop;[unfold Pnx;lia|lia|lia].
Qed.
End lin3e595_birth.
