(* 62 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 b2_to_r6_sym c1_to_z09_cross c3_to_d28_climb c6_to_m1_ucert d0_to_e12_ret d26_to_e65_const d31_to_e16_pi
 e101_to_e121_lev e105_to_e608_balance e106_to_e194_cut e111_to_e612_bound e126_to_e402_gate e12_to_e17_bval e17_to_f74_low e184_to_e227_upper
 e196_to_e205_collision e206_to_e742_upper e208_to_e371_end e213_to_e220_choice e224_to_e483_uniform e227_to_e335_child e227_to_e610_mature
 e229_to_e233_mark e229_to_e302_slope e229_to_e549_four e22_to_e55_even e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit
 e246_to_i25_sizes e252_to_e391_range e27_to_e28_merge e27_to_e38_up e27_to_xv8_fall e290_to_e549_weight e29_to_e67_alg e309_factors_to_numbers
 e30_to_e40_chk e313_to_e593_input e354_to_e490_anchor e38_to_e579_speed e39_to_e523_paid e39_to_w08_pow e481_to_e597_fixed e48_to_e88_norm
 e492_to_e500_up e493_to_e497_balance e499_to_e512_hit e503_to_e538_tests e505_to_e537_single e506_cycle_to_wipe e512_cert_to_cert e54_to_e59_chain
 e55_to_e63_step e56_to_e57_ev e67_to_e72_word e72_to_e74_stk e72_to_e76_stop e74_to_e196_spill e74_to_e84_seq e77_to_perf_ta e82_to_e456_cap
 e83_to_e89_tokj e84_to_zq_form e89_to_e701_range e91_to_e358_tail e92_to_e509_factor e93_to_e612_life e98_to_e130_ind h16_e512_size_to_words.
From L3 Require lin3e520_gaps lin3e537_drive.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e502_close.
Import lin3e476_step lin3e371_drain lin3e366_join lin3e221_loop.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition reserve_fits m bare q :=
 2<=q /\ throughD (level m) (depthD (level m))+3<=reserve_at bare q /\
 jump_at (level m)+4<=reserve_at bare q.
End lin3e502_close.

Module lin3e491_instances.
Import Individual62 lin3e96_ind lin3e476_step lin3e25_body lin3e472_return lin3e59_chain lin3e91_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Section Far. Context {ic:lin3e476_step.Far}.
Lemma right_finite bare q : Fin (right_at bare q).
Proof.
 destruct bare;unfold right_at.
 - destruct ic.
   + generalize (lin3e51_wake.dts (S q)). intro l. induction l as [|h l IH];cbn [lin3d25_train.trainR].
     * apply (Fin_app lin3e50_btrain.Db). exact (Fin_den []).
     * apply Fin_app. apply Fin_pow. exact IH.
   + unfold frozen_tail. apply lin3e59_chain.Fin_fzB. apply (Fin_app [S1]). exact (Fin_den []).
 - cbn [farS]. apply Fin_app. apply Fin_pow. exact (lin3e91_sweep.Fin_XO _).
Qed.
Local Opaque lin3e373_return.jumpSize lin3e366_join.depthD lin3e371_drain.throughD lin3e93_sweep.p4 lin3e35_kap.PK lin3e35_kap.P0K.
End Far.
End lin3e491_instances.

Module lin3h16_e507_guard.
Import lin3e28_cert lin3e223_place lin3e255_tick lin3e257_gate lin3e35_kap lin3e229_hit lin3e224_cross lin3h15_base lin3h16_e507_bill lin3h16_e507_seq.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e38_k2.kap2K lin3e227_relay.balanceAt.
Section Line.
Context {LINE_ : Line}.
Local Notation charge_window := (@lin3h16_e507_bill.charge_window LINE_).
Local Notation fee_hit := (@lin3h16_e507_seq.fee_hit LINE_).
Theorem fee_land ka d a h k u :
 (6<=ka)%nat -> (40+16*(2*d+3)<=12*ka)%nat -> (2*S h<=P0K ka)%nat ->
 (lands (root ka a h k) u (fee ka d) <->
  (0<=realHit ka d u /\ 2*realHit ka d u<=5*4^Z.of_nat (qHigh ka)) /\
  accepts ka d a h k=true).
Proof.
 intros K H L.
 change (lands (root ka a h k) u (fee ka d)) with (0<=hitValue (upperP ka) u (Z.of_N (fee ka d)) /\
    2*hitValue (upperP ka) u (Z.of_N (fee ka d))<=5*4^Z.of_nat (qHigh ka) /\
    winC (qHigh ka) a h k
     (Z.to_N (hitValue (upperP ka) u (Z.of_N (fee ka d))) mod 4^N.of_nat (S h))=true).
 rewrite (fee_hit ka d u K H).
 split.
 - intros (P & A & X). rewrite (charge_window ka d a h k u K L P) in X. tauto.
 - intros ((P & A) & X). rewrite (charge_window ka d a h k u K L P). tauto.
Qed.
End Line.
End lin3h16_e507_guard.

Module lin3h16_e512_guard.
Import lin3e35_kap lin3e508_dist lin3e510_size lin3e481_width lin3e507_bit lin3e224_cross lin3e512_cert lin3e255_tick lin3e257_gate lin3h15_base
 lin3h16_base lin3h16_e507_bill lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_hit lin3h16_e512_size lin3h16_e512_words.
Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K.
Section Line.
Context {LINE_ : Line}.
Local Notation fee_land := (@lin3h16_e507_guard.fee_land LINE_).
Local Notation carry_residue := (@lin3h16_e512_hit.carry_residue LINE_).
Local Notation carry_amount := (@lin3h16_e512_size.carry_amount LINE_).
Local Notation height_space := (@lin3h16_e512_size.height_space LINE_).
Local Notation carry_words := (@lin3h16_e512_words.carry_words LINE_).
Definition witness ka d := (ka+height d-1)%nat.
Theorem carry_accepts ka d : spanW ka d ->
 let h:=witness ka d in (2*S h<=P0K ka)%nat /\ accepts ka d h h 3=true.
Proof.
 intros K h. destruct (height_space ka d K) as [T J]. fold (witness ka d) h in J.
 destruct (carry_amount ka d K) as (y & E & L & U).
 assert (H:(4<=h)%nat) by (unfold h,witness,height,widthR;lia).
 assert (I:(S h=ka+height d)%nat) by (unfold h,witness,height,widthR;lia).
 assert (M:(8*y<4^N.of_nat (S h))%N).
 { apply N2Z.inj_lt. rewrite N2Z.inj_mul,radix_Z,I. exact U. }
 destruct (carry_words ka d y K E M) as (R & D & A & B & C).
 unfold spanW,spanT in K.
 assert (V:(2*S h<=P0K ka)%nat) by (clear - D H I K T h;lia).
 split;[exact V|]. unfold accepts. rewrite (carry_residue ka d (S h) (Z.of_N y) ltac:(clear - K;lia) V E),I.
 rewrite Z.mod_small by (clear - D H I J K L U h;lia). rewrite N2Z.id.
 replace (Z.to_N (2*sizeZ ka+4)) with (N.of_nat (qHigh ka)) by
   (rewrite <-size_value by (clear - K;lia);unfold qHigh;(clear - D H K h;lia)).
 apply higher_prices;try assumption;try (clear - H J L;lia).
 apply N2Z.inj_le. rewrite radix_Z,N2Z.inj_add,!N2Z.inj_mul,nat_N_Z.
 rewrite <-I,quad_step in U. change (Z.of_N 8) with 8. change (Z.of_N 7) with 7. lia.
Qed.
Definition fullRange ka d u :=
 0<=realHit ka d u /\ 2*realHit ka d u<=5*4^Z.of_nat (qHigh ka).
Theorem carry_lands ka d u : spanW ka d ->
 let h:=witness ka d in
 (lands (root ka h h 3) u (fee ka d) <-> fullRange ka d u).
Proof.
 intro K. destruct (carry_accepts ka d K) as [V A]. unfold spanW,spanT in K.
 intro h. unfold fullRange. rewrite fee_land by assumption || lia. fold h in A. tauto.
Qed.
End Line.
End lin3h16_e512_guard.

Module lin3h16_e512_range.
Import lin3e27_geo lin3e38_k2 lin3e504_age lin3e38_sz lin3e224_cross lin3e504_band lin3e38_fin lin3e229_hit lin3h15_base lin3h15_e504_hist
 lin3h15_e504_band lin3h15_e505_pay lin3h15_e505_survive lin3h16_base lin3h16_e507_bill lin3h16_e511_scale lin3h16_e512_guard.
Local Open Scope Z_scope.
Local Opaque kap2K.
Lemma age_more ka j x :
 lin3e504_age.aged ka (S j) x=lin3e27_geo.muL lin3e27_geo.lam2*lin3e504_age.aged ka j x+4*lin3e38_k2.kap2K ka.
Proof. reflexivity. Qed.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation due_band := (@lin3h15_e504_band.due_band LINE_).
Local Notation aged_band := (@lin3h15_e504_band.aged_band LINE_).
Local Notation written_exit := (@lin3h15_e505_survive.written_exit LINE_).
Definition payout ka d := exitPay ka (2*d+3) (S (S d)).
Lemma payout_age ka d : (6<=ka)%nat ->
 payout ka d=aged ka (S (S d)) (due ka (S d)).
Proof.
 intro K. unfold payout. rewrite written_exit by lia. unfold atAge.
 replace (2*d+3-S (S d))%nat with (S d) by lia.
 replace (2*d+3-S d)%nat with (S (S d)) by lia. reflexivity.
Qed.
Local Opaque aged due.
Lemma payment_grows ka d j : (6<=ka)%nat -> (40+8*(j+j+d)<=12*ka)%nat ->
 aged ka j (due ka d)<=aged ka (S j) (due ka (S d)).
Proof.
 intros K H. destruct (aged_band ka d j K H) as (_ & _ & V).
 assert (N:0<=vL lam2 (kap2K ka) (due ka d)) by
   (exact (proj2 (proj2 (due_band ka d K ltac:(lia))))).
 assert (M:vL lam2 (kap2K ka) (aged ka j (due ka d))<=
           vL lam2 (kap2K ka) (aged ka j (due ka (S d)))).
 { rewrite !aged_mass. apply Z.mul_le_mono_nonneg_l;[pose proof (two_rates j);lia|].
   rewrite due_step by exact K. clear - N. unfold vL,lam2 in *. lia. }
 rewrite age_more. clear - M V.
 unfold vL,muL,lam2 in *. lia.
Qed.
Theorem payout_range ka d : spanW ka d -> fullRange ka d (payout ka d).
Proof.
 unfold spanW,spanT. intro K. rewrite payout_age by lia.
 unfold fullRange,realHit,qHigh. apply hit_band;[apply regP2;lia| | | |].
 - split;[|apply payment_grows;lia].
   pose proof (proj1 (aged_band ka d (S d) ltac:(lia) ltac:(lia))). unfold lo2K in *. lia.
 - pose proof (proj1 (aged_band ka (S d) (S d) ltac:(lia) ltac:(lia))). unfold lo2K in *. lia.
 - pose proof (proj1 (proj2 (aged_band ka (S d) (S d) ltac:(lia) ltac:(lia)))).
   unfold D02K in *. lia.
 - pose proof (proj1 (proj2 (aged_band ka (S d) (S (S d)) ltac:(lia) ltac:(lia)))).
   unfold D02K in *. lia.
Qed.
End Line.
End lin3h16_e512_range.

Module lin3h17_e512_turn.
Import lin3e223_place lin3e257_div lin3h16_e512_turn lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h16_e507_seq lin3h16_e512_range.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged token lin3h15_e504_hist.due fee.
Section Line.
Context {LINE_ : Line}.
Local Notation last_shape := (@lin3h16_e512_turn.last_shape LINE_).
Definition refund ka d := (Z.to_N (token (upperP ka) (payout ka d) (fee ka d))-2)%N.
Lemma restart_fields ka d G :
 advance ka (2*d+3) (lastRow ka d G)=startRow (S (S d)) (refund ka d).
Proof. rewrite last_shape. unfold refund,payout,exitPay. reflexivity. Qed.
End Line.
End lin3h17_e512_turn.

Module lin3e512_turn.
Local Open Scope nat_scope.
Notation refund := (@lin3h17_e512_turn.refund false).
Notation restart_fields := (@lin3h17_e512_turn.restart_fields false).
Notation lastRow := (@lin3h16_e512_turn.lastRow false).
Notation last_shape := (@lin3h16_e512_turn.last_shape false).
Notation startRow := lin3h16_e512_turn.startRow.
End lin3e512_turn.

Module lin3e514_refresh.
Import lin3r_rules lin3r_round lin3c3_marker lin3d27_death lin3e9_inv lin3e9_ret lin3e13_turn lin3e20_asc lin3e223_place lin3e512_turn lin3e494_front
 lin3e506_wipe lin3e205_turn lin3e223_token lin3e506_follow lin3e494_place lin3e486_front lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3h15_e504_hist.due lin3e38_k2.kap2K lin3e38_k2.c2K lin3e257_div.bill
 upperP lin3h16_e512_range.payout lin3h16_e507_seq.fee lin3e227_relay.balanceAt.
Definition refreshed m v := startRow m (N.of_nat (v-2)).
Lemma place_returned ka b t X l r v Bs out :
 6<=ka -> 2*(2+t)+5<=b+2<=12*ka -> lowerTrail ka (b+2) t ->
 (3*p4 (upperP ka)<=Z.of_N X)%Z ->
 3<=v -> ge2 Bs ->
 gapsR Bs ([S0]^^(v-2) *> mk6 *> r)=[S0]^^(N.to_nat (X-2)) *> out ->
 let i:=b+2 in let w:=lowerGap ka i t X in
 (2*p4 (upperP ka)<=Z.of_nat w)%Z /\
 lin3w_wipe.CHr (ls (ls (two_in ka b l) (btoks (stripe ka b t))) (btoks Bs))
      [2;v] [Tp] r -[tm]->+ placed ka i (S t) l w out.
Proof.
 intros K F J U V GE Gap i w.
 assert (OK:Forall (le 2) ([2;v]++btoks Bs)).
 { constructor;[lia|]. constructor;[lia|exact (btoks_ge2 Bs GE)]. }
 assert (Side:rs (tl0 (lin3w_episodes.fw ([2;v]++btoks Bs) [Tp])) r =
    [S0]^^(N.to_nat (X-2)) *> out).
 { rewrite lin3d38_level0.fw_app,walk_blocks by (exact GE || apply lin3d38_level0.startsPO'_fw;reflexivity).
   rewrite lin3e205_turn.peel by exact V. exact Gap. }
 destruct (place_under ka b t X l out _ [Tp] r K F J U OK eq_refl Side) as (T & _ & P).
 split;[exact T|]. rewrite !lin3d27_death.CHr_ls. exact P.
Qed.
End lin3e514_refresh.

Module lin3e514_shift.
Import lin3r_round lin3c3_marker lin3e9_inv lin3e9_ret lin3e20_asc lin3e20_zone lin3e223_place lin3e221_loop lin3e137_cnt lin3e506_move
 lin3e500_amount lin3e500_rise lin3e500_join lin3e224_rear lin3e360_open lin3e506_cycle lin3e494_front lin3e223_token lin3e486_front lin3e500_up
 lin3e213_pair lin3e92_inv lin3e514_refresh lin3e222_pair.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e504_age.aged lin3e257_div.token lin3e230_cost.thirdGap lin3h15_e504_hist.due lin3e38_k2.kap2K lin3e38_k2.c2K lin3e257_div.bill
 lin3h16_e512_range.payout lin3h16_e507_seq.fee.
Definition returnPoint n Fb b u Bs v r :=
 lin3w_wipe.CHr
   (ls (ls (from_index (S n) Fb (b+8)) (btoks (stripe (level n) (b+6) (S (S u))))) (btoks Bs))
   [2;v] [Tp] r.
Theorem shift_return n Fb b u s m Bs v r out :
 let ka:=level n in
 6<=ka -> 2*(2+u)+5<=b -> b+14<=12*ka -> b+16<=cntA (S n) false ->
 stripeGate ka b u -> carryData ka b u s m -> 3<=v -> ge2 Bs ->
 gapsR Bs ([S0]^^(v-2) *> mk6 *> r)=[S0]^^(N.to_nat (bigToken s m-2)) *> out ->
 onStripe n Fb (returnPoint n Fb b u Bs v r) b u out.
Proof.
 intros ka K I J Count (Tr & Cy & d & H & Test) C V GE Gap.
 set (j:=b+8) in *. set (e:=S (S u)) in *.
 assert (D:2*(2+u)+5<=b /\ b+6<=12*ka) by lia.
 pose proof (amount_from_child ka b u s m K D C) as A.
 rewrite (saved_exact ka b u s m K D C) in Gap.
 set (l:=from_index (S n) Fb (b+16)).
 set (L:=two_in ka j (two_in ka (j+2) (two_in ka (j+4) l))).
 destruct (place_returned ka (b+6) e (saved_amount ka b u) L r v Bs out K
   ltac:(unfold e;lia) ltac:(replace (b+6+2) with j by (unfold j;lia);exact Tr)
   (proj1 A) V GE Gap) as (F & Move).
 replace (b+6+2) with j in F,Move by (unfold j;lia).
 assert (Z:S (S (sizeM ka))<=upperP ka)
  by (rewrite (proj1 (sizes_upper ka));unfold sizeM,PEof;lia).
 destruct (full_cycle ka j e (lowerGap ka j e (saved_amount ka b u)) l out (upperP ka)
   K ltac:(unfold j,e;lia) ltac:(unfold j;lia) Cy Z F)
   as ((W & G) & (B & _) & rho & a & Pay & Run).
 destruct (tested_ascent ka j (2+e) d (produced ka j e) rho a (saved_gap ka b u)
   l (stripe ka (j+6) (S (S e))) out K ltac:(clear - e;lia)
   ltac:(unfold expOK,j,e;(clear - I;lia)) ltac:(unfold j;(clear - J ka;lia)) H Test W Pay G B)
   as (_ & s' & x & C' & End).
 split;[exact (amount_from_child ka j e s' x K ltac:(unfold j,e;lia) C')|].
 exists s',x. split;[exact C'|].
 split;[exact (saved_balance ka b u s' x K (conj (proj1 D) J) A C')|].
 unfold returnPoint. rewrite (four_from n Fb b Count).
 exact (progress_trans _ _ _ _ Move (progress_trans _ _ _ _ Run End)).
Qed.
End lin3e514_shift.

Module lin3e529_shift.
Import Individual62 lin3r_rules lin3r_round lin3e9_inv lin3e9_ret lin3e20_zone lin3e223_place lin3e224_rear lin3e20_asc lin3c3_marker lin3e221_loop
 lin3e502_date lin3e514_shift lin3e525_bridge lin3e526_path lin3e526_left lin3e527_guard.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt btoks.
Theorem shift_all n Fb Q s m Bs y r Rt z :
 let ka:=level n in let b:=20+8*Q+8 in let u:=S (S (3+2*Q)) in
 resetRoom ka Q -> carryData ka b u s m -> ge2 Bs -> 3<=y ->
 gapsR Bs ([S0]^^(y-2) *> mk6 *> r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeft n Fb Q) (btoks Bs)) [2;y] [Tp] r -[tm]->+ dst /\
 freeAt n Fb Rt (S Q) z dst.
Proof.
 intros ka b u D C G V Gap.
 destruct (reset_gate n Q D) as (W & Count & Gate).
 destruct D as [K H]. fold ka in K,H.
 rewrite stripe_left by (fold ka;lia).
 replace (20+8*Q+16) with (20+8*Q+8+8) by lia.
 pose proof (shift_return n Fb b u s m Bs y r _ ltac:(unfold ka in K;lia)
   ltac:(unfold b,u;lia) W Count Gate C V G Gap) as Move.
 destruct Move as (A & s1 & w & Valid & Paid & Path).
 eexists. split;[exact Path|].
 unfold freeAt. fold ka.
 destruct (S Q <? first_date ka) eqn:J.
 - replace (20+8*S Q) with b by (unfold b;lia).
   replace (3+2*S Q) with u by (unfold u;lia).
   split;[exact A|exists s1,w;auto].
 - apply Nat.ltb_ge in J. apply mature_at;[exact K|exact J|fold ka;lia| |].
   all: replace (20+8*S Q) with b by (unfold b;lia);
        replace (3+2*S Q) with u by (unfold u;lia).
   + split;[exact A|exists s1,w;auto].
   + exists s,m. exact C.
Qed.
End lin3e529_shift.

Module lin3e529_room.
Import Individual62 lin3r_rules lin3r_round lin3e9_inv lin3e9_ret lin3e20_zone lin3e223_place lin3e224_rear lin3e227_relay lin3e20_asc lin3c3_marker
 lin3e221_loop lin3e502_date lin3e525_bridge lin3e525_relay lin3e526_path lin3e527_guard lin3e529_shift lin3e36_res lin3e96_ind lin3e223_cycle
 lin3e228_loop lin3e368_origin lin3e369_depth lin3e373_lift.
Local Open Scope nat_scope.
Local Opaque balanceAt btoks.
Theorem shift_room n Fb Q s m Bs y r Rt z :
 let ka:=level n in let b:=20+8*Q+8 in let u:=S (S (3+2*Q)) in
 roomAt n Q -> carryData ka b u s m -> ge2 Bs -> 3<=y ->
 gapsR Bs ([S0]^^(y-2) *> mk6 *> r)=[S0]^^(N.to_nat (bigToken s m-2)) *>
 denZ (upperP ka) z Rt ->
 exists dst,
 lin3w_wipe.CHr (ls (freeLeft n Fb Q) (btoks Bs)) [2;y] [Tp] r -[tm]->+ dst /\
 freeAt n Fb Rt (S Q) z dst.
Proof.
 intros ka b u D C G V Gap.
 destruct (lt_dec Q (first_date ka)) as [Early|Late].
 - assert (Range:resetRoom ka Q).
   { pose proof (Nat.Div0.mul_div_le (ka-12) 8) as B.
     change (8*first_date ka<=ka-12) in B. unfold resetRoom. lia. }
   exact (shift_all n Fb Q s m Bs y r Rt z Range C G V Gap).
 - assert (L:first_date ka<=Q) by lia.
   destruct D as [Count M].
   set (i:=20+8*Q) in *. set (t:=3+2*Q) in *. set (k:=18+4*Q) in *.
   assert (H:i0K ka+4<=firstIndex false k).
   { apply correct_date in L. unfold firstIndex,origin,k,i0K.
     pose proof (Nat.Div0.mul_div_le ka 2). lia. }
   assert (Id:relayIndex false k i) by (unfold relayIndex,i,firstIndex,k,origin;lia).
   assert (W:window ka i t 2) by exact (conj (current_range ka Q L) (conj (le_n _) M)).
   pose proof (window_both _ _ _ _ _ _ H Id W) as F.
   pose proof (window_checks ka _ _ _ ltac:(unfold ka,level;lia) W) as Ch.
   pose proof (proj1 (Ch 1 ltac:(lia))) as A. pose proof (proj1 (Ch 2 ltac:(lia))) as B.
   replace (i+8*1) with b in A by (unfold b;lia).
   replace (t+2*1) with u in A by (unfold u;lia).
   replace (i+8*2) with (nextEight b) in B by (unfold nextEight,b;lia).
   replace (t+2*2) with (twoExtra u) in B by (unfold twoExtra,u;lia).
   unfold freeLeft,freeAt. fold ka i t k.
   rewrite (proj2 (Nat.ltb_ge _ _) L),(proj2 (Nat.ltb_ge (S Q) (first_date ka)) ltac:(lia)).
   unfold mature. replace (18+4*S Q) with (fourMore k) in Count |- * by (unfold fourMore,k;lia).
   replace (20+8*S Q) with b by (unfold b,i;lia).
   replace (3+2*S Q) with u by (unfold u,t;lia).
   exact (lift_saved n false k _ b u (Lres (S n) Fb) r s m y Bs _
     H ltac:(unfold relayIndex in Id;unfold b;lia) Count F (le_n _) A B C V G Gap).
Qed.
End lin3e529_room.

Module lin3e529_join.
Import lin3e41_tow lin3e223_place lin3e227_relay lin3e279_rows lin3e281_clear lin3e203_ret lin3e366_train lin3e371_row lin3e25_body lin3e216_room
 lin3e221_loop lin3e233_mark lin3e255_depth lin3e525_bridge lin3e525_relay lin3e525_depth lin3e526_stop lin3r_rules lin3b2_rle lin3c3_marker
 lin3e529_rows lin3e529_room lin3e526_join lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3e257_div.token lin3r13_psi.psi p4 lin3e190_merge.mass lin3e529_amount.stopMass
 lin3e529_amount.stopValue lin3e230_cost.thirdGap lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair lin3e280_gap.coin
 lin3e258_forecast.forecast bigToken lin3e257_gate.outR quote.
Definition newRows ds ss r e :=
 zoneT ds (cleared ds ss r (Z.to_N (fst (quote ds ss r e)))) [].
Definition replaced ds ss r e h rear R :=
 let z:=sizeD (child_size ds) (e-2) in let cost:=snd (quote ds ss r e) in
 mk6 *> end_train z (Z.to_nat (Z.of_nat h-cost)) rear=den R 0inf.
Definition fundedResult ds ss r e :=
 let z:=sizeD (child_size ds) (e-2) in let pr:=quote ds ss r e in
 (p4 (S z)<=fst pr /\ 0<=snd pr<=power z)%Z.
Theorem restore_all n Fb R Q ds ss e h rear c :
 let ka:=level n in let i:=20+8*Q in let t:=3+2*Q in
 let r:=balanceAt ka i t in let z:=sizeD (child_size ds) (e-2) in
 roomAt n Q -> scales3 (child_size ds) (e-2) ->
 stored e h rear R -> Fin rear -> (2*power z<=Z.of_nat h)%Z ->
 atShort n Fb R Q ds ss c ->
 fundedResult ds ss r e /\
 exists dst T, c -[tm]->+ dst /\ replaced ds ss r e h rear T /\
 freeAt n Fb T (S Q) (newRows ds ss r e) dst.
Proof.
 intros ka i t r z D Scale Store Tail Budget (s & m & C & Stop).
 destruct (settle ds ss r s m _ e h rear R c Scale Store Budget Stop)
   as (v & f & Bs & (Lo & Val & Cost & Paid) & Ge & Run & Gap).
 fold z in Lo,Cost,Run. split;[unfold fundedResult;fold z;rewrite <-Val;auto|].
 assert (V:3<=v).
 { pose proof (compare_p4 1 (S z) ltac:(lia)) as B. change (4<=p4 (S z))%Z in B. lia. }
 assert (F:Fin (mk6 *> end_train z f rear)).
 { unfold end_train. apply Fin_app. apply Fin_pow. apply Fin_trainR.
   apply Fin_app. apply Fin_pow. exact Tail. }
 destruct F as (T & E). specialize (Gap T (upperP ka)). rewrite <-E in Gap.
 destruct (shift_room n Fb Q s m Bs v _ T _ D C Ge V Gap) as (dst & Path & Out).
 exists dst,T. split;[exact (evstep_progress_trans _ _ _ _ Run Path)|].
 split.
 - unfold replaced. fold z. rewrite <-Paid,Nat2Z.id. exact E.
 - unfold newRows. rewrite <-Val. replace (Z.to_N (Z.of_nat v)) with (N.of_nat v) by lia.
   exact Out.
Qed.
Theorem depth_restart depth n Fb R Q q z d ds row t c e h rear :
 let ka:=level n in let J:=Q+q in let p:=child_size (d::ds) in
 let r:=balanceAt ka (20+8*J) (3+2*J) in
 3<=depth -> q<turns depth -> roomAt n J ->
 bills ka Q q z (zoneT (d::ds) (row::t) []) ->
 dP d=upperP ka -> stops d ds row t r ->
 scales3 p (e-2) -> stored e h rear R -> Fin rear ->
 (2*power (sizeD p (e-2))<=Z.of_nat h)%Z ->
 freeAt n Fb R Q z c ->
 fundedResult (d::ds) (row::t) r e /\
 exists dst T, c -[tm]->+ dst /\ replaced (d::ds) (row::t) r e h rear T /\
 freeAt n Fb T (S J) (newRows (d::ds) (row::t) r e) dst.
Proof.
 intros ka J p r D I M U E V L T F B H.
 destruct (proj2 (depth_with_short depth D) n Fb R Q q z d ds row t c I
   (fun _=>earlier_room n (J-1) J ltac:(lia) M) U E V H) as (mid & P & X).
 destruct (restore_all n Fb R J (d::ds) (row::t) e h rear mid M L T F B X)
   as [Y (dst & R' & Path & A & Out)].
 split;[exact Y|]. exists dst,R'. exact (conj (progress_trans _ _ _ _ P Path) (conj A Out)).
Qed.
End lin3e529_join.

Module lin3e532_budget.
Import lin3e279_rows lin3e203_ret lin3e366_train lin3e216_room lin3e529_rows lin3e529_join lin3e213_train lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi p4 lin3e190_merge.mass lin3e529_amount.stopMass
 lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair lin3e223_place.bigToken lin3e257_exit.exitR
 lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin quote lin3e258_forecast.forecast lin3e229_hit.hitValue lin3e229_hit.hitY.
Definition creditAt i z f := (3*p4 i-2*power z<=Z.of_nat f)%Z.
Lemma growth z w : z<w -> (4*power z<=power w)%Z.
Proof.
 intro H. unfold power. rewrite <-!p4_eq,<-fourS. apply compare_p4. lia.
Qed.
Theorem spend i z w f :
 z<w -> w+3<=i -> creditAt i z f ->
 (2*power w<=Z.of_nat f)%Z /\
 forall g, (Z.of_nat f-power w<=Z.of_nat g)%Z -> creditAt i w g.
Proof.
 intros L A C. unfold creditAt in *.
 pose proof (growth _ _ L). pose proof (four_pos (z+3)).
 pose proof (compare_p4 _ _ A). unfold power in *. rewrite <-!p4_eq in *. split;[lia|intros;lia].
Qed.
Theorem credit_back i z e ds ss r f :
 z<sizeD (child_size ds) (e-2) ->
 creditAt i z f -> fundedResult ds ss r e ->
 let cost:=snd (quote ds ss r e) in
 creditAt i (sizeD (child_size ds) (e-2)) (Z.to_nat (Z.of_nat f-cost)).
Proof.
 intros H C (_ & _ & U) cost.
 unfold creditAt in *. pose proof (growth _ _ H).
 pose proof (four_pos (z+3)). unfold power in *. rewrite <-!p4_eq in *.
 pose proof (Z2Nat.id (Z.of_nat f-cost)). fold cost in U. lia.
Qed.
End lin3e532_budget.

Module lin3e539_unwind.
Import Individual62 lin3r_round lin3b2_rle lin3s3_ret lin3e9_inv lin3e9_ret lin3e20_zone lin3e34_tr lin3e41_tow lin3e223_place lin3e257_budget
 lin3e258_forecast lin3e280_gap lin3e281_clear lin3e20_asc lin3e537_drive lin3e520_gaps lin3e306_contact.
Local Open Scope nat_scope.
Fixpoint refill ds ss r y : list lev :=
 match ds,ss with
 | d::t,s::z=>lvOf (dP d) (empty_row d r s (coin d r s))::
    refill t z (forecast d r (brief s)) y
 | _,_=>fresh y
 end.
Lemma refill_step d ds r rs G g gf ss y R P :
 let s:lst:=(rs,G,Some g,Some gf) in
 runsZ P (refill (d::ds) (s::ss) r y) R=
 restored (dP d) r rs (coin d r s) (runsZ (Pnx P) (refill ds ss (forecast d r (brief s)) y) R).
Proof. reflexivity. Qed.
Local Opaque lin3e276_enter.measured_child coin forecast.
Theorem unwind_contact ds ss r s n l Rt dst C x v :
 pending ds ss r s n l Rt dst C x v ->
 contact_info C x v /\
 exists Bs, ge2 Bs /\ dst=contact_at C x v (ls l (btoks Bs)) (den Rt 0inf) /\
 forall y R P, gapsR Bs ([S0]^^(y-2) *> den R 0inf)=
 [S0]^^(N.to_nat (bigToken s n-2)) *> denZ P (refill ds ss r y) R.
Proof.
 revert ss r s n l. induction ds as [|d t IH];intros ss r s n l T.
 - destruct ss;[|contradiction]. destruct T as (_ & I & E). split;[exact I|].
   exists [bigToken s n]. split.
   + unfold ge2. constructor;[unfold bigToken;lia|constructor].
   + split;[exact E|]. intros y R P.
     pose proof (restore_row C r [] s n [bigToken s n] (N.of_nat y) R eq_refl) as A.
     replace (N.to_nat (N.of_nat y-2)) with (y-2) in A by lia.
     unfold restored in A. replace (N.of_nat y-2)%N with (N.of_nat (y-2)) in A by lia.
     exact A.
 - destruct ss as [|[[[rs G] [g|]] [gf|]] z];try contradiction.
   destruct T as (Bs & u & m & X & Y & M & T).
   set (row:=(rs,G,Some g,Some gf)) in *.
   set (r':=forecast d r (brief row)).
   destruct (IH z r' u m (ls l (btoks Bs)) T) as (I & Us & Ge & E & A).
   split;[exact I|]. exists (Us++Bs). split;[apply Forall_app;exact (conj Ge Y)|].
   split.
   + rewrite btoks_app,ls_app3. exact E.
   + intros y R P. rewrite lin3e9_ret.gapsR_app,(A y R (Pnx P)).
     unfold denZ,row. rewrite refill_step,(child_coin d r rs G g gf u m M).
     exact (restore_row _ _ _ _ _ _ (coin d r row) (runsZ (Pnx P) (refill t z r' y) R) X).
Qed.
End lin3e539_unwind.

Module lin3e540_cross.
Import lin3e20_zone lin3e34_tr lin3e41_tow lin3e257_budget lin3e258_forecast lin3e526_child lin3e42_fast lin3e537_cross lin3e537_drive lin3e306_gap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e223_place.bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e271_full.train_cost lin3e229_hit.hitY
 lin3e229_hit.hitValue forecast.
Inductive descend : nat -> list ldat -> list lst -> Z -> nat -> Z -> Z -> Prop :=
| touch w x v : RegA (dP w) -> loneAdmission w x -> short_gap (dP w) v ->
    descend (dP w) [] [] x (dP w) x v
| through w ds ss r rs G g gf C x v :
   let row:lst:=(rs,G,Some g,Some gf) in
   charged w r rs G g gf ->
   descend (Pnx (dP w)) ds ss (forecast w r (brief row)) C x v ->
   descend (dP w) (w::ds) (row::ss) r C x v.
Lemma descend_sound P ds ss r C x v :
 descend P ds ss r C x v -> drives P ds ss r C x v.
Proof.
 intro D. induction D.
 - exact (final_drive _ _ _ H H0 H1).
 - exact (lift_drive _ _ _ _ _ _ _ _ _ _ _ H IHD).
Qed.
End lin3e540_cross.

Module lin3e540_touch.
Import lin3e9_inv lin3e20_zone lin3e41_tow lin3e223_place lin3e227_relay lin3e203_ret lin3e359_return lin3e371_row lin3e216_room lin3e221_loop
 lin3e525_bridge lin3e525_relay lin3e526_path lin3r_rules lin3r_round lin3b2_rle lin3c3_marker lin3e476_step lin3e491_instances lin3e371_end
 lin3e532_budget lin3e306_descend lin3e306_contact lin3e299_loose lin3e539_limit lin3e539_unwind lin3e521_scale lin3e306_gap lin3e529_room
 lin3e540_cross lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque balanceAt btoks lin3e237_value.price3 lin3r13_psi.psi p4 lin3e190_merge.mass lin3e529_amount.stopMass lin3e529_amount.stopValue
 lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair bigToken lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token
 lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund lin3h16_e512_range.payout lin3e280_gap.coin
 lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue lin3e258_forecast.forecast.
Section Far. Context {ic:lin3e476_step.Far}.
Definition trainAt i (db:bool) p R :=
 exists f bare j, reserve_at bare j=i /\ creditAt i p f /\
 mk6 *> (if db then trainE p f (right_at bare j)
         else end_train p f (right_at bare j))=den R 0inf.
Definition stage n Fb i Q db p z c :=
 exists R, trainAt i db p R /\ freeAt n Fb R Q z c.
Definition atDate ka Q := balanceAt ka (20+8*Q) (3+2*Q).
Theorem contact_step n Fb Q ds ss C x v c p i :
 let ka:=level n in let r:=atDate ka Q in let e:=dbHeight C p in
 roomAt n Q -> spacing C p -> e+3<=i ->
 descend (upperP ka) ds ss r C x v ->
 stage n Fb i Q false p (zoneT ds ss [loose C v]) c ->
 exists dst, c -[tm]->+ dst /\
 stage n Fb i (S Q) true e (refill ds ss r (Z.to_nat (reward C p x v))) dst.
Proof.
 intros ka r e Reset Space Budget D0 (R & (f & bare & j & Idx & Money & Eq) & F).
 change (mk6 *> end_train p f (right_at bare j)=den R 0inf) in Eq.
 destruct (free_up _ _ _ _ _ _ F) as (s & m & Y0 & Data & A & B & ->).
 destruct (descend_sound _ _ _ _ _ _ _ D0 s m Y0 A B (freeLeft n Fb Q) R)
   as (mid & Move & H).
 destruct (unwind_contact _ _ _ _ _ _ _ _ _ _ _ H) as ((Band & Ready) & Bs & Ge & E & Gap).
 pose proof (db_scale _ _ Space) as Size.
 destruct Space as (L & U).
 assert (D:p<e) by (unfold e;unfold PEof in *;clear - Size U;lia).
 destruct (spend i p e f D Budget Money) as (Room & Pay).
 set (h:=lin3e306_descend.left_gap C v).
 destruct (train_stop (PEof C) p (lin3e306_gap.deficit C x h) (contact_mass C x h)
   (ls (freeLeft n Fb Q) (btoks Bs)) f (right_at bare j) L ltac:(clear - U;lia)
   Band Ready ltac:(change (power e<=Z.of_nat f)%Z;clear - Room;lia))
   as (y & b & (Big & Token & Balance & Cost) & Run).
 rewrite Eq in Run. unfold contact_at in E. unfold h in Run. rewrite <-E in Run.
 destruct (store_train e b (right_at bare j) y (right_finite bare j)) as (T & Store & _).
 specialize (Gap y T (upperP ka)). unfold stored in Store. rewrite <-Store in Gap.
 change (p4 (S e)<=Z.of_nat y)%Z in Big.
 assert (Y:3<=y).
 { pose proof (compare_p4 1 (S e) ltac:(lia)) as U1.
   change (4<=p4 (S e))%Z in U1. clear - U1 Big. lia. }
 destruct (shift_room n Fb Q s m Bs y (trainE e b (right_at bare j)) T _ Reset Data Ge Y Gap)
   as (dst & Path & Out).
 exists dst. split.
 - exact (progress_trans _ _ _ _ Move (evstep_progress_trans _ _ _ _ Run Path)).
 - exists T. split.
   + exists b,bare,j. exact (conj Idx (conj (Pay b Balance) Store)).
   + change (Z.of_nat y=reward C p x v) in Token. rewrite <-Token,Nat2Z.id. exact Out.
Qed.
End Far.
End lin3e540_touch.

Module lin3e544_head.
Import lin3e34_tr lin3e41_tow lin3e223_place lin3e9_unit lin3e504_class lin3e505_clock lin3e525_tick lin3e259_index lin3e11_inv.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass bigToken
 lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast KR.
Definition solid P := Forall (fun x=>(4100<=KR P+4-3*x)%Z).
Lemma budget_solid f r rs :
 budgeted f r rs -> solid (dP f) rs /\ solid (dP f) (newL (dP f) r rs).
Proof.
 intros [(_ & _ & _ & _ & _ & H & _) [_ [B C]]].
 split;unfold solid;rewrite Forall_forall in *.
 - intros x T. apply H. exact (B x T).
 - intros x T. apply H. exact (proj1 (C x T)).
Qed.
Lemma uniquely_read P rs us :
 solid P rs -> gapsOf P rs=gapsOf P us -> rs=us.
Proof.
 intro F. revert us. induction F as [|x l H T IH];intros [|y t] E;try discriminate;[reflexivity|].
 injection E as A B. change (Z.to_N (KR P+4-3*x)=Z.to_N (KR P+4-3*y)) in A. f_equal;[lia|exact (IH _ B)].
Qed.
Definition rootShape ka Q z :=
 let P:=upperP ka in
 exists rs G a b t,
 z=lvOf P (rs,G,a,b)::t /\ solid P rs /\
 rs=writes ka Q (markerAt 2 Q) /\
 ordinary Q (length rs,G,a,b).
Lemma read_root ka Q rs G a b t :
 rootShape ka Q (lvOf (upperP ka) (rs,G,a,b)::t) ->
 rs=writes ka Q (length rs) /\ ordinary Q (length rs,G,a,b).
Proof.
 intros (us & U & i & j & s & Eq & F & E & O).
 change ((gapsOf (upperP ka) rs++[G],a,b)::t=(gapsOf (upperP ka) us++[U],i,j)::s) in Eq.
 injection Eq as X -> -> _.
 apply (f_equal (@removelast N)) in X. rewrite !removelast_last in X.
 symmetry in X. pose proof (uniquely_read _ _ _ F X). subst rs.
 split;[|exact O]. destruct O as [_ B]. change (length us=markerAt 2 Q) in B.
 rewrite B. exact E.
Qed.
End lin3e544_head.

Module lin3e546_all.
Import lin3e223_place lin3e502_date lin3e503_direct lin3e38_fin lin3e255_tick lin3e504_class lin3e504_update lin3e505_clock lin3e525_tick
 lin3e525_root lin3e504_hist lin3e504_band lin3e505_pay lin3e505_cross lin3e546_band.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass bigToken
 lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR lin3e38_k2.kap2K lin3e38_k2.c2K.
Notation all_dates := (@lin3x03_u_e546_all.all_dates false).
Lemma must_fit ka Q m i j k :
 6<=ka -> m<=Q ->
 budgeted (root ka i j k) (due ka Q) (writes ka Q m) ->
 fitsLast ka Q m.
Proof.
 intros K M (_ & _ & _ & H).
 rewrite rewrite_row in H by assumption. unfold lin3h15_e504_class.writes in H.
 rewrite Forall_map,Forall_forall in H.
 assert (J:In m (seq 0 (S m))) by (apply in_seq;lia).
 pose proof (proj2 (proj1 (H m J))) as A.
 rewrite written_value in A by lia. exact A.
Qed.
End lin3e546_all.

Module lin3e546_gate.
Import lin3e20_zone lin3e34_tr lin3e223_place lin3e503_direct lin3e38_fin lin3e255_tick lin3e504_class lin3e505_clock lin3e525_pass lin3e525_tick
 lin3e525_plan lin3e259_index lin3e27_geo lin3e540_touch lin3e38_k2 lin3e504_hist lin3e505_pay lin3e546_band lin3e544_head lin3e546_all.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair bigToken lin3e257_exit.exitR
 lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR kap2K c2K.
Notation rootLimit := (@lin3h17_e546_gate.rootLimit false).
Notation limit_iff := (@lin3h17_e546_gate.limit_iff false).
Definition rootTests ka Q rs (a:option N) :=
 let P:=upperP ka in let r:=atDate ka Q in
 (forall i j k, budgeted (root ka i j k) r rs) /\
 match a with
 | Some _ => merge_test P (D02K ka) (lastPaid P r rs)
 | None => True
 end.
Theorem exact_payments ka Q rs G a b t :
 6<=ka -> rootShape ka Q (lvOf (upperP ka) (rs,G,a,b)::t) ->
 (rootTests ka Q rs a <-> rootLimit ka Q).
Proof.
 intros K I. destruct (read_root _ _ _ _ _ _ _ I) as [E O].
 pose proof (proj2 O) as X. change (length rs=markerAt 2 Q) in X.
 pose proof (old_enough _ _ O) as M. change (length rs<=Q) in M.
 unfold rootTests,atDate. rewrite <-amount_at,E,limit_iff,<-X by assumption.
 split.
 - intros [B _]. exact (must_fit _ _ _ _ _ _ K M (B 0 0 0)).
 - intro H. destruct (all_dates _ _ _ _ _ _ K H O) as [L F]. split.
   + assert (U:4<=upperP ka) by (unfold upperP,Pnx;lia).
     intros i j k. exact (conj (root_ok ka i j k ltac:(lia)) (conj U (lower_tested _ _ _ _ _ U L))).
   + destruct a;[|constructor]. unfold lastPaid. rewrite last_out by assumption. exact F.
Qed.
End lin3e546_gate.

Module lin3e547_product.
Import lin3e38_fin lin3e259_index lin3e27_geo lin3e38_k2 lin3e504_hist lin3e546_gate.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair lin3e223_place.bigToken
 lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR kap2K c2K.
Definition startMass ka := vL lam2 (kap2K ka) (due ka 0).
Definition limitMass ka := vL lam2 (kap2K ka) (M2K ka).
Definition increase Q :=
 let m:=markerAt 2 Q in muL lam2^Z.of_nat m*lam2^Z.of_nat (Q-m).
Theorem full_limit ka Q :
 rootLimit ka Q <-> increase Q * startMass ka<=limitMass ka.
Proof.
 unfold lin3h17_e546_gate.rootLimit,increase,startMass,limitMass. cbv zeta.
 set (m:=markerAt 2 Q).
 assert (H:(m<=Q)%nat) by (unfold m,markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 replace (lam2^Z.of_nat Q) with (lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)).
 2:{ rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 set (t:=vL lam2 (kap2K ka) (due ka 0)).
 replace (muL lam2^Z.of_nat m*(lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)*t))
    with (lam2^Z.of_nat m*(muL lam2^Z.of_nat m*lam2^Z.of_nat (Q-m)*t)) by ring.
 rewrite <-Z.mul_le_mono_pos_l by (apply Z.pow_pos_nonneg;unfold lam2;lia). reflexivity.
Qed.
End lin3e547_product.

Module lin3e547_amount.
Import lin3e227_relay lin3e525_plan lin3e38_sz lin3e309_rate lin3e309_normalize lin3e309_factors lin3e83_law lin3e134_tok lin3e38_l1c lin3e224_balance
 lin3e224_class lin3e224_guard lin3e92_inv lin3e547_product.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass lin3e529_amount.stopMass
 lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair lin3e223_place.bigToken lin3e257_exit.exitR
 lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR lin3e38_k2.kap2K lin3e38_k2.c2K.
Lemma sizeStart ka : (6<=ka)%nat ->
 2^105*Yq ka 20 5*root_power ka<=startMass ka*base_power ka<=
 2^109*Yq ka 20 5*root_power ka.
Proof.
 intro H. assert (K:(3<=ka)%nat) by lia.
 assert (F:expOK 20 5) by (unfold expOK;lia).
 unfold startMass,root_power. rewrite amount_at. unfold balanceAt. change (20+8*0)%nat with 20%nat. change (2+(3+2*0))%nat with 5%nat.
 rewrite factor_balance,(vv_tok ka K 20 5 ltac:(lia) F),raised_power.
 replace (magnify ka*(17*Yq ka 20 5*(5*Bq ka-1)))
  with (magnify ka*(17*(5*Bq ka-1))*Yq ka 20 5) by ring.
 apply normalized.
 - exact (proj1 (lin3e134_tok.A_big ka K)).
 - apply base_four.
 - apply lin3e92_inv.Yq_pos;auto;lia.
 - unfold magnify. apply magnification.
   + exact (lin3e38_sz.A_big _ (lin3e38_sz.regP ka K)).
   + unfold upperSlope. rewrite (FF_A ka K). reflexivity.
 - exact (cubic_factor _ K).
Qed.
Lemma firstY ka :
 2^(2*Z.of_nat ka+94)<=Yq ka 20 5<=2^(2*Z.of_nat ka+98).
Proof.
 unfold Yq,cqK,uK. rewrite !p2_pow,lin3e134_tok.pow4_2 by lia.
 change (Z.of_nat (5-2)) with 3. change (Z.of_nat 20) with 20.
 rewrite !Z.pow_add_r by lia.
 pose proof (Z.pow_pos_nonneg 2 (2*Z.of_nat ka) ltac:(lia) ltac:(lia)).
 lia.
Qed.
End lin3e547_amount.

Module lin3e547_rate.
Import lin3e259_index lin3e27_geo lin3e547_product.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair lin3e223_place.bigToken
 lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR lin3e38_k2.kap2K lin3e38_k2.c2K.
Definition L0 := lam2.
Definition L1 := muL lam2.
Lemma rates :
 2^2303<=L0^64 /\ L0<=2^36 /\ 2^2431<=L1^64 /\ L1<=2^38.
Proof. vm_compute. repeat split;discriminate. Qed.
Lemma speed Q :
 2^(2367*Z.of_nat Q)<=increase Q^64 /\ increase Q<=2^(37*Z.of_nat Q+1).
Proof.
 set (m:=markerAt 2 Q).
 assert (M:(m<=Q /\ Q<=2*m<=Q+1)%nat).
 { unfold m,markerAt. pose proof (Nat.div_mod (Q+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (Q+1) 2 ltac:(lia)). lia. }
 assert (p2:forall n,0<=2^n) by (intro;apply Z.pow_nonneg;discriminate).
 destruct rates as (A & B & C & D).
 change (2^(2367*Z.of_nat Q)<=(L1^Z.of_nat m*L0^Z.of_nat (Q-m))^64 /\
   L1^Z.of_nat m*L0^Z.of_nat (Q-m)<=2^(37*Z.of_nat Q+1)).
 assert (U:0<=L0 /\ 0<=L1) by (unfold L0,L1,muL,lam2;(clear;lia)).
 split.
 - rewrite Z.pow_mul_l,<-!Z.pow_mul_r by (clear;lia).
   rewrite (Z.mul_comm (Z.of_nat m) 64),(Z.mul_comm (Z.of_nat (Q-m)) 64).
   rewrite !Z.pow_mul_r by (clear;lia).
   transitivity ((2^2431)^Z.of_nat m*(2^2303)^Z.of_nat (Q-m)).
   + rewrite <-!Z.pow_mul_r,<-Z.pow_add_r by (clear;lia). apply Z.pow_le_mono_r;[reflexivity|clear - M;lia].
   + apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg,p2|apply Z.pow_le_mono_l;exact (conj (p2 _) C)|apply Z.pow_nonneg,p2|apply Z.pow_le_mono_l;exact (conj (p2 _) A)].
 - transitivity ((2^38)^Z.of_nat m*(2^36)^Z.of_nat (Q-m)).
   + apply Z.mul_le_mono_nonneg;[apply Z.pow_nonneg,U|apply Z.pow_le_mono_l;exact (conj (proj2 U) D)|apply Z.pow_nonneg,U|apply Z.pow_le_mono_l;exact (conj (proj1 U) B)].
   + rewrite <-!Z.pow_mul_r,<-Z.pow_add_r by (clear;lia). apply Z.pow_le_mono_r;[reflexivity|clear - M;lia].
Qed.
End lin3e547_rate.

Module lin3e547_unit.
Import lin3e27_geo lin3e309_factors lin3e83_law lin3e547_product lin3e547_amount lin3e547_rate.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair lin3e223_place.bigToken
 lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e9_unit.KR lin3e38_k2.kap2K lin3e38_k2.c2K startMass limitMass.
Definition slow Q := 2367*Z.of_nat Q/64.
Lemma lower_speed Q : 2^slow Q<=increase Q.
Proof.
 assert (P:0<increase Q).
 { unfold increase. apply Z.mul_pos_pos;apply Z.pow_pos_nonneg;unfold muL,lam2;lia. }
 apply Z.le_ngt. intro E.
 pose proof (Z.pow_lt_mono_l (increase Q) (2^slow Q) 64 ltac:(lia) ltac:(lia)) as T.
 refine (Z.lt_irrefl _ (Z.le_lt_trans _ _ _ _ T)).
 rewrite <-Z.pow_mul_r by (unfold slow;lia).
 eapply Z.le_trans;[|exact (proj1 (speed Q))]. apply Z.pow_le_mono_r;unfold slow;lia.
Qed.
Lemma initial_ratio ka : (6<=ka)%nat ->
 let X:=root_power ka in let B:=base_power ka in
 0<X /\ 0<B /\ 0<startMass ka /\
 2^(199+2*Z.of_nat ka)*X<=startMass ka*B<=2^(207+2*Z.of_nat ka)*X.
Proof.
 intros K X B. assert (U:0<X) by (unfold X,root_power;apply Z.pow_pos_nonneg;lia).
 assert (V:0<B) by (unfold B,base_power,pK;apply Z.pow_pos_nonneg;lia).
 pose proof (firstY ka) as [A C].
 destruct (sizeStart ka K) as [L H]. fold X B in L,H.
 assert (D:2^(199+2*Z.of_nat ka)*X<=startMass ka*B).
 { eapply Z.le_trans;[|exact L]. apply Z.mul_le_mono_nonneg_r;[lia|].
   replace (199+2*Z.of_nat ka) with (105+(2*Z.of_nat ka+94)) by lia.
   rewrite Z.pow_add_r by lia. apply Z.mul_le_mono_nonneg_l;lia. }
 split;[exact U|]. split;[exact V|]. split.
 - pose proof (Z.pow_pos_nonneg 2 (199+2*Z.of_nat ka) ltac:(lia) ltac:(lia)). nia.
 - split;[exact D|]. eapply Z.le_trans;[exact H|]. apply Z.mul_le_mono_nonneg_r;[lia|].
   replace (207+2*Z.of_nat ka) with (109+(2*Z.of_nat ka+98)) by lia.
   rewrite Z.pow_add_r by lia. apply Z.mul_le_mono_nonneg_l;lia.
Qed.
End lin3e547_unit.

Module lin3e512_range.
Local Open Scope nat_scope.
Notation payout := (@lin3h16_e512_range.payout false).
Notation age_more := lin3h16_e512_range.age_more.
End lin3e512_range.

Module lin3h16_e513_gap.
Import lin3e223_place lin3e38_fin lin3e257_budget lin3e230_cost lin3e512_turn lin3e232_upper lin3e230_tight lin3e391_range lin3e42_fast lin3e93_sweep
 lin3h15_base lin3h15_e504_update lin3h15_e504_band lin3h15_e505_pay lin3h15_e505_step lin3h16_base lin3h16_e507_seq lin3h16_e511_scale
 lin3h16_e512_turn.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3h16_e512_range.payout lin3e257_div.token thirdGap
 lin3e257_div.bill lin3h15_e504_hist.due fee.
Section Line.
Context {LINE_ : Line}.
Local Notation written_band := (@lin3h15_e504_band.written_band LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Local Notation exit_positive := (@lin3h16_e507_seq.exit_positive LINE_).
Definition lock ka d j := far ka d (N.of_nat (j-2)).
Definition saved ka d j := thirdGap (upperP ka) (lock ka d j).
Lemma lock_value ka d j :
 lock ka d j=frozen (upperP ka) j (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)).
Proof.
 cbv beta iota zeta delta [lock far lastRow advance startRow localNext snd frozen exitPay].
 reflexivity.
Qed.
Lemma draw_band ka Q i : (6<=ka)%nat -> (40+16*S Q<=12*ka)%nat -> (i<=Q)%nat ->
 0<=exitPay ka Q i /\ 4*exitPay ka Q i<=4^Z.of_nat (upperP ka).
Proof.
 intros K H I. split;[exact (exit_positive _ _ _ K H I)|].
 rewrite <-mark_out by exact K. unfold mark.
 pose proof (proj1 (proj2 (written_band ka (S Q) i K H ltac:(lia)))).
 unfold D02K in *. lia.
Qed.
Lemma saved_limits ka d j : spanW ka d ->
 2*(2+3072*(p4 (upperP ka)*p4 (upperP ka)))<=Z.of_nat j ->
 Z.of_nat j<=2*saved ka d j /\ saved ka d j<=Z.of_nat j+32*p4 (upperP ka).
Proof.
 unfold spanW,spanT. intros K L. unfold saved. rewrite lock_value.
 destruct (draw_band ka (2*d) d ltac:(lia) ltac:(lia) ltac:(lia)) as [A B].
 destruct (draw_band ka (2*d+1) (S d) ltac:(lia) ltac:(lia) ltac:(lia)) as [C D].
 split.
 - apply lower_at;[exact (regA_PL ka 1 ltac:(lia))|exact L|exact A|exact D].
 - exact (frozen_upper ka j _ _ ltac:(lia) B C).
Qed.
End Line.
End lin3h16_e513_gap.

Module lin3h17_e513_gap.
Import lin3e223_place lin3e257_div lin3h15_base lin3h16_e507_seq lin3h16_e512_range lin3h16_e513_gap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged token lin3e230_cost.thirdGap bill lin3h15_e504_hist.due payout
 fee.
Section Line.
Context {LINE_ : Line}.
Definition cost ka d := bill (upperP ka) (payout ka d) (fee ka d)/15.
Definition rest ka d j := saved ka d j-cost ka d.
End Line.
End lin3h17_e513_gap.

Module lin3e513_gap.
Local Open Scope nat_scope.
Notation cost := (@lin3h17_e513_gap.cost false).
Notation rest := (@lin3h17_e513_gap.rest false).
Notation saved := (@lin3h16_e513_gap.saved false).
Notation lock_value := (@lin3h16_e513_gap.lock_value false).
Notation draw_band := (@lin3h16_e513_gap.draw_band false).
End lin3e513_gap.

Module lin3h17_e514_place.
Import lin3e20_zone lin3e223_place lin3e299_loose lin3h15_base lin3h17_e513_gap.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e504_age.aged lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e257_div.token lin3e230_cost.thirdGap lin3e257_div.bill
 lin3h15_e504_hist.due lin3h16_e512_range.payout lin3h16_e507_seq.fee.
Section Line.
Context {LINE_ : Line}.
Local Opaque upperP.
Definition placed ka d v := loose (Pnx (upperP ka)) (rest ka d v).
End Line.
End lin3h17_e514_place.

Module lin3e514_place.
Local Open Scope nat_scope.
Notation placed := (@lin3h17_e514_place.placed false).
End lin3e514_place.

Module lin3h17_e515_fund.
Import lin3e223_place lin3e257_budget lin3e512_turn lin3e288_reserve lin3h15_base lin3h15_e505_pay lin3h15_e505_step lin3h16_e512_turn.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque upperP lin3e38_k2.kap2K lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e504_age.aged lin3h16_e512_range.payout lin3e257_div.token
 lin3e230_cost.thirdGap lin3h16_e507_seq.fee lin3h15_e504_hist.due.
Section Line.
Context {LINE_ : Line}.
Local Opaque lin3e257_div.bill.
Lemma far_save ka d G :
 far ka d G=save (upperP ka) G (exitPay ka (2*d) d) (exitPay ka (2*d+1) (S d)).
Proof.
 cbv beta iota zeta delta [far lastRow advance startRow localNext snd save hold exitPay].
 reflexivity.
Qed.
End Line.
End lin3h17_e515_fund.

Module lin3e515_fund.
Local Open Scope nat_scope.
Notation far_save := (@lin3h17_e515_fund.far_save false).
End lin3e515_fund.

Module lin3e516_origin.
Import lin3e27_geo lin3e504_hist lin3e504_update lin3e38_k2 lin3e505_pay lin3e504_age lin3e512_range lin3e39_link lin3e237_affine.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque c2K lin3e227_relay.balanceAt lin3h16_e512_range.payout lin3h16_e507_seq.fee lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap
 kap2K aged lin3h15_e504_hist.due lin3e223_place.upperP.
Notation rise_mark := (@lin3h17_e516_origin.rise_mark false).
Definition anchor ka d := aged ka (d-1) (due ka d).
End lin3e516_origin.

Module lin3e516_price.
Import lin3e9_unit lin3e9_inv lin3e34_tr lin3e223_place lin3e227_upper lin3e257_div lin3e229_hit lin3e230_cost lin3e505_pay lin3e507_seq
 lin3e512_range lin3e512_turn lin3e42_fast lin3e508_dist lin3e511_scale lin3e513_gap lin3e237_value lin3e514_place lin3e297_threshold lin3e288_reserve
 lin3e515_fund lin3e229_test lin3e39_link lin3e237_cycle lin3e516_origin.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e38_k2.c2K lin3e227_relay.balanceAt lin3h16_e512_range.payout token bill thirdGap lin3e38_k2.kap2K lin3e504_age.aged
 lin3h15_e504_hist.due upperP KR lin3e27_merge.OGc lin3e27_merge.PEc lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD lin3h16_e507_seq.fee.
Lemma save_exact P G a b :
 RegA P -> rich P G -> 0<=a -> 0<=b -> 4*b<=4^Z.of_nat P ->
 Z.of_N (save P G a b)=Z.of_N G-8+4*a-KR P-tollL P-MRof P b.
Proof.
 intros R H A B U.
 pose proof (cost_merge _ _ R U) as L.
 pose proof (lin3e297_threshold.merge_floor P b R B) as V.
 pose proof (quad_pos (P+P)) as T. rewrite quad_plus in T,V.
 unfold rich in H. unfold save,hold,gz,MRof in *. cbv zeta.
 rewrite !Z2N.id by lia. lia.
Qed.
Local Transparent thirdGap bill.
End lin3e516_price.

Module lin3e549_fee.
Import lin3e39_link lin3e41_tow lin3e237_value lin3e229_hit lin3e230_cost lin3e257_div lin3e271_full lin3e288_reserve lin3e42_fast lin3e34_tr
 lin3e516_price lin3e525_tick lin3e259_origin lin3e288_class.
Local Open Scope Z_scope.
Definition trainAt d x :=
 train_cost (dP d) (rbG (dlam d) (dkap d) x) (rcG (dlam d) (dkap d) x).
Definition fromRow d x :=
 token (dP d) (rdG (dlam d) (dkap d) x) (trainAt d x).
Definition toRow d x G :=
 further (dP d) (rdG (dlam d) (dkap d) x) (trainAt d x)
   (save (dP d) G (reG (dlam d) (dkap d) x) (rbG (dlam d) (dkap d) x)).
Definition payable4 d x :=
 let l:=dlam d in let k:=dkap d in
 0<=reG l k x /\ 0<=rbG l k x<=dM d /\ 0<=rcG l k x /\ 0<=rdG l k x.
Local Opaque token thirdGap bill.
Lemma train_eq d x :
 LvD d -> payable4 d x ->
 Z.of_N (trainAt d x)=hitCost (dP d) (rbG (dlam d) (dkap d) x) (rcG (dlam d) (dkap d) x).
Proof. intros D (_ & [B _] & C & _). exact (train_price d _ _ D B C). Qed.
Lemma fromRow_exact d x :
 LvD d -> payable4 d x -> 15*(fromRow d x-6)=income d x.
Proof.
 intros D H. unfold fromRow. rewrite (proj1 (exact_fees _ _ _)).
 unfold yield3,price3. rewrite train_eq by assumption.
 unfold income,EXG,Psi15G,g3G,hitCost. cbv zeta. ring.
Qed.
Local Transparent thirdGap bill.
Lemma toRow_exact d x G :
 LvD d -> RegA (dP d) -> payable4 d x -> rich (dP d) G ->
 15*toRow d x G=15*Z.of_N G+linkPhi d x.
Proof.
 intros D R H T. pose proof H as (A & [B U] & C & X).
 pose proof (max_width d D) as M.
 pose proof (proj2 (exact_fees (dP d) (rdG (dlam d) (dkap d) x) (trainAt d x))) as F.
 unfold toRow,further,thirdGap.
 rewrite save_exact by (try assumption;lia).
 rewrite Z.mul_sub_distr_l,F. unfold bill,price3. rewrite train_eq by assumption.
 unfold linkPhi,phiG,gfG,EBG,Psi15G,g3G,hitCost,MRof,pc3. cbv zeta. ring.
Qed.
End lin3e549_fee.

Module lin3e549_error.
Import lin3e41_tow lin3e288_reserve lin3e42_fast lin3e27_geo lin3e39_link lin3e39_inst lin3e549_fee lin3e302_pure lin3e549_weight.
Local Open Scope Z_scope.
Definition deviation d x G := Z.of_N G-(fromRow d x-2).
Definition corrected d x G := toRow d (nextCore d x) G-deviation d x G.
Definition projected d x := factor (dP d) (dlam d)*vL (dlam d) (dkap d) x.
Definition cycleReady d x G := LvD d /\ RegA (dP d) /\
 payable4 d x /\ payable4 d (nextCore d x) /\ rich (dP d) G.
Local Opaque factor lin3e259_origin.income lin3e259_origin.linkPhi fromRow toRow nextCore.
Theorem corrected_mass d x G :
 cycleReady d x G -> upMass d (corrected d x G)=projected d x.
Proof.
 intros (D & R & A & B & T).
 apply (pass_mass d x (fromRow d x-2)).
 - exact (proj1 (proj2 D)).
 - pose proof (fromRow_exact d x D A). lia.
 - unfold corrected,deviation. pose proof (toRow_exact _ _ _ D R B T). lia.
Qed.
Theorem actual_mass d x G :
 cycleReady d x G ->
 upMass d (toRow d (nextCore d x) G)=
 projected d x+(lamNext (dlam d)-1)*deviation d x G.
Proof.
 intro H. rewrite <-(corrected_mass _ _ _ H).
 unfold upMass,corrected,vL. ring.
Qed.
Lemma ordinary_mass d x G :
 cycleReady d x G -> Z.of_N G=fromRow d x-2 ->
 upMass d (toRow d (nextCore d x) G)=projected d x.
Proof.
 intros H E. rewrite actual_mass by exact H. unfold deviation. rewrite E. ring.
Qed.
Definition sendNext d := scG (lamNext (dlam d)) (kapLv (dlam d) (dkap d) (dP d)).
Local Transparent nextCore.
End lin3e549_error.

Module lin3e549_field.
Import lin3e530_ledger lin3e549_four lin3e41_tow lin3e257_div lin3e271_full lin3e288_reserve lin3e525_tick lin3e257_gate lin3e258_forecast
 lin3e39_link lin3e549_fee lin3e257_budget lin3e549_weight lin3e257_forget lin3e261_pay.
Local Open Scope Z_scope.
Definition cycleInput d r q j G : input :=
 (inputAt (dlam d) (dkap d) r (S q),(S j,G,None,None)).
Definition cycleCore d := passAt (dlam d) (dkap d).
Definition paidGap d x := (Z.to_N (fromRow d x)-2)%N.
Definition given d z := payment d (fst z) (snd z).
Lemma fields_four d a b c e j G :
 let P:=dP d in
 let A:=outR d a (S j) in let B:=outR d b (S (S j)) in
 let C:=outR d c (S (S j)) in let X:=outR d e (S (S (S j))) in
 let F:=localNext d c (localNext d b (localNext d a (S j,G,None,None))) in
 let g:=train_cost P B C in let gf:=save P G A B in
 emit d (e,F)=further P X g gf /\
 payment d e F=token P X g /\
 localNext d e F=(S (S (S j)),(Z.to_N (token P X g)-2)%N,None,None).
Proof. repeat split;reflexivity. Qed.
Local Opaque outR token bill lin3e230_cost.thirdGap localNext train_cost save.
Theorem fields_cycle d r q j G :
 2<=dlam d -> (j<=q)%nat ->
 let z:=cycleInput d r q j G in let x:=cycleCore d r q j in
 emit d (atR d 3 z)=toRow d x G /\
 given d (atR d 3 z)=fromRow d x /\
 atR d 4 z=cycleInput d r (S (S (S (S q)))) (S (S j)) (paidGap d x) /\
 cycleCore d r (S (S (S (S q)))) (S (S j))=nextCore d x.
Proof.
 intros L J z x.
 set (a:=inputAt (dlam d) (dkap d) r).
 destruct (cycle_payments (dlam d) (dkap d) r L q j J) as (A & B & C & X & Y).
 pose proof (fields_four d (a (S q)) (a (S (S q))) (a (S (S (S q))))
    (a (S (S (S (S q))))) j G) as H. cbv zeta in H.
 change (outR d (a (S q)) (S j)=reG (dlam d) (dkap d) x) in A.
 change (outR d (a (S (S q))) (S (S j))=rbG (dlam d) (dkap d) x) in B.
 change (outR d (a (S (S (S q)))) (S (S j))=rcG (dlam d) (dkap d) x) in C.
 change (outR d (a (S (S (S (S q))))) (S (S (S j)))=rdG (dlam d) (dkap d) x) in X.
 rewrite A,B,C,X in H. destruct H as (E & T & U).
 split;[exact E|]. split;[exact T|]. split;[|exact Y].
 change ((a (S (S (S (S (S q))))),snd (atR d 4 z))=
    (a (S (S (S (S (S q))))),(S (S (S j)),paidGap d x,None,None))).
 f_equal. exact U.
Qed.
End lin3e549_field.

Module lin3e549_gate.
Import lin3e523_paid lin3e524_update lin3e530_ledger lin3e41_tow lin3e258_forecast lin3e27_geo lin3e549_fee lin3e302_pure lin3e549_weight
 lin3e549_error lin3e549_field.
Local Open Scope Z_scope.
Definition nextCall d r q j G :=
 let z:=cycleInput d r (S (S (S (S q)))) (S (S j)) G in
 forecast d (fst z) (snd z).
Definition callMass d r q j G :=
 let l:=dlam d in let k:=dkap d in
 factor (dP d) l*(muL l^Z.of_nat j*(l^Z.of_nat (q-j)*vL l k r))
 +(lamNext l-1)*deviation d (cycleCore d r q j) G.
Local Opaque fromRow toRow factor.
Lemma forecast_cycle d r q j G :
 2<=dlam d -> (j<=q)%nat ->
 nextCall d r q j G=toRow d (nextCore d (cycleCore d r q j)) G.
Proof.
 intros L J.
 pose proof (fields_cycle d r q j G L J) as (_ & _ & _ & Y).
 rewrite <-Y. exact (proj1 (fields_cycle d r (S (S (S (S q)))) (S (S j)) G L ltac:(lia))).
Qed.
Theorem forecast_mass d r q j G :
 (j<=q)%nat -> cycleReady d (cycleCore d r q j) G ->
 upMass d (nextCall d r q j G)=callMass d r q j G.
Proof.
 intros J H. pose proof (proj1 (proj2 (proj1 H))) as L.
 rewrite forecast_cycle,actual_mass by assumption.
 unfold callMass,projected. cbv zeta.
 unfold cycleCore,passAt,inputAt at 1.
 rewrite exit_mass,scaled_mass by assumption. reflexivity.
Qed.
Definition priceTest l C a m := muL l^Z.of_nat m*a<l^Z.of_nat m*C.
End lin3e549_gate.

Module lin3e534_land.
Import lin3e259_index.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e223_place.bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e229_hit.hitY lin3e229_hit.hitValue.
Lemma markers_four u :
 markerAt 2 (4*u)= (2*u)%nat /\
 markerAt 2 (4*u+1)= (2*u+1)%nat /\ markerAt 2 (4*u+2)= (2*u+1)%nat /\
 markerAt 2 (4*u+3)= (2*u+2)%nat.
Proof.
 unfold markerAt. change (2-2)%nat with 0%nat. rewrite !Nat.add_0_l.
 repeat split;symmetry;[apply (Nat.div_unique _ _ _ 1)|apply (Nat.div_unique _ _ _ 0)|apply (Nat.div_unique _ _ _ 1)|apply (Nat.div_unique _ _ _ 0)];lia.
Qed.
End lin3e534_land.

Module lin3h17_e546_cut.
Import lin3e259_index lin3h15_base lin3h17_e546_order lin3h17_e546_gate.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass lin3e366_drop.nextD
 lin3e366_drop.billD lin3e223_place.bigToken lin3e257_exit.exitR lin3e257_div.token lin3e257_div.bill lin3e230_cost.thirdGap lin3e229_hit.hitY
 lin3e229_hit.hitValue lin3e258_forecast.forecast lin3e9_unit.KR lin3e38_k2.kap2K lin3e38_k2.c2K lin3h15_e504_hist.due.
Section Line.
Context {LINE_ : Line}.
Local Notation older_index := (@lin3h17_e546_order.older_index LINE_).
Local Notation later_index := (@lin3h17_e546_order.later_index LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Theorem prior_limit ka Q R :
 6<=ka -> Q<=R -> rootLimit ka R -> rootLimit ka Q.
Proof.
 intros K H. induction H as [|R L IH];[auto|].
 intro X. apply IH. apply (proj2 (limit_iff ka R K)).
 apply (proj1 (limit_iff ka (S R) K)) in X.
 assert (C:markerAt 2 R<=R) by
   (unfold markerAt;pose proof (Nat.Div0.mul_div_le (R+1) 2);lia).
 assert (B:markerAt 2 R<=markerAt 2 (S R)<=S R) by
   (unfold markerAt;pose proof (Nat.div_mod (R+1) 2 ltac:(lia));
    pose proof (Nat.mod_upper_bound (R+1) 2 ltac:(lia));pose proof (Nat.div_mod (S R+1) 2 ltac:(lia));pose proof (Nat.mod_upper_bound (S R+1) 2 ltac:(lia));lia).
 eapply Z.le_trans;[exact (later_index ka (S R) (markerAt 2 R) K ltac:(lia))|].
 eapply Z.le_trans;[exact (older_index ka (S (S R)) (markerAt 2 R) (markerAt 2 (S R)) K ltac:(lia))|exact X].
Qed.
End Line.
End lin3h17_e546_cut.

Module lin3e546_cut.
Local Open Scope nat_scope.
Notation prior_limit := (@lin3h17_e546_cut.prior_limit false).
End lin3e546_cut.

Module lin3h17_e549_bounds.
Import lin3e530_ledger lin3e27_geo lin3e38_k2 lin3e259_index lin3e38_fin lin3e504_band lin3h15_base lin3h15_e504_hist lin3h15_e504_update
 lin3h15_e505_pay lin3h17_e546_band lin3h17_e546_gate lin3h17_e546_cut.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque kap2K lin3e257_exit.exitR due.
Section Line.
Context {LINE_ : Line}.
Local Notation due_step := (@lin3h15_e504_hist.due_step LINE_).
Local Notation mark_out := (@lin3h15_e505_pay.mark_out LINE_).
Local Notation current_band := (@lin3h17_e546_band.current_band LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Lemma starting_at ka Q : 6<=ka ->
 inputAt lam2 (kap2K ka) (due ka 0) Q=due ka Q.
Proof.
 intro K. induction Q as [|Q IH];[reflexivity|].
 change (lam2*inputAt lam2 (kap2K ka) (due ka 0) Q+kap2K ka=due ka (S Q))%Z.
 rewrite IH. symmetry. exact (due_step ka Q K).
Qed.
Lemma dated_bounds ka Q R m :
 6<=ka -> Q<=R -> rootLimit ka R -> m=markerAt 2 Q ->
 (0<=passAt lam2 (kap2K ka) (due ka 0) Q m<=M2K ka)%Z.
Proof.
 intros K H L ->. pose proof (proj1 (limit_iff _ _ K) (prior_limit ka Q R K H L)) as B.
 unfold passAt. rewrite starting_at by exact K.
 change (0<=exitPay ka Q (markerAt 2 Q)<=M2K ka)%Z.
 rewrite <-mark_out by exact K.
 assert (J:markerAt 2 Q<=Q) by
   (unfold markerAt;pose proof (Nat.Div0.mul_div_le (Q+1) 2);lia).
 pose proof (current_band ka Q _ _ K J B (le_n _)) as Y.
 split;[|exact (band_max _ _ Y)].
 pose proof (proj1 Y) as T. unfold lo2K in T. unfold mark. lia.
Qed.
End Line.
End lin3h17_e549_bounds.

Module lin3e549_bounds.
Import lin3e530_ledger lin3e288_reserve lin3e42_fast lin3e27_geo lin3e38_k2 lin3e39_link lin3e549_fee lin3e549_weight lin3e549_error lin3e255_tick
 lin3e257_measured lin3e259_index lin3e504_hist lin3e504_update lin3e505_pay lin3e534_land lin3e546_band lin3e546_gate lin3e546_cut lin3e38_fin
 lin3e223_place lin3e504_band lin3e549_four.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque kap2K lin3h15_e504_hist.due lin3e257_exit.exitR.
Notation starting_at := (@lin3h17_e549_bounds.starting_at false).
Notation dated_bounds := (@lin3h17_e549_bounds.dated_bounds false).
Definition core0 ka u := passAt lam2 (kap2K ka) (due ka 0) (4*u+3) (2*u+1).
Theorem priced_cycle ka u R :
 6<=ka -> 4*S u+3<=R -> rootLimit ka R ->
 payable4 (lowD ka 3) (core0 ka u).
Proof.
 intros K H L.
 destruct (markers_four (S u)) as (I & J & M & N).
 destruct (cycle_payments lam2 (kap2K ka) (due ka 0) ltac:(unfold lam2;lia)
   (4*u+3) (2*u+1) ltac:(lia)) as (A & B & C & D & _).
 unfold payable4. cbv zeta.
 change (0<=reG lam2 (kap2K ka) (core0 ka u) /\
    0<=rbG lam2 (kap2K ka) (core0 ka u)<=M2K ka /\
    0<=rcG lam2 (kap2K ka) (core0 ka u) /\ 0<=rdG lam2 (kap2K ka) (core0 ka u))%Z.
 unfold core0. rewrite <-A,<-B,<-C,<-D.
 replace (S (4*u+3)) with (4*S u) by lia.
 split;[exact (proj1 (dated_bounds ka (4*S u) R (S (2*u+1)) K ltac:(lia) L ltac:(lia)))|].
 replace (S (4*S u)) with (4*S u+1) by lia.
 split;[exact (dated_bounds ka (4*S u+1) R (S (S (2*u+1))) K ltac:(lia) L ltac:(lia))|].
 replace (S (4*S u+1)) with (4*S u+2) by lia.
 split;[exact (proj1 (dated_bounds ka (4*S u+2) R (S (S (2*u+1))) K ltac:(lia) L ltac:(lia)))|].
 replace (S (4*S u+2)) with (4*S u+3) by lia.
 exact (proj1 (dated_bounds ka (4*S u+3) R (S (S (S (2*u+1)))) K ltac:(lia) L ltac:(lia))).
Qed.
Lemma core0_next ka u :
 core0 ka (S u)=nextCore (lowD ka 3) (core0 ka u).
Proof.
 destruct (cycle_payments lam2 (kap2K ka) (due ka 0) ltac:(unfold lam2;lia)
   (4*u+3) (2*u+1) ltac:(lia)) as (_ & _ & _ & _ & F).
 unfold core0. replace (4*S u+3) with (S (S (S (S (4*u+3))))) by lia.
 replace (2*S u+1) with (S (S (2*u+1))) by lia. exact F.
Qed.
Definition callDate u := 4*S (S u)+3.
Theorem root_ready_cycle ka u G :
 6<=ka -> rootLimit ka (callDate u) -> rich (upperP ka) G ->
 cycleReady (lowD ka 3) (core0 ka u) G.
Proof.
 intros K L T. split;[apply root_ok;lia|].
 split;[exact (regA_PL ka 1 ltac:(lia))|].
 split;[apply (priced_cycle ka u (callDate u) K);[unfold callDate;lia|exact L]|].
 rewrite <-core0_next. exact (conj (priced_cycle ka (S u) _ K (le_n _) L) T).
Qed.
End lin3e549_bounds.

Module lin3e549_second.
Import lin3e258_forecast lin3e27_geo lin3e39_inst lin3e549_fee lin3e302_pure lin3e549_field lin3e549_gate lin3e257_measured lin3e259_index
 lin3e504_hist lin3e534_land lin3e223_place lin3e549_bounds lin3e547_product.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition rootSend ka u G :=
 forecast (lowD ka 3) (due ka (4*S (S u))) (markerAt 2 (4*S (S u)),G,None,None).
Definition normalGap ka u := fromRow (lowD ka 3) (core0 ka u)-2.
Definition basePrice ka :=
 factor (upperP ka) lam2*(muL lam2*(lam2^2*startMass ka)).
Definition secondMass ka u G :=
 lam3^Z.of_nat u*basePrice ka+(lam3-1)*(Z.of_N G-normalGap ka u).
Local Opaque factor lin3e38_k2.kap2K lin3h15_e504_hist.due fromRow lam3.
Lemma root_forecast ka u G :
 (6<=ka)%nat -> rootSend ka u G=nextCall (lowD ka 3) (due ka 0) (4*u+3) (2*u+1) G.
Proof.
 intro K. unfold rootSend,nextCall,cycleInput. cbn [fst snd].
 rewrite (proj1 (markers_four (S (S u)))),<-(starting_at _ _ K).
 replace (4*S (S u))%nat with (S (S (S (S (S (4*u+3)))))) by lia.
 replace (2*S (S u))%nat with (S (S (S (2*u+1)))) by lia. reflexivity.
Qed.
Lemma mass_powers l u :
 muL l^Z.of_nat (2*u+1)*l^Z.of_nat (4*u+3-(2*u+1))=
 lamNext l^Z.of_nat u*(muL l*l^2).
Proof.
 replace (4*u+3-(2*u+1))%nat with (2*u+2)%nat by lia.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul.
 change (Z.of_nat 1) with 1. change (Z.of_nat 2) with 2.
 rewrite !Z.pow_add_r by lia. unfold lamNext.
 rewrite <-Z.pow_mul_r,Z.pow_mul_l by lia. rewrite Z.pow_1_r. ring.
Qed.
Lemma root_mass ka u G :
 callMass (lowD ka 3) (due ka 0) (4*u+3) (2*u+1) G=secondMass ka u G.
Proof.
 change (factor (upperP ka) lam2*
   (muL lam2^Z.of_nat (2*u+1)*(lam2^Z.of_nat (4*u+3-(2*u+1))*startMass ka))+
   (lam3-1)*(Z.of_N G-(fromRow (lowD ka 3) (core0 ka u)-2))=secondMass ka u G).
 unfold secondMass,basePrice,normalGap.
 rewrite (Z.mul_assoc (_^_) (_^_) (startMass ka)),mass_powers.
 change (lamNext lam2) with lam3. ring.
Qed.
End lin3e549_second.

Module lin3e549_normal.
Import lin3e257_exit lin3e27_geo lin3e39_inst lin3e302_pure lin3e549_gate lin3e223_place lin3e304_many lin3e547_product lin3e549_second lin3e302_rise.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition regularPrice ka u := lam3^Z.of_nat u*basePrice ka.
Definition accepts ka u := priceTest lam3 (threshold ka 1) (regularPrice ka u) (u/2).
Local Opaque lam3 lin3e38_k2.kap2K startMass factor normalGap.
Lemma shifted_power l u :
 lamNext l*l^Z.of_nat (2*S (S u))*(lamNext l^Z.of_nat u*(muL l*l^2))=
 muL l^Z.of_nat (2*S (S u)-1)*l^Z.of_nat (4*S (S u)).
Proof.
 rewrite <-mass_powers.
 replace (2*S (S u)-1)%nat with ((2*u+1)+2)%nat by lia.
 replace (4*S (S u))%nat with ((2+(2*S (S u)))+(4*u+3-(2*u+1)))%nat by lia.
 rewrite !Nat2Z.inj_add,!Z.pow_add_r by lia.
 change (Z.of_nat 2) with 2. unfold lamNext. ring.
Qed.
Lemma regular_transfer ka u :
 upward (upperP ka) lam2 (2*S (S u)) (lam2^Z.of_nat (4*S (S u))*startMass ka)=regularPrice ka u.
Proof.
 unfold upward,regularPrice,basePrice.
 change lam3 with (lamNext lam2).
 apply exact_quotient.
 - pose proof (lamNext_ge lam2 ltac:(unfold lam2;lia)).
   pose proof (Z.pow_pos_nonneg lam2 (Z.of_nat (2*S (S u))) ltac:(unfold lam2;lia) ltac:(lia)). nia.
 - pose proof (shifted_power lam2 u) as H.
   replace (factor (upperP ka) lam2*muL lam2^Z.of_nat (2*S (S u)-1)*
        (lam2^Z.of_nat (4*S (S u))*startMass ka)) with
     (factor (upperP ka) lam2*(muL lam2^Z.of_nat (2*S (S u)-1)*lam2^Z.of_nat (4*S (S u)))*startMass ka)
     by ring.
   rewrite <-H. ring.
Qed.
End lin3e549_normal.

Module lin3e549_curve.
Import lin3e27_geo lin3e39_inst lin3e549_gate lin3e549_second lin3e549_normal lin3e547_unit lin3e302_positive.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma price_before l B X u :
 2<=l -> 0<X ->
 priceTest l B (l^Z.of_nat (S u)*X) (S u/2) ->
 priceTest l B (l^Z.of_nat u*X) (u/2).
Proof.
 intros L P. unfold priceTest.
 assert (E:(S u/2=u/2 \/ S u/2=S (u/2))%nat).
 { pose proof (Nat.div_mod u 2 ltac:(lia)). pose proof (Nat.mod_upper_bound u 2 ltac:(lia)).
   pose proof (Nat.div_mod (S u) 2 ltac:(lia)). pose proof (Nat.mod_upper_bound (S u) 2 ltac:(lia)). lia. }
 assert (M:2<=muL l) by (unfold muL;lia).
 assert (A:0<muL l^Z.of_nat (u/2)*(l^Z.of_nat u*X))
   by (repeat apply Z.mul_pos_pos;try apply Z.pow_pos_nonneg;lia).
 set (v:=muL l^Z.of_nat (u/2)*(l^Z.of_nat u*X)) in *.
 destruct E as [E|E];rewrite E,!Nat2Z.inj_succ,!Z.pow_succ_r by lia.
 - replace (muL l^Z.of_nat (u/2)*(l*l^Z.of_nat u*X)) with (l*v) by (unfold v;ring). nia.
 - replace (muL l*muL l^Z.of_nat (u/2)*(l*l^Z.of_nat u*X)) with (l*(muL l*v)) by (unfold v;ring).
   rewrite <-Z.mul_assoc,<-Z.mul_lt_mono_pos_l by lia. nia.
Qed.
Lemma base_positive ka : (6<=ka)%nat -> 0<basePrice ka.
Proof.
 intro K. unfold basePrice.
 pose proof (proj1 (proj2 (proj2 (initial_ratio ka K)))) as B.
 apply Z.mul_pos_pos;[apply factor_pos;unfold lam2;lia|].
 apply Z.mul_pos_pos;[unfold muL,lam2;lia|]. apply Z.mul_pos_pos;[unfold lam2;lia|exact B].
Qed.
Local Opaque basePrice lam3.
Theorem earlier_accepts ka u v :
 (6<=ka)%nat -> (u<=v)%nat -> accepts ka v -> accepts ka u.
Proof.
 intros K B. induction B as [|v B IH];[auto|].
 intro H. apply IH. exact (price_before lam3 _ _ v
    (lamNext_ge lam2 ltac:(unfold lam2;lia)) (base_positive ka K) H).
Qed.
End lin3e549_curve.

Module lin3e550_gain.
Import lin3e27_geo lin3e39_inst lin3e549_gate lin3e304_many lin3e549_second lin3e549_normal lin3e549_curve.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition extraBits u := 5*Z.of_nat (u/2/3).
Lemma triple_lift : 2^5*lam3^3<=muL lam3^3.
Proof. vm_compute. discriminate. Qed.
Lemma high_scale : 2<=lam3<=2^148.
Proof. split;vm_compute;discriminate. Qed.
Local Opaque lam3.
Lemma extra_power a b :
 (2^5)^Z.of_nat a*lam3^Z.of_nat (3*a+b)<=muL lam3^Z.of_nat (3*a+b).
Proof.
 pose proof high_scale as [L _].
 rewrite Nat2Z.inj_add,Nat2Z.inj_mul,!Z.pow_add_r by lia.
 rewrite !Z.pow_mul_r by lia. change (Z.of_nat 3) with 3.
 rewrite Z.mul_assoc,<-Z.pow_mul_l by lia.
 apply Z.mul_le_mono_nonneg.
 - apply Z.pow_nonneg. apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia].
 - apply Z.pow_le_mono_l. split;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|exact triple_lift].
 - apply Z.pow_nonneg;lia.
 - apply Z.pow_le_mono_l;unfold muL;lia.
Qed.
Lemma pay_growth u :
 2^extraBits u*lam3^Z.of_nat (u/2)<=muL lam3^Z.of_nat (u/2).
Proof.
 unfold extraBits. rewrite Z.pow_mul_r by lia.
 pose proof (extra_power (u/2/3) (u/2 mod 3)) as H.
 rewrite <-(Nat.div_mod (u/2) 3 ltac:(lia)) in H. exact H.
Qed.
Local Opaque regularPrice.
Theorem extra_cost ka u :
 (6<=ka)%nat -> accepts ka u ->
 2^extraBits u*regularPrice ka u<threshold ka 1.
Proof.
 intros K H. unfold accepts,priceTest in H.
 pose proof (proj1 high_scale) as L.
 apply (proj2 (Z.mul_lt_mono_pos_l _ _ _ (Z.pow_pos_nonneg lam3 (Z.of_nat (u/2)) ltac:(lia) ltac:(lia)))).
 rewrite Z.mul_assoc,(Z.mul_comm (_^_) (2^_)).
 eapply Z.le_lt_trans;[apply Z.mul_le_mono_nonneg_r;[|exact (pay_growth u)]|exact H].
 change (0<=lam3^Z.of_nat u*basePrice ka).
 apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;lia|pose proof (base_positive _ K);lia].
Qed.
End lin3e550_gain.

Module lin3e553_scan.
Import lin3e27_geo lin3e39_inst lin3e549_normal lin3e550_gain lin3e313_index lin3e318_probe.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e257_gate.outR lam3 kap3K.
Definition upperAmount ka u := (regularPrice ka u-kap3K ka)/(lam3-1).
Lemma recover_price ka u r :
 vL lam3 (kap3K ka) r=regularPrice ka u -> upperAmount ka u=r.
Proof.
 intro E. unfold upperAmount. rewrite <-E. unfold vL.
 replace ((lam3-1)*r+kap3K ka-kap3K ka) with (r*(lam3-1)) by ring.
 apply Z.div_mul. pose proof (proj1 high_scale). lia.
Qed.
End lin3e553_scan.

Module lin3e554_source.
Import lin3e530_ledger lin3e39_inst lin3e553_scan.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3
 kap3K upperAmount lin3e549_normal.regularPrice.
Definition initialUpper ka := upperAmount ka 0.
Definition upperList ka u := ledger lam3 (kap3K ka) (initialUpper ka) u (u/2).
End lin3e554_source.

Module lin3e554_guard.
Import lin3e530_ledger lin3e525_tick lin3k_phi lin3e34_tr lin3e39_inst lin3e550_gain lin3e40_l3 lin3e514_deficit lin3e554_source lin3e525_pass
 lin3e522_exact lin3e522_land lin3e524_pass lin3e503_direct lin3e15_inst.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR lam3 kap3K
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice inputAt.
Definition upperValue ka u j := passAt lam3 (kap3K ka) (initialUpper ka) u j.
Definition upperBand ka r := lo3K ka<=r<=M3K ka.
Definition upperTests ka u :=
 (forall j, (j<u/2)%nat -> upperBand ka (upperValue ka (u-1) j)) /\
 (forall j, (j<=u/2)%nat -> let v:=upperValue ka u j in
    upperBand ka v /\ upper_land (upstairs ka) (Z.to_N v)).
Definition mergeUpper ka u :=
 merge_test (upstairs ka) (D03K ka) (upperValue ka u (u/2)).
Lemma test_equiv P lo M r rs :
 (4<=P)%nat ->
 (tested (ucz3 lin3k_phi.pA) P lo M r rs <-> allowedG P lo M r rs).
Proof.
 intro H. split;[|exact (higher_tested _ _ _ _ _ H)].
 intros [B C]. split;[exact B|].
 eapply Forall_impl;[|exact C]. intros x [A L].
 exact (conj A (proj1 (upper_land_iff _ _ H) L)).
Qed.
Lemma upper_scan ka u P :
 newL P (inputAt lam3 (kap3K ka) (initialUpper ka) u) (upperList ka u)=
 ledger lam3 (kap3K ka) (initialUpper ka) (S u) (S (u/2)).
Proof.
 apply rewrite_ledger;[exact (proj1 high_scale)|pose proof (Nat.Div0.mul_div_le u 2);lia].
Qed.
Theorem scan_tests ka u :
 allowedG (upstairs ka) (lo3K ka) (M3K ka)
    (inputAt lam3 (kap3K ka) (initialUpper ka) u) (upperList ka u) <->
 upperTests ka u.
Proof.
 unfold allowedG. rewrite upper_scan. unfold upperList,ledger,tagged,upperTests,upperValue,upperBand.
 rewrite !Forall_map,!Forall_forall. replace (S u-1)%nat with u by lia.
 split;intros [A B];split;intros j J.
 - apply A. apply in_seq;lia.
 - apply B. apply in_seq;lia.
 - apply A. apply in_seq in J;lia.
 - apply B. apply in_seq in J;lia.
Qed.
Local Transparent lastPaid.
Theorem upper_merge_test ka u :
 merge_test (upstairs ka) (D03K ka)
   (lastPaid (upstairs ka) (inputAt lam3 (kap3K ka) (initialUpper ka) u) (upperList ka u)) <->
 mergeUpper ka u.
Proof.
 unfold lastPaid,upperList,mergeUpper,upperValue.
 rewrite last_ledger by (try exact (proj1 high_scale);pose proof (Nat.Div0.mul_div_le u 2);lia).
 reflexivity.
Qed.
End lin3e554_guard.

Module lin3e562_history.
Import lin3e271_full lin3e288_reserve lin3e514_deficit lin3e554_guard.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e230_cost.thirdGap lin3e257_div.token
 lin3e257_div.bill lin3e227_upper.tollL upperValue.
Local Transparent lin3e257_exit.exitR.
Definition lastAt k u := upperValue k u (u/2).
Definition askingFee k u := train_cost (upstairs k) (lastAt k (S u)) (lastAt k (S (S u))).
Definition askingGap k u G := save (upstairs k) G (lastAt k u) (lastAt k (S u)).
End lin3e562_history.

Module lin3e563_numeric.
Import lin3e230_cost lin3e257_div lin3e514_deficit lin3e562_history.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K thirdGap token bill lin3e227_upper.tollL
 lin3e554_guard.upperValue.
Local Transparent lin3e257_exit.exitR.
Definition childGap k u G := thirdGap (upstairs k) (askingGap k u G).
Definition childFlow k u G :=
 (childGap k u G-bill (upstairs k) (lastAt k (u+3)) (askingFee k u)/15)%Z.
End lin3e563_numeric.

Module lin3e565_pass.
Import lin3e257_div lin3e562_history lin3e514_deficit.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e227_upper.tollL lin3e554_guard.upperValue
 lin3e230_cost.thirdGap token bill.
Local Transparent lin3e257_exit.exitR.
Definition returnGap P x g := (Z.to_N (token P x g)-2)%N.
Definition nextGap k u := returnGap (upstairs k) (lastAt k (u+3)) (askingFee k u).
End lin3e565_pass.

Module lin3e565_seed.
Import lin3e35_kap lin3e20_zone lin3e563_numeric lin3e521_scale lin3e514_deficit lin3e564_request lin3e565_pass.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e39_inst.lam3 lin3e39_inst.kap3K lin3e227_upper.tollL lin3e554_guard.upperValue
 lin3e230_cost.thirdGap lin3e257_div.token lin3e257_div.bill.
Local Transparent lin3e257_exit.exitR.
Definition thirdSize k := Pnx (upstairs k).
Definition thirdDate h := 9+4*h.
Definition thirdInput k h := childFlow k (thirdDate h) (nextGap k (5+4*h)).
End lin3e565_seed.

Module lin3e573_guard.
Import lin3e35_kap lin3e20_zone lin3e521_scale lin3e514_deficit lin3e564_request lin3e565_seed.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e525_tick.lastPaid lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lin3e227_upper.tollL lin3e554_guard.upperValue lin3e39_inst.lam3 lin3e39_inst.kap3K
 lin3e562_history.lastAt lin3e252_amount.budget4 lin3e39_inst.lamT lin3e39_inst.kapT lin3e271_full.train_cost lin3e288_reserve.save lin3e257_div.token
 lin3e230_cost.thirdGap lin3e257_div.bill.
Local Transparent lin3e257_exit.exitR.
Definition nextHeight k := dvHeight (thirdSize k) (riseHeight k).
Lemma third_spare k : riseHeight k+6<=PEof (thirdSize k).
Proof.
 pose proof (proj1 (proj2 (spacing_step _ _ (start_spacing k)))) as E.
 rewrite exponent_distance in E. unfold thirdSize,riseHeight. unfold P0K in E. lia.
Qed.
End lin3e573_guard.

Module lin3e532_entry.
Import lin3e96_ind lin3e91_chain lin3e502_close lin3e476_step lin3e358_entry lin3e93_sweep.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e38_k2.c2K lin3e227_relay.balanceAt lin3e230_cost.thirdGap lin3e38_k2.kap2K lin3e9_unit.KR lin3e27_merge.OGc lin3e27_merge.PEc
 lin3e16_child.FF lin3r13_psi.psi lin3e27_law.CD.
Section Far. Context {ic:lin3e476_step.Far}.
Definition entryAt n i src :=
 exists bare q gd, reserve_fits n bare q /\ reserve_at bare q=i /\
 room_after n gd (3*p4 i)%Z /\
 src=DthAt (S n) (Fb1R (S n)) false gd (right_at bare q).
End Far.
End lin3e532_entry.

Module lin3e597_frame.
Import Individual62 lin3r_rules lin3e221_loop lin3e532_entry lin3e573_guard.
Local Open Scope nat_scope.
Section Far. Context {ic:lin3e476_step.Far}.
Definition fullEntry n I src :=
 3<=n /\ c0 -[tm]->+ src /\ entryAt n I src /\ nextHeight (level n)+3<=I.
End Far.
End lin3e597_frame.

Module lin3e606_gate.
Import Individual62 lin3r_rules lin3e123_tg lin3e206_toll lin3e358_entry lin3e476_step lin3e502_close lin3e91_sweep lin3e96_ind lin3e107_cfold
 lin3e91_chain lin3e221_loop lin3e597_frame lin3e573_guard lin3e93_sweep.
Local Open Scope nat_scope.
Section Far. Context {ic:lin3e476_step.Far}.
Definition nextMark (bare:bool) (t a:Z) :=
 Z.to_nat ((t+(if bare then 1 else 2)-a) mod 4).
Definition LevelInv n bare q gd rho src :=
 let I:=reserve_at bare q in
 3<=n /\ c0 -[tm]->+ src /\ reserve_fits n bare q /\
 room_after n gd (3*p4 I)%Z /\
 src=DthAt (S n) (Fb1R (S n)) false gd (right_at bare q) /\
 nextHeight (level n)+3<=I /\ rho=gd mod 4.
Lemma fields_full n bare q gd rho src : LevelInv n bare q gd rho src ->
 fullEntry n (reserve_at bare q) src.
Proof.
 intros (N & P & R & G & E & B & _).
 split;[exact N|]. split;[exact P|]. split;[|exact B].
 exists bare,q,gd. exact (conj R (conj eq_refl (conj G E))).
Qed.
Inductive stamped (m:nat) : bool -> nat -> Z -> Q*tape -> Prop :=
| markerGate q c :
 reserve_fits m false q ->
 swForm (SwO q 1 c) ->
 (credit m+3*p4 (reserve_at false q)<=Z.of_N (aO 1 c))%Z ->
 stamped m false q (Z.of_N c) (swCfg m (SwO q 1 c))
| frozenGate q c r I W G n :
 reserve_fits m true q ->
 Nat.odd m=true -> 64<=q -> (1<=c)%Z ->
 (credit m+12*Z.of_nat q+12<=p4 (q-17))%Z ->
 fitsT (K1,[],q,I) ((K1,0,q,r),c) -> Rep (K1,[],q,I) W G ->
 stamped m true q (Z.of_nat (n+cl K1 [] W+N.to_nat G)+I)%Z
   (cfgS (K1,[],q,I) W (Lpin m) n ([S0]^^(N.to_nat G) *> 0inf)).
End Far.
End lin3e606_gate.

Module lin3e606_map.
Import Individual62 lin3e91_sweep lin3e197_guard lin3e84_seq lin3e606_offset lin3e91_chain lin3e606_gate lin3e106_ev lin3e106_link lin3e72_join
 lin3e76_stop lin3e72_ind.
Local Open Scope nat_scope.
Lemma next_finite bare t a :
 nextMark bare t a=nextMark bare (t mod 4) (a mod 4).
Proof. unfold nextMark. f_equal. destruct bare;lia. Qed.
Lemma odd_offset m : Nat.odd m=true -> (tAS m mod 4=3)%Z.
Proof.
 intro O. assert (E:Nat.even m=false) by (unfold Nat.odd in O;now apply Bool.negb_true_iff).
 destruct (n_ev m O) as [Hm He]. rewrite (tAS_oddm m E).
 exact (tA_mod4 (S m) (seqL m) Hm He (memo_seq_closed m) _ (FbStop_real m 0%N E)).
Qed.
Lemma marker_residue m c gd :
 (Z.of_nat gd=minGap m+(Z.of_N (aO 1 c)-thrD m))%Z ->
 nextMark false (Z.of_N c) (tAS m)=gd mod 4.
Proof. intro H. pose proof (level_offset m). unfold aO in H. rewrite N2Z.inj_add in H. change (Z.of_N (4+3*1)) with 7%Z in H. unfold nextMark. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,Z2Nat.id by lia. lia. Qed.
Lemma frozen_residue m q t a gd :
 (Z.of_N a=t-4*Z.of_nat q-6)%Z ->
 (Z.of_nat gd=minGap m+(Z.of_N a-thrD m))%Z ->
 nextMark true t (tAS m)=gd mod 4.
Proof. intros H J. pose proof (level_offset m). unfold nextMark. apply Nat2Z.inj. rewrite Nat2Z.inj_mod,Z2Nat.id by lia. lia. Qed.
End lin3e606_map.

Module lin3e608_term.
Import Individual62 lin3e65_const lin3e65_tp lin3e65_lock lin3e56_memo lin3e63_step lin3e67_step lin3e69_seq lin3e69_stop lin3e69_size lin3e29_chain
 lin3e72_ind lin3e72_join lin3e84_seq lin3e606_map lin3b1_jump lin3e22_chk lin3e17_abs lin3e17_val lin3e608_base.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma az_core p c K gA gB j :
 Z.of_N (cwF K) mod 4=0 ->
 Z.of_N (GsL p c gA gB j) mod 4=0 ->
 Z.of_N (absQ (6*LpN p-4) (dtsN p)) mod 4=0 ->
 Z.of_N (Fb2L p c K gA gB j) mod 4=2 ->
 (N15f p c K gA gB j / 15 + 6) mod 4=3.
Proof.
 intros A B C D. destruct (N15_div p c K gA gB j) as [w W].
 rewrite W. rewrite Z.mul_comm,Z.div_mul by lia.
 pose proof (ucr_one (2*p+4) (YgL p c K gA gB j-8*Z.of_nat p-30)) as U.
 destruct (ff_scaled (2*p+4)) as [f F]. unfold N15f in W. lia.
Qed.
Lemma cost_four a x z : a mod 4=1 ->
 15*z= -(3312+5760*a)*x-678-2310*a -> z mod 4=0.
Proof. intros H E. ring_simplify in E. lia. Qed.
Lemma az_three m : tAz (seqL m) mod 4=3.
Proof.
 destruct (memo_seq_closed m) as (_ & HN & HL & _).
 assert (M:(1<=S m)%nat) by lia.
 assert (A:aL (S m) mod 4=1) by (rewrite aL_S;lia).
 pose proof (lev_pa (S m) (seqL m) M HN HL) as P.
 assert (E:Z.of_nat (lp (seqL m)) mod 4=2) by lia.
 unfold tAz. apply az_core.
 - rewrite (proj2 (EvF_lv _ _ M HN HL)). lia.
 - rewrite (proj2 (G_val _ _ M HN HL)).
   pose proof (cost_four _ _ _ A (proj1 (z_closed _ _ M HN HL (kOf (seqL m))))). lia.
 - apply debt_four;lia.
 - rewrite (proj1 (Fb2_val _ _ M HN HL)).
   generalize (TsZ (lp (seqL m)) (KfL (lp (seqL m)))
     (GsL (lp (seqL m)) (lc (seqL m)) (lgA (seqL m)) (lgB (seqL m)) (Nat.pred (kOf (seqL m))))+2).
   intro x. pose proof (sv_four (lp (seqL m)) x). lia.
Qed.
Theorem offset_three m : tAS m mod 4=3.
Proof.
 destruct (Nat.even m) eqn:H.
 - unfold tAS. rewrite H. apply az_three.
 - apply odd_offset. unfold Nat.odd. now rewrite H.
Qed.
End lin3e608_term.

Module lin3e608_map.
Import Individual62 lin3e606_gate lin3e608_term lin3e84_seq lin3e606_map.
Local Open Scope nat_scope.
Definition exitDigit (bare:bool) (d:nat) := (d+(if bare then 2 else 3)) mod 4.
Definition chargeDigit (t:Z) := Z.to_nat (t mod 4).
Lemma mark_digit m bare t :
 nextMark bare t (tAS m) = exitDigit bare (chargeDigit t).
Proof.
 rewrite next_finite,offset_three. unfold nextMark,exitDigit,chargeDigit.
 pose proof (Z.mod_pos_bound t 4 ltac:(lia)).
 apply Nat2Z.inj. rewrite Nat2Z.inj_mod,Nat2Z.inj_add. destruct bare;lia.
Qed.
End lin3e608_map.

Module lin3e608_fold.
Import Individual62 lin3e476_step lin3e93_sweep lin3e502_close lin3e123_tg lin3e206_toll lin3e91_sweep lin3e96_ind lin3e107_cfold lin3e608_map
 lin3e213_train.
Local Open Scope nat_scope.
Definition counted m s W G n obj :=
 cfgS s W (Lpin m) n ([S0]^^(N.to_nat G) *> obj 0inf).
Definition mass s W G n len := n+clS s W+N.to_nat G+len.
Inductive foldGate (m:nat) : bool -> nat -> nat -> Z -> Q*tape -> Prop :=
| toMarker q s W G n obj len h I :
 reserve_fits m false q -> Rep s W G -> StepOKC s obj len (KV,[h],q,I) ->
 h<=1 -> (12*Z.of_nat q+3<=I+Z.of_nat h*p4 (S q))%Z ->
 (credit m+3*p4 (reserve_at false q)<=
  Z.of_nat (mass s W G n len)+I+p4 (S q)-4*Z.of_nat q-1)%Z ->
 foldGate m false q (mass s W G n len) I (counted m s W G n obj)
| toFrozen q s W G n obj len c r I :
 reserve_fits m true q -> Rep s W G -> StepOKC s obj len (K1,[],q,I) ->
 Nat.odd m=true -> 64<=q -> (1<=c)%Z ->
 (credit m+12*Z.of_nat q+12<=p4 (q-17))%Z ->
 fitsT (K1,[],q,I) ((K1,0,q,r),c) ->
 foldGate m true q (mass s W G n len) I (counted m s W G n obj).
Lemma marker_digit c q t :
 (Z.of_N (aO 1 c)=t+p4 (S q)-4*Z.of_nat q-1)%Z ->
 chargeDigit (Z.of_N c)=chargeDigit t.
Proof.
 unfold chargeDigit,aO. rewrite fourS. intro E.
 rewrite N2Z.inj_add in E. change (Z.of_N (4+3*1)) with 7%Z in E. f_equal. lia.
Qed.
End lin3e608_fold.

Module lin3e706_join.
Import lin3r_rules lin3e82_word lin3e96_ind lin3e9_inv lin3b2_rle lin3e130_ind lin3e63_step lin3e112_join lin3e36_res lin3e109_cst lin3e72_ind
 lin3e206_single lin3e608_fold lin3e331_read lin3e92_inv lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition incoming m t g R rr :=
 let k:=(S m+2)%nat in
 trailR (lin3e331_read.lead k (nnL m) t g) (den R rr).
End lin3e706_join.
