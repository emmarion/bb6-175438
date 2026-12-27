(* 11 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import d31_to_e16_pi e106_to_e194_cut e17_to_f74_low e184_to_e227_upper e224_to_e483_uniform e227_to_e335_child e229_to_e302_slope
 e229_to_e549_four e232_to_e493_land e235_to_e538_residue e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e252_to_e391_range e290_to_e549_weight
 e305_to_e311_small e305_to_e568_ratio e309_factors_to_numbers e30_to_e40_chk e313_to_e593_input e38_to_e579_speed e39_to_e523_paid e39_to_w08_pow
 e491_to_e706_join e499_to_e512_hit e522_to_e566_weight e522_to_e567_amount e83_to_e89_tokj e89_to_e701_range e92_to_e509_factor.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e547_bounds.
Import lin3e38_fin lin3e27_geo lin3e38_k2 lin3e504_band lin3e546_gate lin3e309_factors lin3e83_law lin3e547_product lin3e547_rate lin3e42_fast
 lin3e547_unit lin3e305_room.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair lin3e223_place.bigToken
 lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e252_amount.budget4 lin3e9_unit.KR kap2K c2K.
Lemma ceiling_bounds ka : (6<=ka)%nat ->
 2^31*root_power ka<=limitMass ka<=2^36*root_power ka+startMass ka.
Proof.
 intro K. pose proof (wide_size _ (proj1 (regA_PL ka 1 ltac:(lia)))) as W.
 change (2*D02K ka<=root_power ka) in W.
 pose proof (kap_all ka 0 ltac:(lia)) as B. change (0<=kap2K ka) in B.
 assert (E:M2K ka=(root_power ka-D02K ka)/4) by reflexivity.
 assert (D:16<=D02K ka) by (unfold D02K;lia).
 pose proof (proj1 (due_band ka 0 K ltac:(lia))) as T. unfold lo2K in T.
 unfold limitMass,startMass,vL,lam2. rewrite E. lia.
Qed.
Local Opaque increase startMass limitMass root_power.
Theorem safe_date ka Q :
 (6<=ka)%nat -> 37*Z.of_nat Q+2*Z.of_nat ka+177<=pK ka ->
 rootLimit ka Q.
Proof.
 intros K H. destruct (initial_ratio ka K) as (U & V & P & L & X).
 apply full_limit. apply (proj2 (Z.mul_le_mono_pos_r _ _ _ V)).
 rewrite <-Z.mul_assoc. eapply Z.le_trans.
 - exact (Z.mul_le_mono_nonneg (increase Q) _ (startMass ka*base_power ka) _ ltac:(pose proof (lower_speed Q);
     pose proof (Z.pow_nonneg 2 (slow Q) ltac:(lia));lia) (proj2 (speed Q))
     (Z.mul_nonneg_nonneg (startMass ka) (base_power ka) ltac:(lia) ltac:(lia)) X).
 - eapply Z.le_trans;[|apply Z.mul_le_mono_nonneg_r;[lia|exact (proj1 (ceiling_bounds ka K))]].
   replace (2^31*root_power ka*base_power ka) with
     ((2^31*base_power ka)*root_power ka) by ring.
   rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[lia|].
   unfold base_power. rewrite <-!Z.pow_add_r by (unfold pK;lia).
   apply Z.pow_le_mono_r;lia.
Qed.
Theorem late_date ka Q :
 (6<=ka)%nat -> (1<=Q)%nat -> pK ka<=slow Q+2*Z.of_nat ka+162 ->
 ~rootLimit ka Q.
Proof.
 intros K D H F. apply full_limit in F.
 destruct (initial_ratio ka K) as (U & V & P & L & X).
 pose proof (lower_speed Q) as R.
 assert (A:4<=increase Q).
 { assert (4<=2^slow Q) by (change 4 with (2^2);apply Z.pow_le_mono_r;unfold slow;lia). lia. }
 assert (Y:2^37*root_power ka<=increase Q*startMass ka).
 { apply (proj2 (Z.mul_le_mono_pos_r _ _ _ V)).
   rewrite <- (Z.mul_assoc (increase Q)).
   eapply Z.le_trans;[|exact (Z.mul_le_mono_nonneg _ _ (2^(199+2*Z.of_nat ka)*root_power ka) _
      (Z.pow_nonneg 2 (slow Q) ltac:(lia)) R ltac:(apply Z.mul_nonneg_nonneg;
       [apply Z.pow_nonneg;lia|lia]) L)].
   replace (2^37*root_power ka*base_power ka) with
      ((2^37*base_power ka)*root_power ka) by ring.
   rewrite Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[lia|].
   unfold base_power. rewrite <-!Z.pow_add_r by (unfold pK,slow;lia).
   apply Z.pow_le_mono_r;lia. }
 pose proof (proj2 (ceiling_bounds ka K)). nia.
Qed.
End lin3e547_bounds.

Module lin3e548_cut.
Import lin3e546_gate lin3e546_cut lin3e83_law lin3e547_product lin3e547_unit lin3e547_bounds lin3e35_kap.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt lin3e9_inv.btoks lin3e237_value.price3 lin3r13_psi.psi lin3e93_sweep.p4 lin3e190_merge.mass
 lin3e529_amount.stopMass lin3e529_amount.stopValue lin3e366_drop.nextD lin3e366_drop.billD lin3e529_send.pricePair lin3e223_place.bigToken
 lin3e257_exit.exitR lin3h15_e504_hist.due lin3e257_div.token lin3e257_div.bill lin3h16_e507_seq.fee lin3e230_cost.thirdGap lin3h17_e512_turn.refund
 lin3h16_e512_range.payout lin3e280_gap.coin lin3e529_rows.quote lin3e271_full.train_cost lin3e229_hit.hitY lin3e229_hit.hitValue
 lin3e258_forecast.forecast lin3e252_amount.budget4 lin3e9_unit.KR lin3e38_k2.kap2K lin3e38_k2.c2K.
Definition firstOver k C := (forall q, q<C -> rootLimit k q) /\ ~rootLimit k C.
Theorem first_over k : 6<=k -> exists! C, firstOver k C.
Proof.
 intro K. assert (F:~rootLimit k (S (P0K k))).
 { apply late_date;[exact K|lia|unfold slow,pK;lia]. }
 assert (B:forall h, ~rootLimit k h -> exists C, firstOver k C).
 { intro h. induction h as [|h IH];intro X.
   - exists 0. split;[intros;lia|exact X].
   - destruct (Z_le_dec (increase h*startMass k) (limitMass k)) as [T|T].
     + exists (S h). split;[|exact X]. intros q Q.
       exact (prior_limit k q h K ltac:(lia) (proj2 (full_limit k h) T)).
     + apply IH. intro Y. exact (T (proj1 (full_limit k h) Y)). }
 destruct (B _ F) as (C & T). exists C. split;[exact T|].
 intros q [A U]. destruct T as [V W].
 destruct (Nat.lt_trichotomy C q) as [L|[E|G]];[exfalso;exact (W (A _ L))|exact E|exfalso;exact (U (V _ G))].
Qed.
Theorem at_cut k C q : 6<=k -> firstOver k C -> (rootLimit k q <-> q<C).
Proof.
 intros K [A F]. split;[|exact (A q)].
 intro T. destruct (lt_dec q C);[assumption|].
 exfalso. exact (F (prior_limit k C q K ltac:(lia) T)).
Qed.
End lin3e548_cut.

Module lin3e550_rate.
Import lin3e27_geo lin3e39_inst lin3e302_pure lin3e534_land lin3e223_place lin3e549_bounds lin3e547_product lin3e549_second lin3e549_normal
 lin3e547_unit lin3e311_factor lin3e309_factors.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition initialRise := muL lam2^6*lam2^5.
Lemma at_call u :
 increase (callDate u)=initialRise*lam3^Z.of_nat u.
Proof.
 unfold increase,callDate. cbv zeta.
 rewrite (proj2 (proj2 (proj2 (markers_four (S (S u)))))).
 replace (4*S (S u)+3-(2*S (S u)+2))%nat with (5+2*u)%nat by lia.
 replace (2*S (S u)+2)%nat with (6+2*u)%nat by lia.
 change lam3 with ((lam2*muL lam2)^2).
 rewrite <-Z.pow_mul_r,Z.pow_mul_l by lia.
 rewrite !Nat2Z.inj_add,!Nat2Z.inj_mul,!Z.pow_add_r by lia.
 change (Z.of_nat 2) with 2. change (Z.of_nat 5) with 5. change (Z.of_nat 6) with 6.
 unfold initialRise. ring.
Qed.
Lemma rate_numbers :
 2^125*initialRise<=2^20*lam2^3*lam3^2*(muL lam2*lam2^2).
Proof. vm_compute. discriminate. Qed.
Local Opaque factor lam3 initialRise startMass.
Lemma rate_floor ka : (6<=ka)%nat ->
 2^125*root_power ka^3*initialRise*startMass ka<=basePrice ka.
Proof.
 intro K. destruct (initial_ratio ka K) as (P & _ & T & _).
 pose proof (factor_floor (upperP ka) lam2 ltac:(unfold lam2;lia)) as A.
 change (2^20*root_power ka^3*lam2^3*lam3^2<=factor (upperP ka) lam2) in A.
 unfold basePrice.
 replace (2^125*root_power ka^3*initialRise*startMass ka)
   with (2^125*initialRise*(root_power ka^3*startMass ka)) by ring.
 eapply Z.le_trans;[apply Z.mul_le_mono_nonneg_r;[apply Z.mul_nonneg_nonneg;
    [apply Z.pow_nonneg|];lia|exact rate_numbers]|].
 replace (2^20*lam2^3*lam3^2*(muL lam2*lam2^2)*(root_power ka^3*startMass ka))
  with (2^20*root_power ka^3*lam2^3*lam3^2*(muL lam2*(lam2^2*startMass ka))) by ring.
 apply Z.mul_le_mono_nonneg_r;[unfold muL,lam2;lia|exact A].
Qed.
Theorem price_floor_at ka u :
 (6<=ka)%nat ->
 2^125*root_power ka^3*(increase (callDate u)*startMass ka)<=regularPrice ka u.
Proof.
 intro K. rewrite at_call. unfold regularPrice.
 replace (2^125*root_power ka^3*(initialRise*lam3^Z.of_nat u*startMass ka))
 with (lam3^Z.of_nat u*(2^125*root_power ka^3*initialRise*startMass ka)) by ring.
 apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;pose proof (lamNext_ge lam2 ltac:(unfold lam2;lia));change (2<=lam3) in H;lia|exact (rate_floor _ K)].
Qed.
End lin3e550_rate.

Module lin3e550_scale.
Import lin3e27_geo lin3e38_k2 lin3e39_inst lin3e20_zone lin3e546_gate lin3e38_fin lin3e223_place lin3e504_band lin3e304_many lin3e547_product
 lin3e547_bounds lin3e92_crossz lin3e83_law lin3e547_unit lin3e311_kappa lin3e305_transfer lin3e305_room lin3e309_factors.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma safe_small ka Q : (6<=ka)%nat -> (Q<=811)%nat -> rootLimit ka Q.
Proof.
 intros K U. apply safe_date;[exact K|].
 assert (A:31000+2*Z.of_nat ka<=pK ka).
 { pose proof (uK_l ka ltac:(lia)) as Y. unfold uK in Y. rewrite pK_l.
   assert (B:93100+6*Z.of_nat ka<=23*4^Z.of_nat ka).
   { clear Y. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
   lia. }
 lia.
Qed.
Local Opaque limitMass.
Lemma root_constant ka : (6<=ka)%nat -> kapT ka 0<=row_scale ka 0.
Proof.
 intro K. destruct (initial_ratio ka K) as (P & _ & T & _).
 pose proof (proj2 (ceiling_bounds ka K)) as B.
 pose proof (proj1 (full_limit ka 1) (safe_small ka 1 K ltac:(lia))) as X.
 change (273269653501*startMass ka<=limitMass ka) in X.
 change (kap2K ka<=68317413376*root_power ka).
 assert (Y:kap2K ka<=startMass ka).
 { unfold startMass,vL,lam2. pose proof (proj1 (due_band ka 0 K ltac:(lia))).
   unfold lo2K in *. lia. }
 lia.
Qed.
Theorem second_ceiling ka : (6<=ka)%nat ->
 threshold ka 1<=2^165*root_power ka^4.
Proof.
 intro K. eapply Z.le_trans.
 - exact (threshold_bound ka 1 (next_constant ka 0 ltac:(lia) (root_constant ka K))).
 - change (2*(lam3*4^Z.of_nat (Pnx (upperP ka)))<=2^165*root_power ka^4).
   rewrite quartic_size. fold (root_power ka).
   replace (2*(lam3*(2^16*root_power ka^4))) with
      (2*lam3*2^16*root_power ka^4) by ring.
   apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;pose proof (proj1 (initial_ratio ka K));lia|vm_compute;discriminate].
Qed.
End lin3e550_scale.

Module lin3e550_compare.
Import lin3e39_inst lin3e546_gate lin3e549_bounds lin3e547_product lin3e549_normal lin3e547_bounds lin3e547_unit lin3e550_scale lin3e550_rate
 lin3e550_gain.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma compare_scales X A D N V :
 0<X -> 0<A -> 0<=N -> 0<V -> 2^9*V<=N ->
 2^125*X^3*A<=D -> N*D<2^165*X^4 ->
 V*A<=2^31*X.
Proof.
 intros P U E J L B H.
 assert (M:2^9*V*(2^125*X^3*A)<2^165*X^4).
 { eapply Z.le_lt_trans;[|exact H]. apply Z.mul_le_mono_nonneg;
    [lia|exact L|apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;lia]|lia]|exact B]. }
 apply (proj2 (Z.mul_le_mono_pos_l _ _ _ (Z.mul_pos_pos (2^134) (X^3)
    ltac:(lia) (Z.pow_pos_nonneg X 3 P ltac:(lia))))).
 replace (2^134*X^3*(V*A)) with (2^9*V*(2^125*X^3*A)) by ring.
 replace (2^134*X^3*(2^31*X)) with (2^165*X^4) by ring. lia.
Qed.
Local Opaque lam3.
Lemma lead_bound u t : 9+148*Z.of_nat t<=extraBits u ->
 2^9*lam3^Z.of_nat t<=2^extraBits u.
Proof.
 intro H. eapply Z.le_trans.
 - apply Z.mul_le_mono_nonneg_l;[lia|apply (Z.pow_le_mono_l lam3 (2^148));pose proof high_scale;lia].
 - rewrite <-Z.pow_mul_r,<-Z.pow_add_r by lia. apply Z.pow_le_mono_r;lia.
Qed.
Local Opaque startMass lin3e309_factors.root_power initialRise regularPrice increase.
Theorem root_lead ka u t :
 (6<=ka)%nat -> accepts ka u -> 9+148*Z.of_nat t<=extraBits u ->
 rootLimit ka (callDate (u+t)).
Proof.
 intros K H N. apply full_limit.
 assert (V:0<lam3) by (pose proof high_scale;lia).
 assert (P:0<increase (callDate u)).
 { pose proof (lower_speed (callDate u)) as B.
   pose proof (Z.pow_pos_nonneg 2 (slow (callDate u)) ltac:(lia) ltac:(unfold slow;lia)). lia. }
 assert (E:increase (callDate (u+t))=lam3^Z.of_nat t*increase (callDate u)).
 { rewrite !at_call,Nat2Z.inj_add,Z.pow_add_r by lia. ring. }
 rewrite E,<-Z.mul_assoc.
 eapply Z.le_trans;[|exact (proj1 (ceiling_bounds ka K))].
 destruct (initial_ratio ka K) as (X & _ & S0 & _).
 exact (compare_scales _ _ (regularPrice ka u) (2^extraBits u) (lam3^Z.of_nat t) X (Z.mul_pos_pos _ _ P S0)
    (Z.pow_nonneg 2 (extraBits u) ltac:(lia)) (Z.pow_pos_nonneg lam3 (Z.of_nat t) V ltac:(lia))
    (lead_bound u t N) (price_floor_at ka u K)
    (Z.lt_le_trans _ _ _ (extra_cost ka u K H) (second_ceiling ka K))).
Qed.
End lin3e550_compare.

Module lin3e550_early.
Import lin3e27_geo lin3e223_place lin3e547_product lin3e549_second lin3e302_rise lin3e549_normal lin3e83_law lin3e549_curve lin3e547_unit
 lin3e305_transfer lin3e305_room lin3e309_factors lin3e550_gain lin3e311_small lin3e305_rate.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque startMass root_power.
Lemma seed_scale ka E :
 (6<=ka)%nat -> 0<=E -> E+2*Z.of_nat ka+495<=pK ka ->
 2^E*(lam2^8*startMass ka)<=row_scale ka 0.
Proof.
 intros K P U. destruct (initial_ratio ka K) as (X & V & A & _ & B).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ V)).
 rewrite <-!Z.mul_assoc.
 eapply Z.le_trans.
 - apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;lia|].
   apply Z.mul_le_mono_nonneg_l;[unfold lam2;lia|exact B].
 - change (row_scale ka 0) with (lam2*root_power ka).
   replace (lam2*root_power ka*base_power ka) with (lam2*base_power ka*root_power ka) by ring.
   rewrite !Z.mul_assoc. apply Z.mul_le_mono_nonneg_r;[lia|].
   eapply Z.le_trans with (base_power ka);[|unfold lam2;lia].
   assert (J:lam2^8<=2^288) by (vm_compute;discriminate).
   eapply Z.le_trans.
   + apply Z.mul_le_mono_nonneg_r;[apply Z.pow_nonneg;(clear;lia)|].
     apply Z.mul_le_mono_nonneg_l;[apply Z.pow_nonneg;(clear;lia)|exact J].
   + unfold base_power. rewrite <-!Z.pow_add_r by (clear - K P;lia). apply Z.pow_le_mono_r;(clear - U;lia).
Qed.
Local Opaque lin3e39_inst.lam3 basePrice.
Theorem safe_second ka u :
 (6<=ka)%nat -> 149*Z.of_nat u+2*Z.of_nat ka+636<=pK ka -> accepts ka u.
Proof.
 intros K U.
 assert (W:2^(4+149*Z.of_nat u)*basePrice ka<=row_scale ka 1).
 { pose proof (proj1 (proj2 (proj2 (initial_ratio _ K)))) as B.
   pose proof (transfer_step ka 0 4 (lam2^8*startMass ka)
     (141+149*Z.of_nat u) (4+149*Z.of_nat u)
     ltac:(lia) ltac:(unfold lam2;lia) ltac:(lia) ltac:(change (depth_unit 0) with 1;lia)
     (seed_scale ka (141+149*Z.of_nat u) K ltac:(lia) ltac:(lia))) as A.
   pose proof (regular_transfer ka 0) as D.
   change (upward (upperP ka) lam2 4 (lam2^8*startMass ka)=1*basePrice ka) in D.
   rewrite Z.mul_1_l in D. rewrite <-D. exact A. }
 pose proof (base_positive _ K) as Y.
 refine (price_small ka 1 (u/2) u (basePrice ka) (4+149*Z.of_nat u) 148
   ltac:(lia) ltac:(lia) ltac:(lia) (proj2 high_scale) _ W).
 pose proof (Nat.Div0.mul_div_le u 2). lia.
Qed.
End lin3e550_early.

Module lin3e550_first.
Import lin3e549_gate lin3e546_gate lin3e549_bounds lin3e549_normal lin3e92_crossz lin3e83_law lin3e549_curve lin3e550_scale lin3e550_gain
 lin3e550_compare lin3e548_cut lin3e550_early.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Definition firstPrice ka x := forall u, accepts ka u <-> u<x.
Definition beyond x := x+(x-200)/180.
Lemma forward_price ka u :
 6<=ka -> accepts ka u -> rootLimit ka (callDate (beyond (S u))).
Proof.
 intros K A. destruct (lt_dec u 199) as [U|U].
 - apply safe_small;[exact K|]. unfold callDate,beyond.
   rewrite Nat.div_small by lia. lia.
 - replace (beyond (S u)) with (u+S ((S u-200)/180)) by (unfold beyond;lia).
   apply (root_lead ka u _ K A).
   unfold extraBits. rewrite Nat.Div0.div_div.
   pose proof (Nat.Div0.mul_div_le (S u-200) 180).
   pose proof (Nat.div_mod u (2*3) ltac:(lia)).
   pose proof (Nat.mod_upper_bound u (2*3) ltac:(lia)). lia.
Qed.
Lemma price_dec ka u : {accepts ka u}+{~accepts ka u}.
Proof. unfold accepts,priceTest. apply Z_lt_dec. Defined.
Theorem first_price ka : 6<=ka -> exists! x, firstPrice ka x.
Proof.
 intro K. destruct (first_over ka K) as (C & E & _).
 assert (F:~accepts ka C).
 { intro H. pose proof (proj1 (at_cut ka C _ K E) (forward_price _ _ K H)).
   unfold callDate,beyond in *. lia. }
 assert (D:forall h, ~accepts ka h -> exists x, firstPrice ka x).
 { intro h. induction h as [|h IH];intro N.
   - exists 0. intro u. split;[intro H;exact (False_rect _ (N (earlier_accepts ka 0 u K ltac:(lia) H)))|lia].
   - destruct (price_dec ka h) as [A|A];[|exact (IH A)].
     exists (S h). intro u. split.
     + intro H. destruct (lt_dec u (S h));[assumption|].
       exact (False_rect _ (N (earlier_accepts ka (S h) u K ltac:(lia) H))).
     + intro U. exact (earlier_accepts ka u h K ltac:(lia) A). }
 destruct (D C F) as (x & X). exists x. split;[exact X|].
 intros y Y. apply Nat.le_antisymm;apply Nat.nlt_ge;intro B.
 - exact (Nat.lt_irrefl y (proj1 (Y y) (proj2 (X y) B))).
 - exact (Nat.lt_irrefl x (proj1 (X x) (proj2 (Y x) B))).
Qed.
Theorem second_before_root ka x :
 6<=ka -> firstPrice ka x ->
 (pK ka<149*Z.of_nat x+2*Z.of_nat ka+636)%Z /\
 200<x /\ rootLimit ka (callDate (beyond x)).
Proof.
 intros K J.
 assert (H:(pK ka<149*Z.of_nat x+2*Z.of_nat ka+636)%Z).
 { apply Z.lt_nge. intro D. exact (Nat.lt_irrefl x (proj1 (J x) (safe_second ka x K D))). }
 split;[exact H|].
 assert (B:200<x).
 { apply (proj1 (J 200)). apply safe_second;[exact K|].
   pose proof (uK_l ka ltac:(lia)) as Y. unfold uK in Y. rewrite pK_l.
   assert (A:(93100+6*Z.of_nat ka<=23*4^Z.of_nat ka)%Z).
   { clear Y H J. induction K as [|k K IH];[lia|]. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. lia. }
   lia. }
 split;[exact B|]. destruct x as [|u];[lia|].
 exact (forward_price ka u K (proj2 (J u) ltac:(lia))).
Qed.
End lin3e550_first.

Module lin3e555_pair.
Import lin3e27_geo lin3e39_link lin3e39_inst lin3e35_kap lin3e514_deficit lin3e511_scale lin3e522_origin lin3e522_turn lin3e493_match lin3e9_inv
 lin3e555_age lin3e93_sweep.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque lin3e525_tick.lastPaid lin3e257_div.token lin3h15_e505_pay.exitPay lin3e318_probe.choice lin3e313_index.first_bad lin3e257_gate.outR
 lin3e553_scan.upperAmount lin3e549_normal.regularPrice lam3 kap3K.
Local Transparent lin3e257_exit.exitR.
Lemma tick_algebra s f a l k x m u v :
 15*(s-x)=f+a+u*m -> 15*vL l k x= -(l-1)*a+v*m ->
 15*(s-scG l k x)=f+l*a+(u-v)*m /\
 15*vL l k (scG l k x)= -(l-1)*(l*a)+l*v*m.
Proof.
 intros E V. split.
 - replace (15*(s-scG l k x)) with (15*(s-x)-15*vL l k x) by (unfold scG,vL;ring).
   rewrite E,V. ring.
 - rewrite vL_scG. replace (15*(l*vL l k x)) with (l*(15*vL l k x)) by ring.
   rewrite V. ring.
Qed.
End lin3e555_pair.

Module lin3e697_bound.
Import lin3e27_geo lin3e38_sz lin3e38_lvl lin3e38_k2 lin3e223_place lin3e227_upper lin3e309_factors lin3e546_gate lin3e547_product lin3e547_unit
 lin3e547_bounds lin3e550_scale.
Local Open Scope Z_scope.
Local Opaque increase startMass limitMass base_power root_power lin3h17_e546_gate.rootLimit lin3e83_law.pK lin3e35_kap.P0K.
Lemma root_upper k q :
 (6<=k)%nat -> 0<=increase q ->
 increase q * 2^(207+2*Z.of_nat k)<=2^31*base_power k -> rootLimit k q.
Proof.
 intros K A B. destruct (initial_ratio k ltac:(lia)) as (X & U & _ & _ & E).
 apply (proj2 (full_limit k q)). refine (Z.le_trans _ _ _ _ (proj1 (ceiling_bounds k ltac:(lia)))).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ U)).
 rewrite <-Z.mul_assoc.
 refine (Z.le_trans _ _ _ (Z.mul_le_mono_nonneg_l _ _ _ A E) _).
 rewrite Z.mul_assoc. rewrite <- (Z.mul_assoc (2^31)), (Z.mul_comm (root_power k)), Z.mul_assoc.
 exact (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ X) B).
Qed.
Lemma root_lower k q :
 (6<=k)%nat -> 0<=increase q ->
 2^41*base_power k<=increase q*2^(199+2*Z.of_nat k) ->
 2^41*root_power k<=increase q*startMass k.
Proof.
 intros K A B. destruct (initial_ratio k ltac:(lia)) as (X & U & _ & E & _).
 apply (proj2 (Z.mul_le_mono_pos_r _ _ _ U)).
 rewrite <- (Z.mul_assoc (increase q)).
 refine (Z.le_trans _ _ _ _ (Z.mul_le_mono_nonneg_l _ _ _ A E)).
 rewrite <- (Z.mul_assoc (2^41)), (Z.mul_comm (root_power k)), !Z.mul_assoc.
 exact (Z.mul_le_mono_nonneg_r _ _ _ (Z.lt_le_incl _ _ X) B).
Qed.
Local Transparent root_power.
Lemma full_cost k :
 (6<=k)%nat ->
 vL lam2 (kap2K k) (tollL (upperP k))<=2^41*root_power k.
Proof.
 intro K. pose proof (root_constant k ltac:(lia)) as B.
 change (kap2K k<=lam2*root_power k) in B.
 pose proof (regPL k 1 ltac:(lia)) as H. change (RegSz (upperP k)) in H.
 unfold vL,tollL. rewrite (UK_R _ H).
 pose proof (L_A _ H). unfold lam2,root_power in *. lia.
Qed.
End lin3e697_bound.

Module lin3h14_line.
Import lin3e27_geo lin3e38_k2 lin3e83_law lin3e92_inv lin3e224_class lin3e227_relay.
Local Open Scope Z_scope.
Notation massZ ka x := (vL lam2 (kap2K ka) x) (only parsing).
Theorem mass_form ka i t :
 (3<=ka)%nat -> expOK i (2+t) ->
 massZ ka (balanceAt ka i t)=magnify ka*(17*Yq ka i (2+t)*(5*Bq ka-1)).
Proof.
 intros K E. unfold balanceAt. rewrite factor_balance.
 rewrite (vv_tok ka K i (2+t)%nat ltac:(lia) E). reflexivity.
Qed.
Lemma yq_shift ka i j :
 (2<=j)%nat -> expOK i j -> Yq ka (i+3) (S j)=16336*Yq ka i j.
Proof.
 intros J E. unfold expOK in E. unfold Yq. rewrite !p2_pow.
 replace (S j-2)%nat with (S (j-2)) by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia.
 replace (4*Z.of_nat (i+3)-6-8*Z.succ (Z.of_nat (j-2)))
   with (4+(4*Z.of_nat i-6-8*Z.of_nat (j-2))) by lia.
 rewrite Z.pow_add_r by lia. change (2^4) with 16. ring.
Qed.
Theorem shift_mass ka i t :
 (3<=ka)%nat -> expOK i (2+t) ->
 massZ ka (balanceAt ka (i+3) (S t))=16336*massZ ka (balanceAt ka i t).
Proof.
 intros K E.
 rewrite (mass_form ka (i+3) (S t) K) by (unfold expOK in *;lia).
 rewrite (mass_form ka i t K E).
 change (2+S t)%nat with (S (2+t)).
 rewrite (yq_shift ka i (2+t) ltac:(lia) E). ring.
Qed.
End lin3h14_line.

Module lin3h17_limit.
Import lin3e227_relay lin3e259_index lin3e27_geo lin3e38_k2 lin3e92_inv lin3e504_hist lin3e525_plan lin3e546_order lin3e546_gate lin3e550_scale
 lin3h14_line lin3h15_e504_hist lin3h15_e525_plan lin3h17_e546_gate.
Local Open Scope Z_scope.
Lemma due_line ka Q : @lin3h15_e504_hist.due true ka Q=balanceAt ka (17+8*Q) (2+2*Q).
Proof. rewrite (@lin3h15_e525_plan.amount_at true ka Q). reflexivity. Qed.
Lemma limit_aux (m Q:nat) (V0 V1 M:Z) :
 0<=V0 -> V0=16336*V1 ->
 muL lam2^Z.of_nat m*(lam2^Z.of_nat Q*V0)<=lam2^Z.of_nat m*M ->
 muL lam2^Z.of_nat m*(lam2^Z.of_nat Q*V1)<=lam2^Z.of_nat m*M.
Proof.
 intros P E H. subst V0.
 assert (L:1<=lam2) by (unfold lam2;lia).
 assert (U:0<=muL lam2) by (unfold muL;lia).
 pose proof (Z.pow_nonneg _ (Z.of_nat m) U) as A. pose proof (Z.pow_nonneg _ (Z.of_nat Q) (Z.le_trans 0 1 _ Z.le_0_1 L)) as B.
 revert H A B. generalize (lam2^Z.of_nat m*M). generalize (muL lam2^Z.of_nat m). generalize (lam2^Z.of_nat Q).
 clear - P. intros c b a H A B.
 assert (T:0<=(b*c)*V1) by (apply Z.mul_nonneg_nonneg;[apply Z.mul_nonneg_nonneg;assumption|lia]).
 replace (b*(c*(16336*V1))) with (16336*((b*c)*V1)) in H by ring.
 replace (b*(c*V1)) with ((b*c)*V1) by ring. lia.
Qed.
Lemma seed_scale ka : (6<=ka)%nat ->
 vL lam2 (kap2K ka) (lin3e504_hist.due ka 0)=16336*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0).
Proof.
 intro K. rewrite (due_line ka 0),lin3e525_plan.amount_at.
 replace (20+8*0)%nat with (17+3)%nat by reflexivity. replace (3+2*0)%nat with (S 2) by reflexivity.
 replace (17+8*0)%nat with 17%nat by reflexivity. replace (2+2*0)%nat with 2%nat by reflexivity.
 apply shift_mass;[lia|unfold expOK;lia].
Qed.
Theorem origin_limit ka Q :
 (6<=ka)%nat -> lin3e546_gate.rootLimit ka Q -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof.
 intros K H.
 exact (limit_aux (markerAt 2 Q) Q _ _ _ (proj2 (lin3e546_order.due_floor ka 0 K)) (seed_scale ka K) H).
Qed.
Theorem origin_small ka Q : (6<=ka)%nat -> (Q<=811)%nat -> @lin3h17_e546_gate.rootLimit true ka Q.
Proof. intros K U. exact (origin_limit ka Q K (safe_small ka Q K U)). Qed.
End lin3h17_limit.
