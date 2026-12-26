From L3 Require lin3e15_inst lin3e20_zone lin3e223_place lin3e237_amount lin3e238_capacity lin3e238_formula lin3e238_range lin3e238_small lin3e255_tick lin3e257_measured lin3e259_index lin3e27_geo lin3e288_reserve lin3e302_pure lin3e34_tr lin3e38_fin lin3e38_k2 lin3e39_inst lin3e39_link lin3e40_l3 lin3e41_fin lin3e41_tow lin3e42_fast lin3e504_age lin3e508_dist lin3e514_deficit lin3e516_digit lin3e522_tests lin3e525_pass lin3e525_tick lin3e530_ledger lin3e534_land lin3e537_cross lin3e549_error lin3e549_fee lin3e549_field lin3e549_four lin3e549_weight lin3e551_gap lin3e554_factor lin3e554_guard lin3e578_head lin3e596_digit lin3e93_sweep lin3e9_inv lin3h15_base lin3h15_e504_band lin3h15_e504_hist lin3h15_e505_pay lin3h15_e505_survive lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e546_band lin3h17_e546_cut lin3h17_e546_gate lin3h17_e546_order lin3h17_e549_bounds lin3h17_limit lin3h18_call lin3h18_touch lin3k_phi.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3h15_base lin3h17_limit lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e42_fast lin3e255_tick lin3e525_tick lin3e549_four lin3e549_weight lin3e549_fee lin3e549_error lin3e549_field lin3e534_land lin3e238_small lin3e238_capacity lin3e238_range lin3e238_formula lin3e554_factor lin3e516_digit lin3e522_tests lin3e554_guard lin3e40_l3 lin3e41_fin lin3e39_inst lin3e537_cross lin3e504_age lin3e508_dist lin3e530_ledger lin3e257_measured lin3e39_link lin3e38_fin lin3e259_index lin3e20_zone lin3e9_inv lin3e237_amount lin3e514_deficit lin3e223_place lin3e525_pass lin3e34_tr lin3e302_pure lin3e27_geo lin3e15_inst lin3h15_e504_hist lin3h15_e504_band lin3h15_e505_pay lin3h15_e505_survive lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e546_order lin3h17_e546_band lin3h17_e546_cut lin3h17_e546_gate lin3h17_e549_bounds lin3h18_call.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K due lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Local Notation starting_at := (@lin3h17_e549_bounds.starting_at LINE_).
Local Notation dated_bounds := (@lin3h17_e549_bounds.dated_bounds LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation older_index := (@lin3h17_e546_order.older_index LINE_).
Local Notation later_index := (@lin3h17_e546_order.later_index LINE_).
Local Notation aged_band := (@lin3h15_e504_band.aged_band LINE_).
Local Notation written_exit := (@lin3h15_e505_survive.written_exit LINE_).
Local Notation due_mass := (@lin3h15_e504_hist.due_mass LINE_).
Local Notation refund_rich := (@lin3h18_call.refund_rich LINE_).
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
Theorem root_ready_cycle ka u G :
 6<=ka -> rootLimit ka (4*S (S u)+3) -> rich (upperP ka) G ->
 cycleReady (lowD ka 3) (core0 ka u) G.
Proof.
 intros K L T. split;[apply root_ok;lia|].
 split;[exact (regA_PL ka 1 ltac:(lia))|].
 split;[apply (priced_cycle ka u (4*S (S u)+3) K);[lia|exact L]|].
 rewrite <-core0_next. exact (conj (priced_cycle ka (S u) _ K (le_n _) L) T).
Qed.
Lemma pass_exit ka Q m : 6<=ka -> passAt lam2 (kap2K ka) (due ka 0) Q m=exitPay ka Q m.
Proof. intro K. unfold passAt. rewrite starting_at by exact K. reflexivity. Qed.
Lemma core_pays ka u : 6<=ka -> let x:=core0 ka u in let d:=2*u+2 in
 reG lam2 (kap2K ka) x=exitPay ka (2*d) d /\ rbG lam2 (kap2K ka) x=exitPay ka (2*d+1) (S d) /\
 rcG lam2 (kap2K ka) x=exitPay ka (2*d+2) (S d) /\ rdG lam2 (kap2K ka) x=exitPay ka (2*d+3) (S (S d)).
Proof.
 intros K x d.
 destruct (cycle_payments lam2 (kap2K ka) (due ka 0) ltac:(unfold lam2;lia)
   (4*u+3) (2*u+1) ltac:(lia)) as (A & B & C & D & _).
 unfold x,core0. rewrite <-A,<-B,<-C,<-D,!pass_exit by exact K. unfold d.
 repeat split;f_equal;lia.
Qed.
Lemma amount_row ka u G : 6<=ka -> let d:=2*u+2 in
 further (upperP ka) (exitPay ka (2*d+3) (S (S d))) (fee ka d) (far ka d G)=toRow (lowD ka 3) (core0 ka u) G.
Proof.
 intros K d. pose proof (core_pays ka u K) as H. cbv zeta in H. fold d in H. destruct H as (A & B & C & D).
 unfold toRow,trainAt. change (dP (lowD ka 3)) with (upperP ka).
 change (dlam (lowD ka 3)) with lam2. change (dkap (lowD ka 3)) with (kap2K ka).
 rewrite A,B,C,D,far_save. reflexivity.
Qed.
Lemma refund_core ka u : 6<=ka -> refund ka (2*u+2)=paidGap (lowD ka 3) (core0 ka u).
Proof.
 intros K. pose proof (core_pays ka u K) as H. cbv zeta in H. destruct H as (A & B & C & D).
 unfold paidGap,fromRow,trainAt. change (dP (lowD ka 3)) with (upperP ka).
 change (dlam (lowD ka 3)) with lam2. change (dkap (lowD ka 3)) with (kap2K ka).
 rewrite B,C,D. reflexivity.
Qed.
Definition firstAmount ka := further (upperP ka) (exitPay ka 11 6) (fee ka 4) (far ka 4 (refund ka 2)).
Local Open Scope Z_scope.
Local Opaque lam3 kap3K budget3 aged.
Lemma amount_mass ka : (7<=ka)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka 11 ->
 vL lam3 (kap3K ka) (firstAmount ka)=factor (upperP ka) lam2*vL lam2 (kap2K ka) (core0 ka 0).
Proof.
 intros K S0 L. assert (K6:(6<=ka)%nat) by lia.
 assert (E:firstAmount ka=toRow (lowD ka 3) (nextCore (lowD ka 3) (core0 ka 0)) (paidGap (lowD ka 3) (core0 ka 0))).
 { rewrite <-(core0_next ka 0),<-(refund_core ka 0 K6). exact (amount_row ka 1 (refund ka 2) K6). }
 assert (R:rich (upperP ka) (paidGap (lowD ka 3) (core0 ka 0))).
 { rewrite <-(refund_core ka 0 K6). apply (refund_rich ka 2 K S0).
   exact (prior_limit ka (2*2+3) 11 K6 ltac:(lia) L). }
 pose proof (root_ready_cycle ka 0 _ K6 L R) as C.
 pose proof (ordinary_mass _ _ _ C (lin3e551_gap.restored_token _ _ R)) as M.
 rewrite <-E,lin3e578_head.as_upper in M. exact M.
Qed.
Lemma amount_exact ka : (7<=ka)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka 11 ->
 firstAmount ka=budget3 ka (core0 ka 0).
Proof.
 intros K S0 L. pose proof (amount_mass ka K S0 L) as M.
 pose proof (triple_factor ka (core0 ka 0) ltac:(lia)) as T. cbv zeta in T.
 rewrite <-factor3,<-M in T. pose proof lam3_ge as G. unfold vL in T.
 apply (Z.mul_reg_l _ _ (lam3-1));lia.
Qed.
Lemma old_bound ka Q j :
 (6<=ka)%nat -> (j<=Q)%nat -> rootLimit ka (Nat.max Q (2*j)) -> old ka (S Q) j<=M2K ka.
Proof.
 intros K J H. set (n:=Nat.max Q (2*j)) in *.
 assert (A:fitsLast ka n (markerAt 2 n)) by exact (proj1 (limit_iff _ _ K) H).
 assert (E:(j<=markerAt 2 n<=n)%nat).
 { unfold markerAt. pose proof (Nat.div_mod (n+1) 2 ltac:(lia)).
   pose proof (Nat.mod_upper_bound (n+1) 2 ltac:(lia)). unfold n in *. lia. }
 assert (V:old ka (S Q) j<=old ka (S n) j).
 { assert (Q<=n)%nat by (unfold n;lia). clear A E H. clearbody n. induction H0 as [|q H0 IH];[lia|].
   exact (Z.le_trans _ _ _ IH (later_index ka (S q) j K ltac:(lia))). }
 eapply Z.le_trans;[exact V|]. eapply Z.le_trans;[exact (older_index ka (S n) j (markerAt 2 n) K ltac:(lia))|exact A].
Qed.
Lemma core_age ka : (6<=ka)%nat -> core0 ka 0=aged ka 1 (due ka 2).
Proof.
 intro K. unfold core0. rewrite pass_exit by exact K.
 change (exitPay ka 3 1=aged ka 1 (due ka 2)). rewrite (written_exit ka 3 1 K ltac:(lia)). reflexivity.
Qed.
Lemma core_tiny ka : (6<=ka)%nat -> rootLimit ka 24 -> tiny3 ka (core0 ka 0).
Proof.
 intros K H. rewrite core_age by exact K. pose (d:=2%nat).
 pose (j:=(d-1)%nat). change (tiny3 ka (aged ka j (due ka d))). set (u:=aged ka j (due ka d)).
 pose proof (aged_band ka d j ltac:(lia) ltac:(unfold j,d;lia)) as (L & _ & V).
 unfold lo2K in L. fold u in L,V.
 pose proof (kap_positive ka ltac:(lia)) as C.
 assert (B:aged ka (11+j) (due ka d)<=M2K ka) by
   exact (old_bound ka 14 12 K ltac:(lia) H).
 split;[lia|]. split;[exact C|].
 apply (room_tiny lam2 _ u _ (M2K ka) eq_refl ltac:(lia) C).
 - unfold M2K. change ((4^Z.of_nat (upperP ka)-(12*Z.of_nat (upperP ka)+16))/4<=4^Z.of_nat (upperP ka)).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP ka)) ltac:(lia)). lia.
 - assert (Y:vL lam2 (kap2K ka) (aged ka (11+j) (due ka d))<=vL lam2 (kap2K ka) (M2K ka))
      by (unfold vL,lam2;lia).
   eapply Z.le_trans;[|exact Y]. unfold u. rewrite !aged_mass,Nat2Z.inj_add,Z.pow_add_r by lia.
   rewrite <-Z.mul_assoc. rewrite <-aged_mass.
   apply Z.mul_le_mono_nonneg_r;[exact V|apply Z.lt_le_incl;reflexivity].
Qed.
Lemma amount_band ka : (7<=ka)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka 24 ->
 lo3K ka<=firstAmount ka<=M3K ka.
Proof.
 intros K S0 H. assert (K6:(6<=ka)%nat) by lia.
 rewrite (amount_exact ka K S0 (prior_limit ka 11 24 K6 ltac:(lia) H)).
 exact (proj1 (third_range ka _ ltac:(lia) (core_tiny ka K6 H))).
Qed.
Lemma amount_digit ka : (7<=ka<=31)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka 11 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 (p4 (ka+8) | 15*vL lam3 (kap3K ka) (firstAmount ka)).
Proof.
 intros K S0 L [z Z0]. assert (K6:(6<=ka)%nat) by lia.
 rewrite (amount_mass ka ltac:(lia) S0 L),(core_age ka K6),aged_mass.
 pose proof (due_mass ka 2 0 K6) as D. change (due ka (2+0)) with (due ka 2) in D. rewrite D.
 change (Z.of_nat 1) with 1. change (Z.of_nat 2) with 2. rewrite Z.pow_1_r.
 assert (L2:lam2^2=1086683238481*p4 16) by reflexivity.
 assert (Q1:p4 39=p4 (31-ka)*p4 (ka+8)) by (rewrite <-quad_plus;f_equal;lia).
 assert (Q2:p4 39=p4 16*p4 23) by (rewrite <-quad_plus;reflexivity).
 rewrite L2. revert Z0. generalize (vL lam2 (kap2K ka) (due ka 0)). intros m Z0.
 exists (factor (upperP ka) lam2*muL lam2*1086683238481*p4 (31-ka)*z).
 transitivity (factor (upperP ka) lam2*muL lam2*1086683238481*z*p4 39).
 - rewrite Q2.
   replace (15*(factor (upperP ka) lam2*(muL lam2*(1086683238481*p4 16*m))))
     with (factor (upperP ka) lam2*muL lam2*1086683238481*p4 16*(15*m)) by ring.
   rewrite Z0. ring.
 - rewrite Q1. ring.
Qed.
Lemma amount_class ka : (7<=ka<=31)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka 11 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 firstAmount ka mod mZ (ka+7)=c3h ka.
Proof.
 intros K S0 L Hd. unfold c3h,c3K.
 apply (proj2 (class_divides (ka+7) lam3 (kap3K ka) (c3z ka) _ (hres3_K ka (ka+7) ltac:(lia)
   ltac:(pose proof (Hj9 ka ltac:(lia));lia)) multiplier_coprime)).
 unfold mZ. rewrite <-p4_eq. replace (S (ka+7)) with (ka+8)%nat by lia.
 exact (amount_digit ka K S0 L Hd).
Qed.
Theorem amount_admt ka : (7<=ka<=31)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka 24 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 loneAdmission (d3K ka 0 0 0) (firstAmount ka).
Proof.
 intros K S0 H Hd. assert (K6:(6<=ka)%nat) by lia.
 pose proof (amount_band ka ltac:(lia) S0 H) as Band.
 pose proof (amount_class ka K S0 (prior_limit ka 11 24 K6 ltac:(lia) H) Hd) as Class.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (upper_tests _ (ka+7) (c3h ka) lam3 (kap3K ka) _ _ _ (firstAmount ka) H4
   (lvg3_K ka ltac:(lia)) Band Class) as [Land Merge].
 split;[|exact Merge].
 split;[exact (lvg3_T ka ltac:(lia))|]. split;[exact H4|].
 change (tested (ucz3 lin3k_phi.pA) (upstairs ka) (lo3K ka) (M3K ka) (firstAmount ka) []).
 apply (proj2 (test_equiv _ _ _ _ _ H4)). split;[constructor|].
 change (newL (upstairs ka) (firstAmount ka) []) with [firstAmount ka].
 constructor;[exact (conj Band Land)|constructor].
Qed.
End Line.
Local Open Scope Z_scope.
Lemma origin_digit ka : (6<=ka)%nat -> (p4 23 | 15*vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Proof.
 intro K. destruct (lin3e596_digit.root_digit ka K) as [z Z0].
 rewrite (lin3h17_limit.seed_scale ka K) in Z0. revert Z0.
 generalize (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)). intros m Z0.
 apply (Gauss (p4 23) 1021 (15*m)).
 - exists (1+2*z). change (p4 25) with (16*p4 23) in Z0. lia.
 - apply Zgcd_1_rel_prime. reflexivity.
Qed.
Lemma amount_call ka : lin3h18_touch.callAmount ka 4 (@lin3h17_e512_turn.refund true ka 2)=@firstAmount true ka.
Proof.
 unfold lin3h18_touch.callAmount,firstAmount.
 replace (2*4+3)%nat with 11%nat by reflexivity. reflexivity.
Qed.
