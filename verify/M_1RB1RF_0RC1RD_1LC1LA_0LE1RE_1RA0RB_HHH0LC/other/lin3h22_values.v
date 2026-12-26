From L3 Require lin3e20_zone lin3e223_place lin3e238_capacity lin3e238_formula lin3e238_range lin3e238_small lin3e257_measured lin3e27_geo lin3e288_reserve lin3e302_pure lin3e38_fin lin3e38_k2 lin3e39_inst lin3e40_l3 lin3e41_fin lin3e41_tow lin3e503_direct lin3e504_age lin3e508_dist lin3e514_deficit lin3e516_digit lin3e522_exact lin3e522_tests lin3e525_tick lin3e549_error lin3e549_fee lin3e549_field lin3e549_weight lin3e551_gap lin3e554_factor lin3e578_head lin3e93_sweep lin3e9_inv lin3h15_base lin3h15_e504_band lin3h15_e504_hist lin3h15_e505_pay lin3h15_e505_survive lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3h18_call lin3h20_admt.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3h15_base lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e288_reserve lin3e503_direct lin3e525_tick lin3e549_weight lin3e549_fee lin3e549_error lin3e549_field lin3e238_small lin3e238_capacity lin3e238_range lin3e238_formula lin3e554_factor lin3e516_digit lin3e522_tests lin3e40_l3 lin3e41_fin lin3e39_inst lin3e504_age lin3e508_dist lin3e257_measured lin3e38_fin lin3e20_zone lin3e9_inv lin3e514_deficit lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h15_e504_band lin3h15_e505_pay lin3h15_e505_survive lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3h18_call lin3e522_exact lin3h20_admt.
Local Open Scope nat_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K due lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation aged_band := (@lin3h15_e504_band.aged_band LINE_).
Local Notation written_exit := (@lin3h15_e505_survive.written_exit LINE_).
Local Notation due_mass := (@lin3h15_e504_hist.due_mass LINE_).
Local Notation refund_rich := (@lin3h18_call.refund_rich LINE_).
Definition amountAt ka u := further (upperP ka) (exitPay ka (2*(2*S u+2)+3) (S (S (2*S u+2)))) (fee ka (2*S u+2))
 (far ka (2*S u+2) (refund ka (2*u+2))).
Lemma span_grows ka u : ka+7<=spanT 2 -> ka+7<=spanT (2*u+2).
Proof. unfold spanT. lia. Qed.
Local Open Scope Z_scope.
Local Opaque lam3 kap3K lin3e237_amount.budget3 aged.
Lemma call_mass ka u : (7<=ka)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka (4*S (S u)+3) ->
 vL lam3 (kap3K ka) (amountAt ka u)=factor (upperP ka) lam2*vL lam2 (kap2K ka) (core0 ka u).
Proof.
 intros K S0 L. assert (K6:(6<=ka)%nat) by lia.
 assert (E:amountAt ka u=toRow (lowD ka 3) (nextCore (lowD ka 3) (core0 ka u)) (paidGap (lowD ka 3) (core0 ka u))).
 { rewrite <-(core0_next ka u),<-(refund_core ka u K6). exact (amount_row ka (S u) (refund ka (2*u+2)) K6). }
 assert (R:rich (upperP ka) (paidGap (lowD ka 3) (core0 ka u))).
 { rewrite <-(refund_core ka u K6). apply (refund_rich ka (2*u+2) K (span_grows ka u S0)).
   exact (prior_limit ka (2*(2*u+2)+3) (4*S (S u)+3) K6 ltac:(lia) L). }
 pose proof (root_ready_cycle ka u _ K6 L R) as C.
 pose proof (ordinary_mass _ _ _ C (lin3e551_gap.restored_token _ _ R)) as M.
 rewrite <-E,lin3e578_head.as_upper in M. exact M.
Qed.
Lemma core_form ka u : (6<=ka)%nat -> core0 ka u=aged ka (2*u+1) (due ka (2*u+2)).
Proof.
 intro K. unfold core0. rewrite pass_exit by exact K.
 rewrite (written_exit ka (4*u+3) (2*u+1) K ltac:(lia)). unfold atAge.
 replace (4*u+3-(2*u+1))%nat with (2*u+2)%nat by lia.
 replace (4*u+3-(2*u+2))%nat with (2*u+1)%nat by lia. reflexivity.
Qed.
Definition wt (u:nat) : Z := muL lam2^Z.of_nat (2*u+1)*lam2^Z.of_nat (2*u+2).
Lemma core_mass ka u : (6<=ka)%nat ->
 vL lam2 (kap2K ka) (core0 ka u)=wt u*vL lam2 (kap2K ka) (due ka 0).
Proof.
 intro K. rewrite core_form by exact K. rewrite aged_mass.
 pose proof (due_mass ka (2*u+2) 0 K) as D. replace (2*u+2+0)%nat with (2*u+2)%nat in D by lia.
 rewrite D. unfold wt. ring.
Qed.
Lemma wt_pos u : 0<wt u.
Proof. unfold wt. apply Z.mul_pos_pos;apply Z.pow_pos_nonneg;try lia;unfold muL,lam2;lia. Qed.
Lemma wt_mono u v : (u<=v)%nat -> wt u<=wt v.
Proof.
 intro H. unfold wt. apply Z.mul_le_mono_nonneg.
 - apply Z.pow_nonneg. unfold muL,lam2. lia.
 - apply Z.pow_le_mono_r;[unfold muL,lam2|];lia.
 - apply Z.pow_nonneg. unfold lam2. lia.
 - apply Z.pow_le_mono_r;[unfold lam2|];lia.
Qed.
Lemma seed_pos ka : (6<=ka)%nat -> 0<=vL lam2 (kap2K ka) (due ka 0).
Proof.
 intro K. pose proof (aged_band ka 2 1 K ltac:(lia)) as (_ & _ & V).
 rewrite <-(core_age ka K),core_mass in V by exact K.
 exact (proj1 (Z.mul_nonneg_cancel_l _ _ (wt_pos 0)) V).
Qed.
Lemma old_form ka Q j d : (Q-S j=d)%nat -> old ka Q j=aged ka j (due ka d).
Proof. intros <-. reflexivity. Qed.
Lemma core_tiny_at ka u : (6<=ka)%nat -> rootLimit ka (4*u+24) -> tiny3 ka (core0 ka u).
Proof.
 intros K H. pose proof (seed_pos ka K) as M0.
 pose proof (kap_positive ka ltac:(lia)) as C.
 pose proof (core_tiny ka K (prior_limit ka 24 (4*u+24) K ltac:(lia) H)) as (U00 & _ & _).
 assert (U0:0<=core0 ka u).
 { pose proof (core_mass ka 0 K) as A. pose proof (core_mass ka u K) as B.
   pose proof (Z.mul_le_mono_nonneg_r _ _ _ M0 (wt_mono 0 u ltac:(lia))) as W.
   rewrite <-A,<-B in W. revert W. unfold vL,lam2. lia. }
 assert (V:0<=vL lam2 (kap2K ka) (core0 ka u)).
 { rewrite core_mass by exact K. pose proof (wt_pos u). apply Z.mul_nonneg_nonneg;lia. }
 assert (B:aged ka (2*u+12) (due ka (2*u+2))<=M2K ka).
 { rewrite <-(old_form ka (S (4*u+14)) (2*u+12) (2*u+2) ltac:(lia)).
   apply (old_bound ka (4*u+14) (2*u+12) K ltac:(lia)).
   replace (Nat.max (4*u+14) (2*(2*u+12))) with (4*u+24)%nat by lia. exact H. }
 split;[exact U0|]. split;[exact C|].
 apply (room_tiny lam2 _ _ _ (M2K ka) eq_refl U0 C).
 - unfold M2K. change ((4^Z.of_nat (upperP ka)-(12*Z.of_nat (upperP ka)+16))/4<=4^Z.of_nat (upperP ka)).
   pose proof (Z.pow_nonneg 4 (Z.of_nat (upperP ka)) ltac:(lia)). lia.
 - assert (Y:vL lam2 (kap2K ka) (aged ka (2*u+12) (due ka (2*u+2)))<=vL lam2 (kap2K ka) (M2K ka))
      by (unfold vL,lam2;lia).
   eapply Z.le_trans;[|exact Y]. rewrite core_form in V|-* by exact K.
   replace (2*u+12)%nat with (11+(2*u+1))%nat by lia.
   rewrite (aged_mass ka (11+(2*u+1))),Nat2Z.inj_add,Z.pow_add_r by lia.
   rewrite <-Z.mul_assoc. rewrite <-aged_mass.
   apply Z.mul_le_mono_nonneg_r;[exact V|apply Z.lt_le_incl;reflexivity].
Qed.
Lemma value_band ka v c : (7<=ka)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka 40 ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)) ->
 wt 0<=c<=wt 4 -> lo3K ka<=v<=M3K ka.
Proof.
 intros K S0 H E [C0 C4]. assert (K6:(6<=ka)%nat) by lia.
 pose proof (amount_band ka K S0 (prior_limit ka 24 40 K6 ltac:(lia) H)) as [Lo _].
 pose proof (amount_mass ka K S0 (prior_limit ka 11 40 K6 ltac:(lia) H)) as MA.
 rewrite core_mass in MA by exact K6.
 pose proof (third_range ka _ ltac:(lia) (core_tiny_at ka 4 K6 H)) as [[_ Hi] _].
 pose proof (third_range ka _ ltac:(lia) (core_tiny ka K6 (prior_limit ka 24 40 K6 ltac:(lia) H))) as [_ P0].
 rewrite <-(amount_exact ka K S0 (prior_limit ka 11 40 K6 ltac:(lia) H)),MA in P0.
 pose proof (triple_factor ka (core0 ka 4) ltac:(lia)) as T. cbv zeta in T.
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
Lemma value_class ka v c : (7<=ka<=31)%nat ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)) ->
 (lam2^2 | c) -> (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 v mod mZ (ka+7)=c3h ka.
Proof.
 intros K E [q Q] [z Z0]. unfold c3h,c3K.
 apply (proj2 (class_divides (ka+7) lam3 (kap3K ka) (c3z ka) _ (hres3_K ka (ka+7) ltac:(lia)
   ltac:(pose proof (Hj9 ka ltac:(lia));lia)) multiplier_coprime)).
 unfold mZ. rewrite <-p4_eq. replace (S (ka+7)) with (ka+8)%nat by lia.
 rewrite E,Q.
 assert (L2:lam2^2=1086683238481*p4 16) by reflexivity.
 assert (Q1:p4 39=p4 (31-ka)*p4 (ka+8)) by (rewrite <-quad_plus;f_equal;lia).
 assert (Q2:p4 39=p4 16*p4 23) by (rewrite <-quad_plus;reflexivity).
 rewrite L2. revert Z0. generalize (vL lam2 (kap2K ka) (due ka 0)). intros m Z0.
 exists (factor (upperP ka) lam2*q*1086683238481*p4 (31-ka)*z).
 transitivity (factor (upperP ka) lam2*q*1086683238481*z*p4 39).
 - rewrite Q2.
   replace (15*(factor (upperP ka) lam2*(q*(1086683238481*p4 16)*m)))
     with (factor (upperP ka) lam2*q*1086683238481*p4 16*(15*m)) by ring.
   rewrite Z0. ring.
 - rewrite Q1. ring.
Qed.
Theorem value_tests ka v c : (7<=ka<=31)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka 40 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 vL lam3 (kap3K ka) v=factor (upperP ka) lam2*(c*vL lam2 (kap2K ka) (due ka 0)) ->
 wt 0<=c<=wt 4 -> (lam2^2 | c) ->
 lo3K ka<=v<=M3K ka /\ upper_land (upstairs ka) (Z.to_N v) /\
 merge_test (dP (d3K ka 0 0 0)) (dD0 (d3K ka 0 0 0)) v.
Proof.
 intros K S0 H Hd E C Q.
 pose proof (value_band ka v c ltac:(lia) S0 H E C) as Band.
 pose proof (value_class ka v c K E Q Hd) as Class.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 destruct (upper_tests _ (ka+7) (c3h ka) lam3 (kap3K ka) _ _ _ v H4
   (lvg3_K ka ltac:(lia)) Band Class) as [Land Merge].
 split;[exact Band|]. split;[exact Land|exact Merge].
Qed.
Lemma wt_div u : (lam2^2 | wt u).
Proof.
 unfold wt. exists (muL lam2^Z.of_nat (2*u+1)*lam2^Z.of_nat (2*u)).
 replace (Z.of_nat (2*u+2)) with (Z.of_nat (2*u)+2) by lia.
 rewrite Z.pow_add_r by lia. ring.
Qed.
Lemma amount_value ka u : (7<=ka)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka (4*S (S u)+3) ->
 vL lam3 (kap3K ka) (amountAt ka u)=factor (upperP ka) lam2*(wt u*vL lam2 (kap2K ka) (due ka 0)).
Proof. intros K S0 L. rewrite (call_mass ka u K S0 L),core_mass by lia. reflexivity. Qed.
Lemma mixed_value ka u : (7<=ka)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka (4*S (S (S u))+3) ->
 vL lam3 (kap3K ka) (4*amountAt ka (S u)-3*amountAt ka u)=
 factor (upperP ka) lam2*((4*wt (S u)-3*wt u)*vL lam2 (kap2K ka) (due ka 0)).
Proof.
 intros K S0 L. pose proof (amount_value ka (S u) K S0 L) as A.
 pose proof (amount_value ka u K S0 (prior_limit ka (4*S (S u)+3) (4*S (S (S u))+3) ltac:(lia) ltac:(lia) L)) as B.
 unfold vL in *. lia.
Qed.
End Line.
