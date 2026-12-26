From L3 Require lin3e20_zone lin3e223_place lin3e238_range lin3e257_exit lin3e271_full lin3e27_geo lin3e288_reserve lin3e302_pure lin3e34_tr lin3e38_k2 lin3e39_inst lin3e40_l3 lin3e41_fin lin3e514_deficit lin3e524_pass lin3e525_tick lin3e554_guard lin3e93_sweep lin3ex6u_c_h20_adm lin3ex6u_c_h22_values lin3h15_base lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate lin3h20_admt lin3h22_rises lin3h22_values lin3h24_two lin3x15_pay lin3x17_row.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e93_sweep lin3h15_base.
Import ListNotations.
From L3 Require Import lin3e238_range lin3e554_guard lin3e524_pass lin3e40_l3 lin3e41_fin lin3e39_inst lin3e257_exit lin3e20_zone lin3e514_deficit lin3e223_place lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate lin3e525_tick lin3h22_values lin3h22_rises lin3e288_reserve lin3e271_full lin3h24_two.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K due exitR lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged hold ownOf keep save train_cost.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Lemma mass_sign ka : (7<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka 40 ->
 0<=factor (upperP ka) lam2*vL lam2 (kap2K ka) (due ka 0).
Proof.
 intros K S0 H. assert (K6:(6<=ka)%nat) by lia.
 pose proof (lin3ex6u_c_h20_adm.amount_mass ka K S0 (prior_limit ka 11 40 K6 ltac:(lia) H)) as MA.
 rewrite core_mass in MA by exact K6.
 pose proof (third_range ka _ ltac:(lia) (lin3h20_admt.core_tiny ka K6 (prior_limit ka 24 40 K6 ltac:(lia) H))) as [_ P0].
 rewrite <-(lin3ex6u_c_h20_adm.amount_exact ka K S0 (prior_limit ka 11 40 K6 ltac:(lia) H)),MA in P0.
 pose proof (wt_pos 0) as W0. revert P0.
 generalize (vL lam2 (kap2K ka) (due ka 0)). generalize (factor (upperP ka) lam2). intros f m P0.
 replace (f*(wt 0*m)) with (wt 0*(f*m)) in P0 by ring. exact (proj1 (Z.mul_nonneg_cancel_l _ _ W0) P0).
Qed.
Lemma out_two ka : (7<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka (4*S (S 4)+3) ->
 let x2:=amountAt ka 2 in let x3:=amountAt ka 3 in let x4:=amountAt ka 4 in
 exitR lam3 (kap3K ka) x4 2=4*(4*x4-3*x3)-3*(4*x3-3*x2).
Proof.
 intros K S0 H x2 x3 x4. assert (K6:(6<=ka)%nat) by lia.
 pose proof (lin3ex6u_c_h22_values.amount_value ka 4 K S0 H) as A4.
 pose proof (lin3ex6u_c_h22_values.amount_value ka 3 K S0 (prior_limit ka (4*S (S 3)+3)%nat (4*S (S 4)+3)%nat K6 ltac:(lia) H)) as A3.
 pose proof (lin3ex6u_c_h22_values.amount_value ka 2 K S0 (prior_limit ka (4*S (S 2)+3)%nat (4*S (S 4)+3)%nat K6 ltac:(lia) H)) as A2.
 fold x2 x3 x4 in A2,A3,A4. clearbody x2 x3 x4.
 apply (exit_two_alg lam3 (kap3K ka) x2 x3 x4 (factor (upperP ka) lam2*(wt 2*vL lam2 (kap2K ka) (due ka 0))) lam3_ge).
 - exact A2.
 - rewrite A3,(wt_step 2). ring.
 - rewrite A4,(wt_step 3),(wt_step 2). ring.
Qed.
Theorem three_states ka G : (7<=ka<=ka)%nat -> (lin3x15_pay.anyDate ka 2)%nat -> rootLimit ka 40 ->
 (p4 23 | 15*vL lam2 (kap2K ka) (due ka 0)) ->
 readyGap (d3K ka 0 0 0) ([],G,None,None) ->
 let C:=upstairs ka in let x1:=amountAt ka 1 in let x2:=amountAt ka 2 in let x3:=amountAt ka 3 in
 let b:=4*x2-3*x1 in let c:=4*x3-3*x2 in
 exists z1 z2,
  Rise C x1 [lvOf C ([],G,None,None)] z1 /\ Rise C x2 z1 z2 /\
  Rise C x3 z2 [lvOf C ([x3;c],sixGap C,Some (train_cost C b c),Some (save C G x1 b))] /\
  readyGap (d3K ka 0 0 0) ([x3;c],sixGap C,Some (train_cost C b c),Some (save C G x1 b)).
Proof.
 intros K S0 H Hd G0 C x1 x2 x3 b c. assert (K6:(6<=ka)%nat) by lia. assert (K7:(7<=ka)%nat) by lia.
 assert (H4:(4<=upstairs ka)%nat) by (unfold upstairs,Pnx;lia).
 assert (PL:forall Q, (Q<=40)%nat -> rootLimit ka Q) by (intros Q HQ;exact (prior_limit ka Q 40 K6 HQ H)).
 assert (WR:forall u, (u<=4)%nat -> wt 0<=wt u<=wt 4) by (intros u Hu;split;apply wt_mono;lia).
 destruct (lin3ex6u_c_h22_values.value_tests ka x1 (wt 1) K S0 H Hd (lin3ex6u_c_h22_values.amount_value ka 1 K7 S0 (PL (4*S (S 1)+3)%nat ltac:(lia))) (WR 1%nat ltac:(lia)) (lin3x17_row.occurs_wt 1))
   as (B1 & L1 & _).
 destruct (lin3ex6u_c_h22_values.value_tests ka x2 (wt 2) K S0 H Hd (lin3ex6u_c_h22_values.amount_value ka 2 K7 S0 (PL (4*S (S 2)+3)%nat ltac:(lia))) (WR 2%nat ltac:(lia)) (lin3x17_row.occurs_wt 2))
   as (B2 & L2 & _).
 destruct (lin3ex6u_c_h22_values.value_tests ka x3 (wt 3) K S0 H Hd (lin3ex6u_c_h22_values.amount_value ka 3 K7 S0 (PL (4*S (S 3)+3)%nat ltac:(lia))) (WR 3%nat ltac:(lia)) (lin3x17_row.occurs_wt 3))
   as (B3 & L3 & _).
 destruct (lin3ex6u_c_h22_values.value_tests ka (4*x2-3*x1) _ K S0 H Hd (lin3ex6u_c_h22_values.mixed_value ka 1 K7 S0 (PL (4*S (S (S 1))+3)%nat ltac:(lia))) (mixed_range 1 ltac:(lia)) (lin3x17_row.occurs_mixed 1))
   as (B12 & L12 & M12).
 destruct (lin3ex6u_c_h22_values.value_tests ka (4*x3-3*x2) _ K S0 H Hd (lin3ex6u_c_h22_values.mixed_value ka 2 K7 S0 (PL (4*S (S (S 2))+3)%nat ltac:(lia))) (mixed_range 2 ltac:(lia)) (lin3x17_row.occurs_mixed 2))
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
