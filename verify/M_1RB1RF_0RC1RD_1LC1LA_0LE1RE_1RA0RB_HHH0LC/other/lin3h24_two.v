From L3 Require lin3b1_jump lin3e20_zone lin3e223_place lin3e238_range lin3e257_exit lin3e271_full lin3e27_geo lin3e27_merge lin3e288_reserve lin3e302_pure lin3e34_tr lin3e38_k2 lin3e39_inst lin3e40_l3 lin3e41_fin lin3e41_tow lin3e503_direct lin3e514_deficit lin3e524_pass lin3e525_raw lin3e525_tick lin3e554_guard lin3e93_sweep lin3e9_unit lin3h15_base lin3h15_e504_hist lin3h16_e511_scale lin3h17_e546_cut lin3h17_e546_gate lin3h20_admt lin3h22_rises lin3h22_values lin3m2_ahalf lin3r13_psi lin3t_round.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e27_merge lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3r13_psi.
From Coq Require Import List Arith NArith ZArith Bool.
From L3 Require Import lin3e9_unit lin3b1_jump lin3e93_sweep lin3h15_base lin3e41_tow.
Import ListNotations.
From L3 Require Import lin3e503_direct lin3e238_range lin3e554_guard lin3e524_pass lin3e40_l3 lin3e41_fin lin3e39_inst lin3e257_exit lin3e20_zone lin3e514_deficit lin3e223_place lin3e34_tr lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h16_e511_scale lin3h17_e546_cut lin3h17_e546_gate lin3e525_tick lin3e525_raw lin3h20_admt lin3h22_values lin3h22_rises lin3m2_ahalf lin3e288_reserve lin3e271_full.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Lemma wt_step u : wt (S u)=lam3*wt u.
Proof.
 unfold wt. replace (Z.of_nat (2*S u+1)) with (Z.of_nat (2*u+1)+2) by lia.
 replace (Z.of_nat (2*S u+2)) with (Z.of_nat (2*u+2)+2) by lia.
 rewrite !Z.pow_add_r by lia. rewrite lam3_eq. unfold lamNext. ring.
Qed.
Definition ownOf P x := Z.to_N ((128*4^Z.of_nat P+1)*x+OGc (S P) (KR P) true).
Definition keep P (g:N) x := Z.to_N (Z.of_N g-4-(128*4^Z.of_nat P*x+PEc (S P) (KR P) true-
   psi (FE (2*S P+2) tE) 0)-Z.of_nat (cOv (2*S P+2))).
Lemma save_keep P G a b : save P G a b=keep P (hold P G a) b. Proof. reflexivity. Qed.
Lemma cost_hold P b c : train_cost P b c=hold P (ownOf P b) c. Proof. reflexivity. Qed.
Lemma place_state d r rs G b t : budgeted d r rs -> readyGap d (rs,G,None,b) ->
 Rise (dP d) r (lvOf (dP d) (rs,G,None,b)::t)
   (lvOf (dP d) (newL (dP d) r rs,sixGap (dP d),Some (hold (dP d) G (lastPaid (dP d) r rs)),b)::t) /\
 readyGap d (newL (dP d) r rs,sixGap (dP d),Some (hold (dP d) G (lastPaid (dP d) r rs)),b).
Proof.
 intros B H. pose proof B as [D [U L]].
 split;[exact (RisePlace d r rs G b t B H)|].
 exact (proj2 (var_place (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z r rs G b t H L)).
Qed.
Lemma merge_state d r rs g t : budgeted d r rs -> readyGap d (rs,sixGap (dP d),Some g,None) ->
 merge_test (dP d) (dD0 d) (lastPaid (dP d) r rs) ->
 Rise (dP d) r (lvOf (dP d) (rs,sixGap (dP d),Some g,None)::t)
   (lvOf (dP d) (removelast (newL (dP d) r rs),ownOf (dP d) (lastPaid (dP d) r rs),None,
      Some (keep (dP d) g (lastPaid (dP d) r rs)))::t) /\
 readyGap d (removelast (newL (dP d) r rs),ownOf (dP d) (lastPaid (dP d) r rs),None,
      Some (keep (dP d) g (lastPaid (dP d) r rs))).
Proof.
 intros B H F. pose proof B as [D [U L]].
 split;[exact (RiseMerge d r rs g t B H F)|].
 exact (proj2 (var_merge (dcl d) (dP d) (dh d) (dc d) (dlam d) (dkap d)
    (dlo d) (dM d) (dent d) (dk0 d) (dD0 d) D U 0%Z r rs g t H L F)).
Qed.
Lemma exit_two_alg l k x2 x3 x4 W : 2<=l -> vL l k x2=W -> vL l k x3=l*W -> vL l k x4=l*l*W ->
 exitR l k x4 2=4*(4*x4-3*x3)-3*(4*x3-3*x2).
Proof.
 intros G A2 A3 A4. unfold exitR. rewrite A4. unfold vL in A2,A3,A4.
 change (Z.of_nat 2) with 2. rewrite !Z.pow_2_r.
 replace (muL l*muL l*(l*l*W)) with (muL l*muL l*W*(l*l)) by ring.
 rewrite Z.div_mul by nia. symmetry. apply Z.div_unique_exact;[lia|]. unfold muL.
 replace ((l-1)*(4*(4*x4-3*x3)-3*(4*x3-3*x2))) with (16*((l-1)*x4)-24*((l-1)*x3)+9*((l-1)*x2)) by ring.
 assert (E4:(l-1)*x4=l*l*W-k) by (rewrite <-A4;ring).
 assert (E3:(l-1)*x3=l*W-k) by (rewrite <-A3;ring).
 assert (E2:(l-1)*x2=W-k) by (rewrite <-A2;ring).
 rewrite E4,E3,E2. ring.
Qed.
Lemma place_first d r G t : budgeted d r [] -> readyGap d ([],G,None,None) ->
 Rise (dP d) r (lvOf (dP d) ([],G,None,None)::t) (lvOf (dP d) ([r],sixGap (dP d),Some (hold (dP d) G r),None)::t) /\
 readyGap d ([r],sixGap (dP d),Some (hold (dP d) G r),None).
Proof.
 intros B H. destruct (place_state d r [] G None t B H) as (R1 & G1).
 unfold lastPaid in R1,G1. rewrite newL_none in R1,G1. exact (conj R1 G1).
Qed.
Lemma merge_second d r a g t : budgeted d r [a] -> readyGap d ([a],sixGap (dP d),Some g,None) ->
 merge_test (dP d) (dD0 d) (4*r-3*a) ->
 Rise (dP d) r (lvOf (dP d) ([a],sixGap (dP d),Some g,None)::t)
   (lvOf (dP d) ([r],ownOf (dP d) (4*r-3*a),None,Some (keep (dP d) g (4*r-3*a)))::t) /\
 readyGap d ([r],ownOf (dP d) (4*r-3*a),None,Some (keep (dP d) g (4*r-3*a))).
Proof.
 intros B H F.
 assert (F2:merge_test (dP d) (dD0 d) (lastPaid (dP d) r [a])) by (unfold lastPaid;rewrite newL_one;exact F).
 destruct (merge_state d r [a] g t B H F2) as (R2 & G2).
 unfold lastPaid in R2,G2. rewrite newL_one in R2,G2. exact (conj R2 G2).
Qed.
Lemma place_third d r a own gf t : budgeted d r [a] -> readyGap d ([a],own,None,Some gf) ->
 Rise (dP d) r (lvOf (dP d) ([a],own,None,Some gf)::t)
   (lvOf (dP d) ([r;4*r-3*a],sixGap (dP d),Some (hold (dP d) own (4*r-3*a)),Some gf)::t) /\
 readyGap d ([r;4*r-3*a],sixGap (dP d),Some (hold (dP d) own (4*r-3*a)),Some gf).
Proof.
 intros B H. destruct (place_state d r [a] own (Some gf) t B H) as (R1 & G1).
 unfold lastPaid in R1,G1. rewrite newL_one in R1,G1. exact (conj R1 G1).
Qed.
Local Opaque kap2K due exitR lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged hold ownOf keep save train_cost.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Lemma mass_sign ka : (7<=ka)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka 40 ->
 0<=factor (upperP ka) lam2*vL lam2 (kap2K ka) (due ka 0).
Proof.
 intros K S0 H. assert (K6:(6<=ka)%nat) by lia.
 pose proof (amount_mass ka K S0 (prior_limit ka 11 40 K6 ltac:(lia) H)) as MA.
 rewrite core_mass in MA by exact K6.
 pose proof (third_range ka _ ltac:(lia) (core_tiny ka K6 (prior_limit ka 24 40 K6 ltac:(lia) H))) as [_ P0].
 rewrite <-(amount_exact ka K S0 (prior_limit ka 11 40 K6 ltac:(lia) H)),MA in P0.
 pose proof (wt_pos 0) as W0. revert P0.
 generalize (vL lam2 (kap2K ka) (due ka 0)). generalize (factor (upperP ka) lam2). intros f m P0.
 replace (f*(wt 0*m)) with (wt 0*(f*m)) in P0 by ring. exact (proj1 (Z.mul_nonneg_cancel_l _ _ W0) P0).
Qed.
Lemma out_two ka : (7<=ka)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka (4*S (S 4)+3) ->
 let x2:=amountAt ka 2 in let x3:=amountAt ka 3 in let x4:=amountAt ka 4 in
 exitR lam3 (kap3K ka) x4 2=4*(4*x4-3*x3)-3*(4*x3-3*x2).
Proof.
 intros K S0 H x2 x3 x4. assert (K6:(6<=ka)%nat) by lia.
 pose proof (amount_value ka 4 K S0 H) as A4.
 pose proof (amount_value ka 3 K S0 (prior_limit ka (4*S (S 3)+3)%nat (4*S (S 4)+3)%nat K6 ltac:(lia) H)) as A3.
 pose proof (amount_value ka 2 K S0 (prior_limit ka (4*S (S 2)+3)%nat (4*S (S 4)+3)%nat K6 ltac:(lia) H)) as A2.
 fold x2 x3 x4 in A2,A3,A4. clearbody x2 x3 x4.
 apply (exit_two_alg lam3 (kap3K ka) x2 x3 x4 (factor (upperP ka) lam2*(wt 2*vL lam2 (kap2K ka) (due ka 0))) lam3_ge).
 - exact A2.
 - rewrite A3,(wt_step 2). ring.
 - rewrite A4,(wt_step 3),(wt_step 2). ring.
Qed.
Theorem three_states ka G : (7<=ka<=31)%nat -> (ka+7<=spanT 2)%nat -> rootLimit ka 40 ->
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
 destruct (value_tests ka x1 (wt 1) K S0 H Hd (amount_value ka 1 K7 S0 (PL (4*S (S 1)+3)%nat ltac:(lia))) (WR 1%nat ltac:(lia)) (wt_div 1))
   as (B1 & L1 & _).
 destruct (value_tests ka x2 (wt 2) K S0 H Hd (amount_value ka 2 K7 S0 (PL (4*S (S 2)+3)%nat ltac:(lia))) (WR 2%nat ltac:(lia)) (wt_div 2))
   as (B2 & L2 & _).
 destruct (value_tests ka x3 (wt 3) K S0 H Hd (amount_value ka 3 K7 S0 (PL (4*S (S 3)+3)%nat ltac:(lia))) (WR 3%nat ltac:(lia)) (wt_div 3))
   as (B3 & L3 & _).
 destruct (value_tests ka (4*x2-3*x1) _ K S0 H Hd (mixed_value ka 1 K7 S0 (PL (4*S (S (S 1))+3)%nat ltac:(lia))) (mixed_range 1 ltac:(lia)) (mixed_div 1))
   as (B12 & L12 & M12).
 destruct (value_tests ka (4*x3-3*x2) _ K S0 H Hd (mixed_value ka 2 K7 S0 (PL (4*S (S (S 2))+3)%nat ltac:(lia))) (mixed_range 2 ltac:(lia)) (mixed_div 2))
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
