(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import c1_to_z09_cross e17_to_f74_low e184_to_e227_upper e224_to_e483_uniform e227_to_e335_child e229_to_e302_slope e229_to_e549_four
 e232_to_e493_land e239_to_e506_start e246_to_h10_exit e246_to_i25_sizes e27_to_e38_up e290_to_e549_weight e30_to_e40_chk e343_to_e695_law
 e38_to_e579_speed e39_to_e523_paid e39_to_w08_pow e491_to_e706_join e499_to_e512_hit e503_to_e538_tests e505_to_e537_single e516_to_e715_compare
 e537_to_e575_mod e544_to_h24_row e547_to_h17_limit e554_to_e596_variation e92_to_e509_factor h18_to_h32_touch.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3h20_admt.
Import Znumtheory Zpow_facts lin3e38_k2 lin3k_phi lin3e93_sweep lin3h15_base lin3h17_limit lin3e41_tow lin3e288_reserve lin3e42_fast lin3e255_tick
 lin3e525_tick lin3e549_four lin3e549_weight lin3e549_fee lin3e549_error lin3e549_field lin3e534_land lin3e238_small lin3e238_capacity lin3e238_range
 lin3e238_formula lin3e554_factor lin3e516_digit lin3e522_tests lin3e554_guard lin3e40_l3 lin3e41_fin lin3e39_inst lin3e537_cross lin3e504_age
 lin3e508_dist lin3e530_ledger lin3e257_measured lin3e39_link lin3e38_fin lin3e259_index lin3e20_zone lin3e9_inv lin3e237_amount lin3e514_deficit
 lin3e223_place lin3e525_pass lin3e34_tr lin3e302_pure lin3e27_geo lin3e15_inst lin3h15_e504_hist lin3h15_e504_band lin3h15_e505_pay
 lin3h15_e505_survive lin3h16_e507_seq lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e515_fund lin3h17_e546_order lin3h17_e546_band
 lin3h17_e546_cut lin3h17_e546_gate lin3h17_e549_bounds.
Local Open Scope nat_scope.
Local Opaque kap2K due lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Local Notation starting_at := (@lin3h17_e549_bounds.starting_at LINE_).
Local Notation dated_bounds := (@lin3h17_e549_bounds.dated_bounds LINE_).
Local Notation far_save := (@lin3h17_e515_fund.far_save LINE_).
Local Notation limit_iff := (@lin3h17_e546_gate.limit_iff LINE_).
Local Notation older_index := (@lin3h17_e546_order.older_index LINE_).
Local Notation later_index := (@lin3h17_e546_order.later_index LINE_).
Local Notation aged_band := (@lin3h15_e504_band.aged_band LINE_).
Local Notation written_exit := (@lin3h15_e505_survive.written_exit LINE_).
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
End lin3h20_admt.

Module lin3h22_values.
Import Znumtheory Zpow_facts lin3e38_k2 lin3e93_sweep lin3h15_base lin3e41_tow lin3e288_reserve lin3e503_direct lin3e525_tick lin3e549_weight
 lin3e549_fee lin3e549_error lin3e549_field lin3e238_small lin3e238_capacity lin3e238_range lin3e238_formula lin3e554_factor lin3e516_digit
 lin3e522_tests lin3e40_l3 lin3e41_fin lin3e39_inst lin3e504_age lin3e508_dist lin3e257_measured lin3e38_fin lin3e20_zone lin3e9_inv lin3e514_deficit
 lin3e223_place lin3e302_pure lin3e27_geo lin3h15_e504_hist lin3h15_e504_band lin3h15_e505_pay lin3h15_e505_survive lin3h16_e507_seq
 lin3h16_e511_scale lin3h16_e512_turn lin3h17_e512_turn lin3h17_e546_cut lin3h17_e546_gate lin3e522_exact lin3h20_admt.
Local Open Scope nat_scope.
Local Opaque kap2K due lin3e257_exit.exitR.
Section Line.
Context {LINE_ : Line}.
Local Notation prior_limit := (@lin3h17_e546_cut.prior_limit LINE_).
Local Notation aged_band := (@lin3h15_e504_band.aged_band LINE_).
Local Notation written_exit := (@lin3h15_e505_survive.written_exit LINE_).
Local Notation due_mass := (@lin3h15_e504_hist.due_mass LINE_).
Definition amountAt ka u := further (upperP ka) (exitPay ka (2*(2*S u+2)+3) (S (S (2*S u+2)))) (fee ka (2*S u+2))
 (far ka (2*S u+2) (refund ka (2*u+2))).
Local Open Scope Z_scope.
Local Opaque lam3 kap3K lin3e237_amount.budget3 aged.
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
End Line.
End lin3h22_values.

Module lin3h22_general.
Import lin3e8_arith Znumtheory Zpow_facts lin3e38_k2 lin3e9_unit lin3e93_sweep lin3h15_base lin3e41_tow lin3e503_direct lin3e238_range lin3e554_factor
 lin3e522_tests lin3e40_l3 lin3e41_fin lin3e39_inst lin3e20_zone lin3e514_deficit lin3e223_place lin3e34_tr lin3e302_pure lin3e27_geo
 lin3h15_e504_hist lin3h16_e511_scale lin3h17_e546_cut lin3h17_e546_gate lin3e522_exact lin3e525_tick lin3h20_admt lin3h22_values.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque kap2K due lin3e257_exit.exitR lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged.
Lemma last_in (l:list Z) d : l<>[] -> In (last l d) l.
Proof.
 induction l as [|x l IH];[congruence|]. intros _. destruct l as [|y l];[left;reflexivity|].
 right. exact (IH ltac:(discriminate)).
Qed.
Lemma newL_last P r rs : In (lastPaid P r rs) (newL P r rs).
Proof. unfold lastPaid. apply last_in. unfold newL. destruct (map (gOut (KR P)) rs);discriminate. Qed.
End lin3h22_general.

Module lin3h24_nine.
Import Znumtheory Zpow_facts lin3e41_tow lin3e257_gate lin3e41_fin lin3e39_inst lin3e257_exit lin3e514_deficit lin3e34_tr lin3e525_tick lin3h22_values
 lin3e229_hit lin3e288_reserve lin3e271_full lin3h24_row.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma outR_three ka kc jc kk r n : lin3e257_gate.outR (d3K ka kc jc kk) r n=exitR lam3 (kap3K ka) r n.
Proof. unfold lin3e257_gate.outR. cbn [d3K dlam dkap]. rewrite lam3_T,kap3K_T. reflexivity. Qed.
Local Opaque lin3e38_k2.kap2K lin3h15_e504_hist.due exitR lam3 kap3K lin3e237_amount.budget3 lin3e504_age.aged hold save train_cost hitValue
 lin3e230_cost.thirdGap lin3e257_div.token.
Lemma hit_bounds P b c d : (2<=P)%nat -> 0<=b -> 0<=c -> 4*b<=4^Z.of_nat P -> 4*c<=4^Z.of_nat P -> b<=d -> 4*d<=4^Z.of_nat P ->
 0<=hitY P b c d.
Proof.
 intros P2 B C Bu Cu O Du. pose proof (linear_quad P P2) as Lq.
 unfold hitY. set (q:=4^Z.of_nat P) in *. assert (Q:0<q) by (apply Z.pow_pos_nonneg;lia).
 assert (0<=q*(d-b)) by (apply Z.mul_nonneg_nonneg;lia). lia.
Qed.
Definition rowTwoState ka (tok:nat) : lst :=
 let C:=upstairs ka in
 let x1:=@amountAt true ka 1 in let x2:=@amountAt true ka 2 in let x3:=@amountAt true ka 3 in
 ([x3;4*x3-3*x2],sixGap C,Some (train_cost C (4*x2-3*x1) (4*x3-3*x2)),Some (save C (N.of_nat (tok-2)) x1 (4*x2-3*x1))).
End lin3h24_nine.

Module lin3h30_restart.
Import lin3e8_arith Znumtheory Zpow_facts lin3e223_place lin3e512_turn lin3h15_e504_hist lin3h15_e504_update lin3e41_tow lin3e34_tr lin3e281_clear
 lin3e255_tick lin3e525_tick lin3h15_e505_step lin3h15_e505_pay lin3h16_e512_turn lin3h17_e512_turn lin3h18_touch lin3h24_row lin3h22_values.
Local Open Scope nat_scope.
Local Opaque lin3e227_relay.balanceAt.
Definition rowTwoAfter ka (t:N) : lst :=
 let x3:=@lin3h22_values.amountAt true ka 3 in let x4:=@lin3h22_values.amountAt true ka 4 in
 ([x4; (4*x4-3*x3)%Z], (t-2)%N, None, None).
Lemma newL_two P r a b : newL P r [a;b]=[r;(4*r-3*a)%Z;(4*(4*r-3*a)-3*b)%Z].
Proof. unfold newL. cbn [map trR]. unfold gOut. f_equal. f_equal;[lia|]. f_equal. lia. Qed.
Lemma exit_root ka d Q D' G h ds' ss z :
 let d0:=lin3e255_tick.root ka h h 3 in let r:=@lin3h15_e504_hist.due true ka Q in
 let s:=@frame true ka Q (@lin3h16_e512_turn.lastRow true ka d G) in
 Q=2*d+3 -> D'=S (S d) -> 6<=ka -> carries d0 ds' s ss r ->
 lin3e258_forecast.forecast d0 r (lin3e257_budget.brief s)=callAmount ka d G /\
 lin3e34_tr.lvOf (dP d0) (lin3e281_clear.empty_row d0 r s (lin3e280_gap.coin d0 r s))::z=
 @lin3h15_e505_step.line true ka (S Q) (startRow D' (@lin3h17_e512_turn.refund true ka d)) z.
Proof.
 intros d0 r s -> -> K Ca. unfold s in *. clear s. unfold r in *. clear r.
 rewrite (@lin3h16_e512_turn.last_shape true ka d G) in *. cbn [lin3h15_e505_step.frame] in *.
 set (r:=@lin3h15_e504_hist.due true ka (2*d+3)) in *.
 set (rs:=@lin3h15_e504_class.writes true ka (2*d+3) (S (S d))) in *.
 set (gg:=@lin3h16_e507_seq.fee true ka d) in *. set (gf:=@lin3h16_e512_turn.far true ka d G) in *.
 set (s:=(rs,(6*lin3e0_fastphi.LpF (upperP ka))%N,Some gg,Some gf):lst).
 assert (L:lastPaid (dP d0) r rs=lin3e257_gate.outR d0 r (length rs))
   by (destruct ds';cbn [carries] in Ca;destruct Ca as (_ & ((_ & _ & L) & _) & _);exact L).
 clear Ca.
 assert (Y:lastPaid (upperP ka) r rs=@lin3h15_e505_pay.exitPay true ka (2*d+3) (S (S d)))
   by exact (@lin3h15_e505_pay.last_out true ka (2*d+3) (S (S d)) ltac:(lia) ltac:(lia)).
 split.
 - unfold callAmount. fold gg gf. unfold s. cbn [lin3e257_budget.brief].
   change (further (dP d0) (lin3e257_gate.outR d0 r (length rs)) gg gf=further (upperP ka) (@lin3h15_e505_pay.exitPay true ka (2*d+3) (S (S d))) gg gf).
   rewrite <-L. change (dP d0) with (upperP ka). rewrite Y. reflexivity.
 - change (dP d0) with (upperP ka).
   replace (lin3e281_clear.empty_row d0 r s (lin3e280_gap.coin d0 r s)) with (afterCarry (upperP ka) r rs gg)
     by (unfold s,afterCarry,lin3e281_clear.empty_row,lin3e280_gap.coin;change (lastPaid (upperP ka) r rs) with (lastPaid (dP d0) r rs);rewrite L;reflexivity).
   unfold afterCarry. unfold rs,r.
   rewrite (@lin3h15_e504_update.drop_row true ka (2*d+3) (S (S d)) (upperP ka) ltac:(lia) ltac:(lia)).
   fold rs r. rewrite Y. reflexivity.
Qed.
End lin3h30_restart.
