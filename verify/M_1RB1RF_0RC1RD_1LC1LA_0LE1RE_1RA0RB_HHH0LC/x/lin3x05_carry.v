From L3 Require lin3e20_zone lin3e223_place lin3e229_hit lin3e230_cost lin3e255_tick lin3e257_div lin3e257_forget lin3e257_measured lin3e258_forecast lin3e259_index lin3e271_full lin3e273_merge lin3e27_geo lin3e288_class lin3e288_reserve lin3e38_fin lin3e38_k2 lin3e38_sz lin3e39_link lin3e41_tow lin3e42_fast lin3e437_six lin3e504_hist lin3e504_update lin3e505_pay lin3e507_bill lin3e507_seq lin3e516_origin lin3e525_tick lin3e530_ledger lin3e534_land lin3e546_order lin3e548_cut lin3e549_bounds lin3e549_error lin3e549_fee lin3e549_field lin3e549_four lin3e549_gate lin3e549_second lin3e551_gap lin3e553_scan lin3e554_source lin3e556_head lin3e557_band lin3e557_fields lin3e570_row lin3e572_frame lin3e578_head lin3e582_route lin3e595_gate lin3e595_mass lin3e668_law lin3e669_origin lin3e717_cap lin3e720_land lin3e720_law lin3e724_origin lin3e93_sweep lin3f27_link lin3x05_slot.
From Coq Require Import Arith List ZArith NArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3e20_zone lin3e38_sz lin3e41_tow lin3e223_place lin3e257_measured lin3e504_hist lin3e525_tick lin3e669_origin lin3e93_sweep.
Import ListNotations.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque lin3e671_law.rootDate lin3e573_order.valueAt lin3e659_bound.wideMarker.
From L3 Require Import lin3e27_geo lin3e259_index lin3e548_cut lin3e504_update lin3e93_sweep.
Local Open Scope nat_scope.
Local Opaque lam2.
From L3 Require Import lin3e720_land lin3e724_origin lin3e668_law lin3e257_forget lin3e505_pay lin3e548_cut lin3e288_reserve lin3e504_hist lin3e259_index lin3e549_error lin3e549_fee lin3e549_gate lin3e549_second lin3e549_bounds lin3e595_gate lin3e595_mass lin3e557_band lin3e557_fields lin3e507_seq lin3e582_route lin3e229_hit lin3e258_forecast lin3e570_row lin3e551_gap lin3e556_head lin3e720_law lin3e93_sweep lin3e255_tick lin3e534_land lin3e549_four lin3e553_scan lin3e578_head lin3e516_origin lin3e507_bill lin3e39_link lin3e271_full lin3e546_order lin3e38_k2 lin3e42_fast lin3e717_cap lin3x05_slot.
Local Open Scope nat_scope.
Local Transparent lam2.
From L3 Require Import lin3e38_fin lin3e530_ledger lin3e437_six lin3e554_source lin3e230_cost lin3e288_class.
From Coq Require Import Bool.
Lemma call_date C : 12<=C -> C mod 4=3 -> C=callDate (S (finalCall C)).
Proof.
 intros L M. unfold callDate,finalCall. pose proof (Nat.div_mod (C-12) 4 ltac:(lia)).
 pose proof (Nat.div_mod C 4 ltac:(lia)). pose proof (Nat.mod_upper_bound (C-12) 4 ltac:(lia)). lia.
Qed.
Lemma pay_floor k C m : 7<=k -> m<=C -> 2<=C -> (0<=exitPay k C m)%Z.
Proof.
 intros K M L. rewrite <-(mark_out k _ _ ltac:(lia)),<-(bottom_price k _ _ ltac:(lia)). apply floor_root;lia.
Qed.
Local Opaque L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token L3.lin3e257_exit.exitR.
Lemma over_ready k u G :
 7<=k -> firstOver k (callDate u) -> rich (upperP k) G -> cycleReady (lowD k 3) (core0 k u) G.
Proof.
 intros K F T. pose proof (proj1 F (callDate u-1) ltac:(unfold callDate;lia)) as L.
 split;[apply root_ok;lia|]. split;[exact (regA_PL k 1 ltac:(lia))|].
 split;[apply (priced_cycle k u (callDate u-1) ltac:(lia));[unfold callDate;lia|exact L]|].
 rewrite <-core0_next. split;[|exact T].
 destruct (markers_four (S (S u))) as (I & J & M & N).
 destruct (cycle_payments lam2 (kap2K k) (due k 0) ltac:(unfold lam2;lia) (4*S u+3) (2*S u+1) ltac:(lia)) as (A & B & C & D & _).
 unfold payable4. cbv zeta.
 change (0<=reG lam2 (kap2K k) (core0 k (S u)) /\ 0<=rbG lam2 (kap2K k) (core0 k (S u))<=M2K k /\
    0<=rcG lam2 (kap2K k) (core0 k (S u)) /\ 0<=rdG lam2 (kap2K k) (core0 k (S u)))%Z.
 unfold core0. rewrite <-A,<-B,<-C,<-D. set (R:=callDate u-1) in *.
 assert (ER:R=4*S (S u)+2) by (unfold R,callDate;lia).
 replace (S (4*S u+3)) with (4*S (S u)) by lia.
 split;[exact (proj1 (dated_bounds k (4*S (S u)) R (S (2*S u+1)) ltac:(lia) ltac:(lia) L ltac:(lia)))|].
 replace (S (4*S (S u))) with (4*S (S u)+1) by lia.
 split;[exact (dated_bounds k (4*S (S u)+1) R (S (S (2*S u+1))) ltac:(lia) ltac:(lia) L ltac:(lia))|].
 replace (S (4*S (S u)+1)) with (4*S (S u)+2) by lia.
 split;[exact (proj1 (dated_bounds k (4*S (S u)+2) R (S (S (2*S u+1))) ltac:(lia) ltac:(lia) L ltac:(lia)))|].
 unfold passAt. rewrite starting_at by lia.
 change (0<=exitPay k (S (4*S (S u)+2)) (S (S (S (2*S u+1)))))%Z. apply pay_floor;lia.
Qed.
Local Transparent L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token L3.lin3e257_exit.exitR.
Local Opaque lin3e257_budget.localNext lin3e257_gate.scaleR lin3e504_hist.due normalGap lin3e257_gate.outR thirdGap lin3e257_div.bill fee save lowD hold.
Theorem over_amount k u :
 let P:=upperP k in let d:=rootAge u in
 7<=k -> firstOver k (callDate u) ->
 further P (exitPay k (callDate u) (S (S d))) (fee k d) (merged k u)=lin3e570_row.rowIn (secondD k) (initialUpper k) u.
Proof.
 intros P d K F. set (G:=Z.to_N (normalGap k u)).
 assert (U:4*u+7<callDate u) by (unfold callDate;lia).
 pose proof (return_price k (callDate u) u K F U) as Rt.
 assert (N0:(0<=normalGap k u)%Z).
 { destruct Rt as ((A & _) & _). pose proof (lin3f27_link.p4_nonneg (Pnx (upperP k))). lia. }
 assert (Rich:rich (upperP k) G).
 { pose proof Rt as ((Lo & _) & _). unfold rich,G. rewrite Z2N.id by exact N0. refine (Z.le_trans _ _ _ _ Lo).
   unfold Pnx. rewrite !p4_eq. replace (Z.of_nat (4*upperP k+8))%Z with (Z.of_nat (upperP k)+Z.of_nat (upperP k)+(Z.of_nat (upperP k)+Z.of_nat (upperP k)+8))%Z by lia.
   rewrite !Z.pow_add_r by lia. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia) ltac:(lia)).
   change (4^8)%Z with 65536%Z. nia. }
 pose proof (forecast_mass (lowD k 3) (due k 0) (4*u+3) (2*u+1) G ltac:(lia) (over_ready k u G K F Rich)) as B.
 rewrite as_upper,root_mass in B. unfold secondMass in B.
 replace (Z.of_N G) with (normalGap k u) in B by (unfold G;rewrite Z2N.id by exact N0;reflexivity).
 rewrite Z.sub_diag,Z.mul_0_r,Z.add_0_r in B.
 rewrite <-root_forecast in B by lia.
 transitivity (rootSend k u G).
 - pose proof (request_fields k u ltac:(lia)) as Q. cbv zeta in Q. fold P d G in Q.
   assert (E:lin3e258_forecast.emit (lowD k 3) (due k (callDate u),expected k u)=rootSend k u G).
   { set (v0:=(markerAt 2 (launch u),G,@None N,@None N)).
     assert (R3:atR (lowD k 3) 3 (due k (launch u),v0)=(due k (callDate u),expected k u)).
     { rewrite (surjective_pairing (atR (lowD k 3) 3 (due k (launch u),v0))). f_equal.
       replace (callDate u) with (S (S (S (launch u)))) by (unfold callDate,launch;lia).
       rewrite !due_step by lia. reflexivity. }
     rewrite <-R3. reflexivity. }
   rewrite <-E,Q. unfold further,merged,exitPay,emit. fold d P. change (dP (lowD k 3)) with P. reflexivity.
 - rewrite (lin3e572_frame.input_second k).
   pose proof (recover_price _ _ _ (regular_mass k u ltac:(lia))) as R1. pose proof (recover_price _ _ _ B) as R2.
   exact (eq_trans (eq_sym R2) R1).
Qed.
Local Transparent lin3e257_budget.localNext lin3e257_gate.scaleR lin3e504_hist.due normalGap lin3e257_gate.outR thirdGap lin3e257_div.bill fee save lowD hold.
Theorem over_route k u :
 let P:=upperP k in let d:=rootAge u in let x:=exitPay k (callDate u) (S (S d)) in
 7<=k -> firstOver k (callDate u) -> (x<=4*4^Z.of_nat P)%Z -> route P x (fee k d).
Proof.
 intros P d x K F X. set (h:=paymentWidth k d). set (y:=exitPay k).
 assert (EC:callDate u=2*d+3) by (unfold callDate,d,rootAge;lia).
 pose proof (proj1 F (2*d+2) ltac:(lia)) as L.
 assert (B:forall q m,(q<=2*d+2)%nat -> m=markerAt 2 q -> (0<=y q m<=M2K k)%Z).
 { intros q m Q M. exact (actual_range k q m (2*d+2) ltac:(lia) Q L M). }
 pose proof (B (2*d+1) (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)) as B1.
 pose proof (B (2*d+2) (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as C1.
 assert (O:(y (2*d+1)%nat (S d)<=x)%Z).
 { unfold x,y. rewrite EC,<-!mark_out by lia. unfold mark. rewrite !written_value by lia.
   eapply Z.le_trans;[apply later_index;[lia|lia]|].
   eapply Z.le_trans;[apply later_index;[lia|lia]|].
   replace (S (S (S (2*d+1)))) with (S (2*d+3)) by lia. apply older_index;lia. }
 pose proof (max_width _ (root_ok k 0 0 0 ltac:(lia))) as M. change (4*M2K k<=4^Z.of_nat P)%Z in M.
 pose proof (proj1 (regA_PL k 1 ltac:(lia))) as Reg. change (RegSz P) in Reg.
 assert (E:hitValue P x (Z.of_N (fee k d))=hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x).
 { change (hitValue (dP (lowD k 3)) x (Z.of_N (train_cost (dP (lowD k 3)) (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d))))=
     hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x).
   rewrite (train_price (lowD k 3) _ _ (root_ok k (k+5) (k+6) 3 ltac:(lia)) (proj1 B1) (proj1 C1)).
   exact (hit_closed P _ _ x Reg). }
 assert (Band:(0<=hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x)%Z /\
   (2*hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x<=5*4^Z.of_nat (2*S P+2))%Z).
 { pose proof (A_big _ Reg). pose proof (n_A _ Reg).
   replace (Z.of_nat (2*S P+2)) with (Z.of_nat P+Z.of_nat P+4)%Z by lia.
   rewrite !Z.pow_add_r by lia. change (4^4)%Z with 256%Z. unfold hitY.
   revert B1 C1 O M X. generalize (y (2*d+1)%nat (S d)),(y (2*d+2)%nat (S d)). intros b c B1 C1 O M X.
   set (A:=(4^Z.of_nat P)%Z) in *.
   pose proof (Z.mul_le_mono_nonneg_l _ _ A ltac:(lia) X).
   assert (0<=A*(x-b))%Z by (apply Z.mul_nonneg_nonneg;lia).
   assert (0<=A*b)%Z by (apply Z.mul_nonneg_nonneg;lia).
   assert (A*1000000<=A*A)%Z by (apply Z.mul_le_mono_nonneg_l;lia).
   replace (A*(32+128*(x-b)))%Z with (32*A+128*(A*(x-b)))%Z by ring.
   assert (A*(x-b)=A*x-A*b)%Z by ring. replace (A*(4*A))%Z with (4*(A*A))%Z in * by ring. split;lia. }
 change P with (dP (root k h h 3)). apply old_route.
 destruct (regular_payment k d K) as (Lw & H).
 assert (Eh:hitY P (y (2*d+1)%nat (S d)) (y (2*d+2)%nat (S d)) x=realHit k d x).
 { unfold realHit. replace (2*d+1)%nat with (S d+d)%nat by lia. replace (2*d+2)%nat with (S d+S d)%nat by lia.
   unfold y. rewrite !rise_mark by lia. reflexivity. }
 change (0<=hitValue P x (Z.of_N (fee k d)) /\ 2*hitValue P x (Z.of_N (fee k d))<=5*4^Z.of_nat (2*S P+2) /\
   lin3e273_merge.gate (2*S P+2) (dkc (root k h h 3)) (djc (root k h h 3)) (dkk (root k h h 3)) (Z.to_N (hitValue P x (Z.of_N (fee k d))) mod 4^N.of_nat (S (djc (root k h h 3))))=true)%Z.
 rewrite E. split;[exact (proj1 Band)|]. split;[exact (proj2 Band)|]. rewrite Eh in Band |- *.
 unfold lin3e273_merge.gate. apply orb_true_iff. left.
 exact (eq_trans (charge_window k d h h 3 x ltac:(lia) Lw (proj1 Band)) H).
Qed.
Theorem over_third k u :
 7<=k -> firstOver k (callDate u) -> (0<=thirdGap (upperP k) (merged k u))%Z.
Proof.
 intros K F. set (d:=rootAge u). assert (U:4*u+7<callDate u) by (unfold callDate;lia).
 pose proof (return_price k (callDate u) u K F U) as Rt.
 pose proof (proj1 F (2*d+2) ltac:(unfold callDate,d,rootAge;lia)) as L.
 assert (B:forall q m,(q<=2*d+2)%nat -> m=markerAt 2 q -> (0<=exitPay k q m<=M2K k)%Z).
 { intros q m Q M. exact (actual_range k q m (2*d+2) ltac:(lia) Q L M). }
 pose proof (B (2*d) d ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 1);lia)) as A0.
 pose proof (B (2*d+1) (S d) ltac:(lia) ltac:(unfold markerAt;cbn [Nat.sub Nat.add];apply (Nat.div_unique _ _ _ 0);lia)) as B0.
 pose proof (max_width _ (root_ok k 0 0 0 ltac:(lia))) as M. change (4*M2K k<=4^Z.of_nat (upperP k))%Z in M.
 unfold merged. cbv zeta. fold d. apply rich_gap;[exact (regA_PL k 1 ltac:(lia))| |exact (proj1 A0)|lia].
 pose proof Rt as ((Lo & _) & _). pose proof (lin3f27_link.p4_nonneg (Pnx (upperP k))).
 unfold rich. rewrite Z2N.id by lia. refine (Z.le_trans _ _ _ _ Lo).
 unfold Pnx. rewrite !p4_eq. replace (Z.of_nat (4*upperP k+8))%Z with (Z.of_nat (upperP k)+Z.of_nat (upperP k)+(Z.of_nat (upperP k)+Z.of_nat (upperP k)+8))%Z by lia.
 rewrite !Z.pow_add_r by lia. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (upperP k)) ltac:(lia) ltac:(lia)).
 change (4^8)%Z with 65536%Z. nia.
Qed.
Lemma lam_low k : (2<=dlam (lowD k 3))%Z.
Proof. change (2<=lam2)%Z. unfold lam2. lia. Qed.
Local Opaque lin3e257_budget.localNext lin3e257_gate.scaleR lin3e504_hist.due lin3e257_gate.outR thirdGap lin3e257_div.bill lin3e257_div.token fee save lowD hold train_cost.
Local Opaque L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token L3.lin3e257_exit.exitR L3.lin3e530_ledger.passAt.
Theorem over_token k u :
 let P:=upperP k in let d:=rootAge u in
 7<=k -> lin3e257_div.token P (exitPay k (callDate u) (S (S d))) (fee k d)=(normalGap k (S u)+2)%Z.
Proof.
 intros P d K. set (G:=Z.to_N (normalGap k u)).
 destruct (lin3e549_field.fields_cycle (lowD k 3) (due k 0) (4*S u+3) (2*S u+1) G (lam_low k) ltac:(lia)) as (_ & T & _).
 set (v0:=(markerAt 2 (launch u),G,@None N,@None N)).
 assert (Z0:lin3e549_field.cycleInput (lowD k 3) (due k 0) (4*S u+3) (2*S u+1) G=(due k (launch u),v0)).
 { unfold lin3e549_field.cycleInput,v0,launch. rewrite (proj1 (markers_four (S (S u)))),<-(starting_at k (4*S (S u)) ltac:(lia)).
   replace (S (4*S u+3)) with (4*S (S u)) by lia. replace (S (2*S u+1)) with (2*S (S u)) by lia. reflexivity. }
 rewrite Z0 in T.
 assert (R3:atR (lowD k 3) 3 (due k (launch u),v0)=(due k (callDate u),expected k u)).
 { rewrite (surjective_pairing (atR (lowD k 3) 3 (due k (launch u),v0))). f_equal.
   replace (callDate u) with (S (S (S (launch u)))) by (unfold callDate,launch;lia).
   rewrite !due_step by lia. reflexivity. }
 rewrite R3 in T. pose proof (request_fields k u ltac:(lia)) as Q. cbv zeta in Q. fold P d G in Q. rewrite Q in T.
 unfold normalGap,core0. rewrite Z.sub_add. exact T.
Qed.
Local Transparent L3.lin3e9_unit.KR L3.lin3e227_upper.tollL L3.lin3r13_psi.psi L3.lin3e27_merge.OGc L3.lin3e27_merge.PEc L3.lin3m2_ahalf.cOv L3.lin3e0_fastphi.LpF L3.lin3e257_div.token L3.lin3e257_exit.exitR L3.lin3e530_ledger.passAt.
Local Transparent lin3e257_budget.localNext lin3e257_gate.scaleR lin3e504_hist.due lin3e257_gate.outR thirdGap lin3e257_div.bill lin3e257_div.token fee save lowD hold train_cost.
Theorem slots_next k C :
 let u:=S (finalCall C) in
 12<=C -> C mod 4=3 -> slots k (S C)=(markerAt 2 (S C),Z.to_N (normalGap k (S u)),None,None).
Proof.
 intros u L M. unfold slots. cbv zeta. rewrite tail_phase by lia.
 replace (S C mod 4) with 0 by (pose proof (Nat.div_mod C 4 ltac:(lia));pose proof (Nat.div_mod (S C) 4 ltac:(lia));pose proof (Nat.mod_upper_bound (S C) 4 ltac:(lia));lia).
 rewrite (final_next C L M). fold u.
 assert (E:launch (S u)=S C).
 { pose proof (call_date C L M) as D. fold u in D. unfold callDate in D. unfold launch. clearbody u. lia. }
 rewrite E. reflexivity.
Qed.
