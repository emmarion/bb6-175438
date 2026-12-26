From L3 Require lin3e137_cnt lin3e221_loop lin3e223_place lin3e227_upper lin3e257_measured lin3e27_geo lin3e309_factors lin3e35_kap lin3e38_lvk lin3e38_lvl lin3e38_sz lin3e547_product lin3e573_order lin3e697_power lin3e83_law lin3e92_crossz lin3e9_unit lin3h05_origin lin3h15_e504_hist lin3h17_e546_cut lin3h17_e546_gate lin3h18_room lin3h68_root lin3h78_wide lin3h92_meter lin3h94_tail lin3h98_mass lin3i04_start lin3i20_start lin3v20_lfour lin3v20_room lin3w08_flag lin3w08_occ lin3w08_root lin3w08_start lin3w08_turn lin3w10_line lin3w10_size lin3w48_c_w11_tests lin3w48_c_x23_rootl lin3w48_c_y01g_fast lin3w48_pow lin3x03_ltwo lin3x03_mid lin3x07_four lin3x07_short lin3x11_root lin3x11_turn lin3x14_line lin3x14_root lin3x14_turn lin3x18_odd lin3x25_turn lin3x28_full lin3x28_turn lin3x29_root lin3x31_line lin3x31_root lin3x32_band lin3x32_one lin3y01g_cap.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e9_unit lin3e27_geo lin3e35_kap lin3e38_sz lin3e38_lvl lin3e83_law lin3e223_place lin3e227_upper lin3e257_measured lin3e309_factors lin3e547_product lin3e573_order lin3e697_power lin3e92_crossz lin3h15_e504_hist lin3h17_e546_gate lin3h17_e546_cut lin3h68_root lin3w48_pow lin3w48_c_w11_tests lin3y01g_cap lin3w48_c_y01g_fast.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Opaque lin3e671_law.rootDate Z.pow pK P0K Yq.
Local Opaque startMass limitMass.
Local Notation dueL := (@lin3h15_e504_hist.due true).
Local Notation APz := lin3e9_unit.AP.
Local Notation valueAt := lin3e573_order.valueAt.
Local Notation level := lin3e221_loop.level.
Local Notation lastTurnL := lin3h92_meter.lastTurnL.
Local Notation measuredL := lin3h92_meter.measuredL.
Definition scaleZ (k:nat) : Z := 23*Z.of_N (lK k)+4.
Lemma scale_ok k : pK k=scaleZ k. Proof. exact (lin3e92_crossz.pK_l k). Qed.
Lemma scale_nn k : 0<=scaleZ k. Proof. unfold scaleZ. pose proof (N2Z.is_nonneg (lK k)). lia. Qed.
Definition meterU (k:nat) (Q c:Z) : fl := mulU (zpU (upN (lam2,0)) (Q+2)) (upN (c*Yq k 17 4,0)).
Definition meterD (k:nat) (Q c:Z) : fl := mulD (zpD (dnN (lam2,0)) (Q+2)) (dnN (c*Yq k 17 4,0)).
Lemma lam2_nn : 0<=lam2. Proof. vm_compute. discriminate. Qed.
Section Meter.
Variables (k q:nat) (Q:Z).
Hypothesis EQ : Z.of_nat q=Q.
Hypothesis Y0 : 0<Yq k 17 4.
Lemma meter_form c : c*measuredL k q=lam2^(Q+2)*(c*Yq k 17 4).
Proof. unfold lin3h92_meter.measuredL. rewrite Nat2Z.inj_add,EQ. change (Z.of_nat 2) with 2. ring. Qed.
Lemma q_nn : 0<=Q+2. Proof. rewrite <-EQ. lia. Qed.
Lemma meterU_ok c : 0<=c -> UB (c*measuredL k q) (meterU k Q c).
Proof.
 intro C. rewrite meter_form. assert (P:0<=c*Yq k 17 4) by (apply Z.mul_nonneg_nonneg;[exact C|exact (Z.lt_le_incl _ _ Y0)]).
 apply mulU_ok;[apply Z.pow_nonneg;exact lam2_nn|exact P|apply zpU_ok;[exact lam2_nn|exact q_nn|apply UB_const;exact lam2_nn]|apply UB_const;exact P].
Qed.
Lemma meterD_ok c : 0<=c -> LB (c*measuredL k q) (meterD k Q c).
Proof.
 intro C. rewrite meter_form. assert (P:0<=c*Yq k 17 4) by (apply Z.mul_nonneg_nonneg;[exact C|exact (Z.lt_le_incl _ _ Y0)]).
 apply mulD_ok;[apply zpD_ok;[exact q_nn|apply LB_const;exact lam2_nn]|apply LB_const;exact P].
Qed.
Lemma meter_pos : 0<measuredL k q.
Proof. unfold lin3h92_meter.measuredL. apply Z.mul_pos_pos;[exact Y0|]. apply Z.pow_pos_nonneg;[vm_compute;reflexivity|apply Nat2Z.is_nonneg]. Qed.
Definition underT (c a:Z) : bool := leZ (meterU k Q c) (mulD (dnN (a,0)) (1,scaleZ k)).
Definition overT (c a:Z) : bool := leZ (mulU (upN (a,0)) (1,scaleZ k)) (meterD k Q c).
Lemma under_ok c a : 0<=c -> 0<=a -> underT c a=true -> c*measuredL k q<=a*2^pK k.
Proof.
 intros C A H. rewrite (scale_ok k). exact (leZ_bounds _ _ _ _ (meterU_ok c C) (mulD_ok _ _ _ _ (LB_const _ A) (LB_two _ (scale_nn k))) H).
Qed.
Lemma over_ok c a : 0<=c -> 0<=a -> overT c a=true -> a*2^pK k<=c*measuredL k q.
Proof.
 intros C A H. rewrite (scale_ok k).
 exact (leZ_bounds _ _ _ _ (mulU_ok _ _ _ _ A (Z.pow_nonneg 2 _ ltac:(discriminate)) (UB_const _ A) (UB_two _ (scale_nn k))) (meterD_ok c C) H).
Qed.
End Meter.
Definition turnT (k:nat) (Q:Z) : bool :=
 (0<?Q) &&& (Q<?scaleZ k) &&& (0<?Yq k 17 4) &&& overT k Q (160*1021*256*1021) 1 &&& underT k Q (160*1021*256*1021) (lam2-1).
Lemma turn_parts k Q : turnT k Q=true -> 0<Q /\ Q<scaleZ k /\ 0<Yq k 17 4 /\ overT k Q (160*1021*256*1021) 1=true /\ underT k Q (160*1021*256*1021) (lam2-1)=true.
Proof.
 intro T. unfold turnT in T. repeat rewrite lazy_and in T. destruct T as (((( A & B) & C) & D) & E).
 apply Z.ltb_lt in A,B,C. repeat split;assumption.
Qed.
Theorem turn_ok k Q : turnT k Q=true -> lastTurnL k=Z.to_nat Q /\ Z.of_nat (lastTurnL k)=Q.
Proof.
 intro T. destruct (turn_parts k Q T) as (Q0 & Qs & Y0 & A & B). assert (EQ:Z.of_nat (Z.to_nat Q)=Q) by (apply Z2Nat.id;lia).
 assert (E:lastTurnL k=Z.to_nat Q);[|rewrite E;split;[reflexivity|exact EQ]].
 apply (over_ok k _ Q EQ Y0) in A;[|discriminate|discriminate]. apply (under_ok k _ Q EQ Y0) in B;[|discriminate|vm_compute;discriminate].
 apply lin3w08_turn.line_band;[exact Y0|rewrite EQ,scale_ok;split;assumption| |].
 - unfold lin3h92_meter.chargeL. revert A. generalize (measuredL k (Z.to_nat Q)) (2^pK k). clear. intros. lia.
 - unfold lin3h92_meter.chargeL. pose proof (Z.pow_pos_nonneg 2 (pK k) eq_refl ltac:(rewrite scale_ok;apply scale_nn)) as P. revert B P.
   generalize (measuredL k (Z.to_nat Q)) (2^pK k) lam2. clear. intros y p l B P. rewrite Z.mul_sub_distr_r in B. lia.
Qed.
Definition firstT (k:nat) (Q:Z) : bool := Z.of_nat (lin3h05_origin.first_dateO true k)<=?Q.
Definition oneT (k:nat) (Q:Z) : bool := firstT k Q &&& overT k Q 15 4.
Definition twoT (k:nat) (Q:Z) : bool := firstT k Q &&& underT k Q 1281 256 &&& overT k Q 3920640 1024.
Definition fourT (k:nat) (Q:Z) : bool := firstT k Q &&& underT k Q (5*256*1021+1) 1 &&& overT k Q (5*1021*256*1021) 1 &&& overT k Q (3840*1021*1021) 4.
Section Bands.
Variables (n:nat) (Q:Z).
Hypothesis K : (7<=level n)%nat.
Hypothesis T : turnT (level n) Q=true.
Lemma band_base : Z.of_nat (lastTurnL (level n))=Q /\ 0<Yq (level n) 17 4 /\ 0<measuredL (level n) (lastTurnL (level n)).
Proof.
 pose proof (proj2 (turn_ok _ _ T)) as E. pose proof (proj1 (proj2 (proj2 (turn_parts _ _ T)))) as Y. split;[exact E|]. split;[exact Y|exact (meter_pos _ _ Y)].
Qed.
Lemma first_ok : firstT (level n) Q=true -> (lin3h05_origin.first_dateO true (level n)<=lastTurnL (level n))%nat.
Proof. intro H. apply Z.leb_le in H. rewrite <-(proj1 band_base) in H. lia. Qed.
Theorem one_ok : oneT (level n) Q=true -> lin3x32_one.oneBand n.
Proof.
 intro H. apply lazy_and in H. destruct H as (F & A). destruct band_base as (E & Y & P).
 apply (lin3x32_band.line_one_band n K (first_ok F) P). exact (over_ok _ _ Q E Y 15 4 ltac:(discriminate) ltac:(discriminate) A).
Qed.
Theorem two_ok : twoT (level n) Q=true -> lin3x03_ltwo.twoBand n.
Proof.
 intro H. unfold twoT in H. repeat rewrite lazy_and in H. destruct H as ((F & A) & B). destruct band_base as (E & Y & P).
 apply (under_ok _ _ Q E Y 1281 256 ltac:(discriminate) ltac:(discriminate)) in A. apply (over_ok _ _ Q E Y 3920640 1024 ltac:(discriminate) ltac:(discriminate)) in B.
 apply (lin3x25_turn.line_two_full n K (first_ok F) P);[|exact B]. revert A P. generalize (measuredL (level n) (lastTurnL (level n))) (2^pK (level n)). clear. intros. lia.
Qed.
Theorem four_ok : fourT (level n) Q=true -> lin3v20_lfour.fourBand n.
Proof.
 intro H. unfold fourT in H. repeat rewrite lazy_and in H. destruct H as (((F & A) & B) & C). destruct band_base as (E & Y & P).
 apply (under_ok _ _ Q E Y (5*256*1021+1) 1 ltac:(discriminate) ltac:(discriminate)) in A.
 apply (over_ok _ _ Q E Y (5*1021*256*1021) 1 ltac:(discriminate) ltac:(discriminate)) in B. apply (over_ok _ _ Q E Y (3840*1021*1021) 4 ltac:(discriminate) ltac:(discriminate)) in C.
 apply (lin3w08_flag.line_four_band n K (first_ok F) P);[| |exact C].
 - revert A P. generalize (measuredL (level n) (lastTurnL (level n))) (2^pK (level n)). clear. intros. lia.
 - revert B. generalize (measuredL (level n) (lastTurnL (level n))) (2^pK (level n)). clear. intros. lia.
Qed.
End Bands.
Definition baseD (k:nat) (a:Z) : fl := mulD (dnN (a,0)) (1,scaleZ k).
Definition baseU (k:nat) (a:Z) : fl := mulU (upN (a,0)) (1,scaleZ k).
Lemma base_form k : base_power k=2^scaleZ k. Proof. unfold base_power. rewrite scale_ok. reflexivity. Qed.
Lemma baseD_ok k a : 0<=a -> LB (a*base_power k) (baseD k a).
Proof. intro A. rewrite base_form. exact (mulD_ok _ _ _ _ (LB_const _ A) (LB_two _ (scale_nn k))). Qed.
Lemma baseU_ok k a : 0<=a -> UB (a*base_power k) (baseU k a).
Proof. intro A. rewrite base_form. exact (mulU_ok _ _ _ _ A (Z.pow_nonneg 2 _ ltac:(discriminate)) (UB_const _ A) (UB_two _ (scale_nn k))). Qed.
Definition pairU (e c:Z) : fl := mulU (zpU (upN (paired,0)) e) (upN (c,0)).
Definition pairD (e c:Z) : fl := mulD (zpD (dnN (paired,0)) e) (dnN (c,0)).
Lemma pairU_ok e c : 0<=e -> 0<=c -> UB (paired^e*c) (pairU e c).
Proof.
 intros E C. exact (mulU_ok _ _ _ _ (Z.pow_nonneg _ _ lin3w08_root.paired_pos) C (zpU_ok _ _ _ lin3w08_root.paired_pos E lin3w08_root.paired_up) (UB_const _ C)).
Qed.
Lemma pairD_ok e c : 0<=e -> 0<=c -> LB (paired^e*c) (pairD e c).
Proof. intros E C. exact (mulD_ok _ _ _ _ (zpD_ok _ _ _ E lin3w08_root.paired_dn) (LB_const _ C)). Qed.
Definition evenT (k:nat) (a:Z) : bool :=
 leZ (pairU a (muL lam2*(Yq k 17 4*lin3i04_start.N1))) (baseD k lin3i04_start.N2) &&&
 leZ (baseU k (lam2*2^37*16336)) (pairD (a+1) (3*(lin3i20_start.cL20*4096*Yq k 20 5))).
Definition oddT (k:nat) (a:Z) : bool :=
 leZ (pairU (a+1) (Yq k 17 4*lin3i04_start.N1)) (baseD k lin3i04_start.N2) &&&
 leZ (baseU k ((32*lam2-29)*16336)) (pairD (a+1) (lam2*(3*(2^105*Yq k 20 5)))).
Definition seedT (k:nat) : bool := (64<=?scaleZ k) &&& (0<?Yq k 17 4) &&& (0<?Yq k 20 5).
Definition rootT (k:nat) (m:Z) (t0:nat) : bool :=
 seedT k &&& (0<=?m) &&& match t0 with O => evenT k (2*m+5) | 1%nat => oddT k (2*m+5) | 2%nat => evenT k (2*m+6) | 3%nat => oddT k (2*m+6) | _ => false end.
Lemma seed_ok k : seedT k=true -> 64<=pK k /\ 0<Yq k 17 4 /\ 0<Yq k 20 5.
Proof.
 intro H. unfold seedT in H. repeat rewrite lazy_and in H. destruct H as ((A & B) & C). apply Z.leb_le in A. apply Z.ltb_lt in B,C.
 rewrite scale_ok. repeat split;assumption.
Qed.
Lemma n1_nn : 0<=lin3i04_start.N1. Proof. vm_compute. discriminate. Qed.
Lemma n2_nn : 0<=lin3i04_start.N2. Proof. vm_compute. discriminate. Qed.
Lemma c20_nn : 0<=lin3i20_start.cL20*4096. Proof. vm_compute. discriminate. Qed.
Lemma mul2_nn : 0<=muL lam2. Proof. vm_compute. discriminate. Qed.
Lemma lhs_nn : 0<=lam2*2^37*16336 /\ 0<=(32*lam2-29)*16336 /\ 0<=2^105. Proof. repeat split;vm_compute;discriminate. Qed.
Theorem even_ok k (a:nat) A : (7<=k)%nat -> Z.of_nat a=A -> seedT k=true -> evenT k A=true ->
 firstOverL true k (S (S (2*a))) /\ rootFirstL true k (S (S (2*a))).
Proof.
 intros K EA Se T. destruct (seed_ok k Se) as (P64 & Y17 & Y20). apply lazy_and in T. destruct T as (T1 & T2).
 assert (A0:0<=A) by lia. pose proof n1_nn as N1. pose proof c20_nn as C20. pose proof mul2_nn as M2.
 assert (YN:0<=Yq k 17 4*lin3i04_start.N1) by (apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ Y17)|exact N1]).
 assert (ZN:0<=3*(lin3i20_start.cL20*4096*Yq k 20 5)) by (apply Z.mul_nonneg_nonneg;[discriminate|apply Z.mul_nonneg_nonneg;[exact C20|exact (Z.lt_le_incl _ _ Y20)]]).
 pose proof (leZ_bounds _ _ _ _ (pairU_ok A _ A0 (Z.mul_nonneg_nonneg _ _ M2 YN)) (baseD_ok k _ n2_nn) T1) as L.
 pose proof (leZ_bounds _ _ _ _ (baseU_ok k _ (proj1 lhs_nn)) (pairD_ok (A+1) _ ltac:(lia) ZN) T2) as G.
 destruct (lin3w48_c_x23_rootl.line_root_sharp k a K P64 Y17) as (R1 & R2 & _);[| |exact (conj R1 R2)].
 - rewrite (proj2 (paid_pair a)),EA,<-!Z.mul_assoc. exact L.
 - rewrite Nat2Z.inj_succ,EA. change (Z.succ A) with (A+1). change lin3e697_power.paired with paired. revert G.
   generalize (paired^(A+1)) (lin3i20_start.cL20*4096*Yq k 20 5). clear. intros p y G. replace (3*(p*y)) with (p*(3*y)) by ring. exact G.
Qed.
Theorem odd_ok k (a:nat) A : (7<=k)%nat -> Z.of_nat a=A -> seedT k=true -> oddT k A=true ->
 firstOverL true k (S (S (S (2*a)))) /\ rootFirstL true k (S (S (S (2*a)))).
Proof.
 intros K EA Se T. destruct (seed_ok k Se) as (P64 & Y17 & Y20). apply lazy_and in T. destruct T as (T1 & T2).
 assert (A0:0<=A+1) by lia. pose proof n1_nn as N1.
 assert (YN:0<=Yq k 17 4*lin3i04_start.N1) by (apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ Y17)|exact N1]).
 assert (ZN:0<=lam2*(3*(2^105*Yq k 20 5))) by (apply Z.mul_nonneg_nonneg;[exact lam2_nn|apply Z.mul_nonneg_nonneg;[discriminate|apply Z.mul_nonneg_nonneg;[exact (proj2 (proj2 lhs_nn))|exact (Z.lt_le_incl _ _ Y20)]]]).
 pose proof (leZ_bounds _ _ _ _ (pairU_ok (A+1) _ A0 YN) (baseD_ok k _ n2_nn) T1) as L.
 pose proof (leZ_bounds _ _ _ _ (baseU_ok k _ (proj1 (proj2 lhs_nn))) (pairD_ok (A+1) _ A0 ZN) T2) as G.
 assert (E1:Z.of_nat (S a)=A+1) by (rewrite Nat2Z.inj_succ,EA;reflexivity).
 apply (lin3x18_odd.line_root_odd k a K P64 Y17).
 - replace (S (S (2*a))) with (2*S a)%nat by lia. rewrite (proj1 (paid_pair (S a))),E1,<-Z.mul_assoc. exact L.
 - rewrite E1,<-(Z.mul_assoc (paired^(A+1))). exact G.
Qed.
Theorem root_ok k (m:nat) mz t0 : (7<=k)%nat -> Z.of_nat m=mz -> rootT k mz t0=true ->
 (t0<=3)%nat /\ firstOverL true k (lin3x03_mid.cutDate m t0) /\ rootFirstL true k (lin3x03_mid.cutDate m t0).
Proof.
 intros K EM T. unfold rootT in T. apply lazy_and in T. destruct T as (T & R). apply lazy_and in T. destruct T as (Se & _).
 destruct t0 as [|[|[|[|t0]]]];[| | | |discriminate R];(split;[clear;lia|]).
 - replace (lin3x03_mid.cutDate m 0) with (S (S (2*(2*m+5)))) by (unfold lin3x03_mid.cutDate;clear;lia). exact (even_ok k (2*m+5) (2*mz+5) K ltac:(clear - EM;lia) Se R).
 - replace (lin3x03_mid.cutDate m 1) with (S (S (S (2*(2*m+5))))) by (unfold lin3x03_mid.cutDate;clear;lia). exact (odd_ok k (2*m+5) (2*mz+5) K ltac:(clear - EM;lia) Se R).
 - replace (lin3x03_mid.cutDate m 2) with (S (S (2*(2*m+6)))) by (unfold lin3x03_mid.cutDate;clear;lia). exact (even_ok k (2*m+6) (2*mz+6) K ltac:(clear - EM;lia) Se R).
 - replace (lin3x03_mid.cutDate m 3) with (S (S (S (2*(2*m+6))))) by (unfold lin3x03_mid.cutDate;clear;lia). exact (odd_ok k (2*m+6) (2*mz+6) K ltac:(clear - EM;lia) Se R).
Qed.
Definition roomT (k:nat) (C Q:Z) : bool := (C<?Q) &&& (36*C+257+2*Z.of_nat k<=?scaleZ k).
Theorem room_ok n C Cz Q : (9<=level n)%nat -> (level n mod 4=1)%nat -> Z.of_nat C=Cz -> Z.of_nat (lastTurnL (level n))=Q -> roomT (level n) Cz Q=true ->
 (C<lastTurnL (level n))%nat /\ forall q,(q<C)%nat -> lin3h05_origin.roomAtO true n q.
Proof.
 intros K K4 EC EQ T. apply lazy_and in T. destruct T as (A & B). apply Z.ltb_lt in A. apply Z.leb_le in B.
 assert (L:(C<lastTurnL (level n))%nat) by lia. split;[exact L|]. intros q H.
 pose proof (lin3v20_room.line_room n K4 K) as (R1 & _). apply lin3h18_room.exact_roomO;[clear - K;lia| |].
 - rewrite scale_ok. revert B H EC. generalize (scaleZ (level n)) (level n). clear. intros. lia.
 - revert R1 L H. generalize (lastTurnL (level n)) (lin3e137_cnt.kL (S n)). clear. intros. lia.
Qed.
Definition zeroT0 (k:nat) (Q:Z) : bool :=
 (9<=?scaleZ k) &&& (0<=?lin3h98_mass.seedHi k) &&& leZ (mulU (zpU (upN (lam2,0)) Q) (upN (lin3h98_mass.seedHi k,0))) (baseD k ((lam2-1)*8283750*16336)).
Theorem zero_ok k q Q : (7<=k)%nat -> Z.of_nat q=Q -> zeroT0 k Q=true -> valueAt (lowD k 3) (dueL k 0%nat) q 0<=APz (upperP k).
Proof.
 intros K EQ T. unfold zeroT0 in T. repeat rewrite lazy_and in T. destruct T as ((A & B) & C). apply Z.leb_le in A,B.
 apply (lin3x14_root.zero_sharp k q K).
 - rewrite base_form. apply Z.pow_le_mono_r;[reflexivity|exact A].
 - rewrite EQ. assert (Q0:0<=Q) by lia.
   exact (leZ_bounds _ _ _ _ (mulU_ok _ _ _ _ (Z.pow_nonneg _ _ lam2_nn) B (zpU_ok _ _ _ lam2_nn Q0 (UB_const _ lam2_nn)) (UB_const _ B)) (baseD_ok k ((lam2-1)*8283750*16336) ltac:(vm_compute;discriminate)) C).
Qed.
Definition powC (n:nat) : Z := 46*4^(Z.of_nat n+3).
Definition lowC (n:nat) : Z := (powC n-3*(Z.of_nat n+1)-23)/6.
Definition highC (n:nat) : Z := (powC n-3*(Z.of_nat n+1)-19)/6.
Definition lowU (n:nat) (Q e:Z) : Z := (lowC n-8*Q-37-2*e)/2.
Definition highU (n:nat) (Q e:Z) : Z := (highC n-8*Q-37-2*e)/2.
Definition sizeT (e:Z) (n z:nat) (Q E C:Z) : bool :=
 let F:=4^(5+Z.of_nat z) in
 (8*Q+50<=?lowC n) &&& (F<=?lowU n Q e) &&& (highU n Q e<=?2*F) &&& (Q<=?8*F) &&& (2*F+1<=?lowU n Q e+4*(E+1-C)) &&& (E+1-C<=?scaleZ (level n)) &&& (C<?E+1) &&& (10<=?Q).
Lemma count_at n : lowC n<=Z.of_nat (lin3e137_cnt.cntA (S n) true)<=highC n.
Proof.
 pose proof (lin3w10_size.cntO_bounds (S n)) as C. unfold lowC,highC,powC.
 assert (E:Z.of_nat (4^(S n+2))=4^(Z.of_nat n+3)) by (rewrite Nat2Z.inj_pow;f_equal;lia).
 revert C E. generalize (4^(S n+2))%nat (4^(Z.of_nat n+3)) (lin3e137_cnt.cntA (S n) true). clear. intros p P c C E.
 split;[apply Z.lt_succ_r;apply Z.div_lt_upper_bound;lia|apply Z.div_le_lower_bound;lia].
Qed.
Lemma turns_at n h : (2*h+3<=lin3e137_cnt.cntA (S n) true)%nat ->
 (2*lin3h94_tail.turnsLeftO true (S n) h+2*h+1<=lin3e137_cnt.cntA (S n) true<=2*lin3h94_tail.turnsLeftO true (S n) h+2*h+2)%nat.
Proof.
 intro H. unfold lin3h94_tail.turnsLeftO,lin3h94_tail.leftCountO. revert H. generalize (lin3e137_cnt.cntA (S n) true). clear. intros c H.
 destruct (Nat.even c) eqn:E.
 - apply Nat.even_spec in E. destruct E as (a & ->). replace (2*a-2*h-2)%nat with ((a-h-1)*2)%nat by lia. rewrite Nat.div_mul by discriminate. lia.
 - assert (O:Nat.odd c=true) by (rewrite <-Nat.negb_even,E;reflexivity). apply Nat.odd_spec in O. destruct O as (a & ->).
   replace (2*a+1-2*h-1)%nat with ((a-h)*2)%nat by lia. rewrite Nat.div_mul by discriminate. lia.
Qed.
Lemma size_core e n z q x C Q E Cz u : 0<=e<=2 -> Z.of_nat q=Q -> Z.of_nat x=E -> Z.of_nat C=Cz -> sizeT e n z Q E Cz=true ->
 u=lin3h94_tail.turnsLeftO true (S n) (18+Z.to_nat e+4*q)%nat ->
 (4^(5+z)<=u /\ u<=2*4^(5+z) /\ q<=8*4^(5+z) /\ 2*4^(5+z)+1<=u+4*(S x-C) /\ S x-C<=P0K (level n) /\ C<S x /\ 10<=q)%nat.
Proof.
 intros E1 EQ EX EC T Eu. unfold sizeT in T. cbv zeta in T. repeat rewrite lazy_and in T. destruct T as (((((((A & B) & D) & G) & H) & I) & J) & L).
 apply Z.leb_le in A,B,D,G,H,I,L. apply Z.ltb_lt in J. pose proof (count_at n) as Cn.
 pose proof (turns_at n (18+Z.to_nat e+4*q)%nat ltac:(clear - A Cn EQ E1;lia)) as Tu. rewrite <-Eu in Tu.
 assert (P:Z.of_nat (P0K (level n))=scaleZ (level n)) by exact (scale_ok (level n)).
 assert (F:Z.of_nat (4^(5+z))=4^(5+Z.of_nat z)) by (rewrite Nat2Z.inj_pow;f_equal;lia).
 assert (U:lowU n Q e<=Z.of_nat u<=highU n Q e).
 { unfold lowU,highU. revert Tu Cn EQ E1. generalize (lin3e137_cnt.cntA (S n) true) (lowC n) (highC n). clear. intros c l h Tu Cn EQ E1.
   split;[apply Z.lt_succ_r;apply Z.div_lt_upper_bound;lia|apply Z.div_le_lower_bound;lia]. }
 revert B D G H I J L P F U EQ EC EX. generalize (4^(5+z))%nat (4^(5+Z.of_nat z)) (lowU n Q e) (highU n Q e) (P0K (level n)) (scaleZ (level n)). clear. intros. lia.
Qed.
Section Sizes.
Variables (n z C:nat) (Q Cz:Z).
Hypothesis EQ : Z.of_nat (lastTurnL (level n))=Q.
Hypothesis EC : Z.of_nat C=Cz.
Theorem full_ok : sizeT 0 n z Q Q Cz=true -> lin3x31_line.sizesFull n z C.
Proof.
 intro T. pose proof (size_core 0 n z _ _ C Q Q Cz _ ltac:(lia) EQ EQ EC T eq_refl) as S. unfold lin3x31_line.sizesFull. clear - S. tauto.
Qed.
Theorem fours_ok : sizeT 1 n z Q Q Cz=true -> lin3w10_line.sizesFour n z C.
Proof.
 intro T. pose proof (size_core 1 n z _ _ C Q Q Cz _ ltac:(lia) EQ EQ EC T eq_refl) as S. unfold lin3w10_line.sizesFour. clear - S. tauto.
Qed.
Theorem lifts_size_ok : sizeT 2 n z Q (Q+1) Cz=true -> lin3x14_line.sizesLift n z C.
Proof.
 intro T. pose proof (size_core 2 n z _ (S (lastTurnL (level n))) C Q (Q+1) Cz _ ltac:(lia) EQ ltac:(rewrite Nat2Z.inj_succ,EQ;reflexivity) EC T eq_refl) as S. unfold lin3x14_line.sizesLift. clear - S. tauto.
Qed.
End Sizes.
Definition c7 : Z := 777878162699898471765.
Definition c9 : Z := 519162288135264255545.
Definition beforeT (k:nat) (a:Z) : bool := leZ (pairU a (muL lam2*(Yq k 17 4*lin3i04_start.N1))) (baseD k lin3i04_start.N2).
Definition underRT (k:nat) (a c:Z) : bool := leZ (pairU a (c*(Yq k 17 4*lin3i04_start.N1))) (baseD k lin3i04_start.N2).
Definition emptyT (k:nat) (a:Z) : bool :=
 beforeT k a &&& leZ (baseU k (68317413375*2^70+1)) (pairD (a+1) ((2^40-1)*(lin3i20_start.cL20*4096*Yq k 17 4))) &&& underRT k a c7.
Definition leanT (k:nat) (a:Z) : bool :=
 beforeT k a &&& leZ (baseU k ((68317413375*2^70+2^62+1)*8)) (pairD (a+1) (2^38*(lin3i20_start.cL20*4096*Yq k 17 4))) &&& underRT k a c9.
Local Notation contactL := lin3w08_occ.contactL.
Section Even.
Variables (k a:nat) (A:Z).
Hypothesis K : (7<=k)%nat.
Hypothesis EA : Z.of_nat a=A.
Hypothesis Se : seedT k=true.
Lemma nn1 : 0<=Yq k 17 4*lin3i04_start.N1.
Proof. destruct (seed_ok k Se) as (_ & Y & _). apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ Y)|exact n1_nn]. Qed.
Lemma before_ok : beforeT k A=true -> forall Q,(Q<2*S a)%nat -> @lin3h17_e546_gate.rootLimit true k Q.
Proof.
 intros T Q H. destruct (seed_ok k Se) as (P64 & Y17 & _).
 pose proof (leZ_bounds _ _ _ _ (pairU_ok A _ ltac:(lia) (Z.mul_nonneg_nonneg _ _ mul2_nn nn1)) (baseD_ok k _ n2_nn) T) as L.
 assert (Sa:limitL true k (S (2*a))).
 { apply lin3w08_root.line_sharp;[exact K|exact P64|exact Y17|]. rewrite (proj2 (paid_pair a)),EA,<-!Z.mul_assoc. exact L. }
 exact (@prior_limit true k Q (S (2*a)) ltac:(clear - K;lia) ltac:(clear - H;lia) Sa).
Qed.
Lemma under_mass c : 0<=c -> underRT k A c=true -> paired^Z.of_nat a*c*startMassL true k<=limitMass k.
Proof.
 intros C0 T. destruct (seed_ok k Se) as (P64 & Y17 & _).
 pose proof (leZ_bounds _ _ _ _ (pairU_ok A _ ltac:(lia) (Z.mul_nonneg_nonneg _ _ C0 nn1)) (baseD_ok k _ n2_nn) T) as L.
 rewrite (lin3w08_root.line_start k) by (clear - K;lia).
 apply lin3w08_start.sharp_seed;[clear - K;lia|exact P64| |exact Y17|].
 - apply Z.mul_nonneg_nonneg;[apply Z.pow_nonneg;exact lin3w08_root.paired_pos|exact C0].
 - rewrite EA. refine (Z.le_trans _ _ _ (Z.eq_le_incl _ _ _) L). rewrite <-!Z.mul_assoc. reflexivity.
Qed.
Lemma two_ok0 : beforeT k A=true -> limitL true k 2 \/ a=O.
Proof. intro T. destruct (Nat.eq_dec a 0) as [E|N];[right;exact E|left]. apply (before_ok T). clear - N. lia. Qed.
Lemma cy_nn : 0<=lin3i20_start.cL20*4096*Yq k 17 4.
Proof. destruct (seed_ok k Se) as (_ & Y & _). apply Z.mul_nonneg_nonneg;[exact c20_nn|exact (Z.lt_le_incl _ _ Y)]. Qed.
Lemma base_pos : 0<base_power k. Proof. rewrite base_form. apply Z.pow_pos_nonneg;[reflexivity|exact (scale_nn k)]. Qed.
Lemma ap_facts : lin3e9_unit.AP (upperP k)>=7*4^Z.of_nat (upperP k) /\ 8*4^Z.of_nat (upperP k)>=lin3e9_unit.AP (upperP k) /\ 9*4^Z.of_nat (upperP k)<lin3e227_upper.tollL (upperP k).
Proof.
 pose proof (regPL k 1 ltac:(clear - K;lia)) as Rg. change (RegSz (upperP k)) in Rg.
 pose proof (lin3h78_wide.ap_form _ Rg) as Af. pose proof (lin3h78_wide.toll_form _ Rg) as Tf. pose proof (proj1 Rg) as T5.
 pose proof (lin3e38_lvk.p4_lin (upperP k) ltac:(clear - T5;lia)) as Pl. revert Af Tf T5 Pl. generalize (upperP k) (lin3e9_unit.AP (upperP k)) (lin3e227_upper.tollL (upperP k)).
 intros P ap tl. generalize (4^Z.of_nat P). clear. intros. lia.
Qed.
Theorem empty_ok : (0<a)%nat -> emptyT k A=true ->
 (forall Q,(Q<2*S a)%nat -> @lin3h17_e546_gate.rootLimit true k Q) /\ ~ @lin3h17_e546_gate.rootLimit true k (2*S a) /\ lin3h68_root.rootEmptyL true k (2*S a).
Proof.
 intros A0 T. unfold emptyT in T. repeat rewrite lazy_and in T. destruct T as ((B & O) & U). destruct (seed_ok k Se) as (P64 & Y17 & _).
 split;[exact (before_ok B)|]. split.
 - apply lin3w08_occ.sharp_over;[exact K|exact P64|destruct (two_ok0 B) as [L|L];[exact L|clear - A0 L;lia]|].
   pose proof (leZ_bounds _ _ _ _ (baseU_ok k (68317413375*2^70+1) ltac:(vm_compute;discriminate)) (pairD_ok (A+1) _ ltac:(lia) (Z.mul_nonneg_nonneg (2^40-1) _ ltac:(vm_compute;discriminate) cy_nn)) O) as H.
   rewrite (proj1 (paid_pair (S a))). replace (Z.of_nat (S a)) with (A+1) by lia. pose proof base_pos as P.
   revert H P. generalize (base_power k) (paired^(A+1)) (lin3i20_start.cL20*4096*Yq k 17 4). clear. intros w p c H P.
   replace ((2^40-1)*(p*c)) with (p*((2^40-1)*c)) by (generalize (2^40-1);clear;intros;ring). refine (Z.lt_le_trans _ _ _ _ H). clear - P. lia.
 - split;[rewrite Nat.mul_comm;apply Nat.Div0.mod_mul|].
   pose proof (lin3x31_root.under_even k a c7 K ltac:(discriminate) ltac:(vm_compute;discriminate) (under_mass c7 ltac:(discriminate) U)) as X.
   change (root_power k) with (4^Z.of_nat (upperP k)) in X. pose proof (proj1 ap_facts) as Af. change (contactL k (2*S a)<=lin3e9_unit.AP (upperP k)). clear - X Af. lia.
Qed.
Theorem lean_ok : (0<a)%nat -> leanT k A=true ->
 (forall Q,(Q<2*S a)%nat -> @lin3h17_e546_gate.rootLimit true k Q) /\ ~ @lin3h17_e546_gate.rootLimit true k (2*S a) /\
 lin3e9_unit.AP (upperP k)<contactL k (2*S a)<lin3e227_upper.tollL (upperP k) /\ 8*4^Z.of_nat (upperP k)<contactL k (2*S a)<=9*4^Z.of_nat (upperP k).
Proof.
 intros A0 T. unfold leanT in T. repeat rewrite lazy_and in T. destruct T as ((B & O) & U). destruct (seed_ok k Se) as (P64 & Y17 & _).
 assert (Hi:8*root_power k<contactL k (2*S a)).
 { apply lin3x11_root.high_contact;[exact K|exact P64|destruct (two_ok0 B) as [L|L];[exact L|clear - A0 L;lia]|].
   pose proof (leZ_bounds _ _ _ _ (baseU_ok k ((68317413375*2^70+2^62+1)*8) ltac:(vm_compute;discriminate)) (pairD_ok (A+1) _ ltac:(lia) (Z.mul_nonneg_nonneg (2^38) _ ltac:(vm_compute;discriminate) cy_nn)) O) as H.
   rewrite (proj1 (paid_pair (S a))). replace (Z.of_nat (S a)) with (A+1) by lia. pose proof base_pos as P.
   revert H P. generalize (base_power k) (paired^(A+1)) (lin3i20_start.cL20*4096*Yq k 17 4). clear. intros w p c H P.
   replace (2^38*(p*c)) with (p*(2^38*c)) by (generalize (2^38);clear;intros;ring). refine (Z.lt_le_trans _ _ _ _ H). clear - P. lia. }
 pose proof (lin3x29_root.below_even k a c9 K ltac:(discriminate) ltac:(vm_compute;discriminate) (under_mass c9 ltac:(discriminate) U)) as Lo.
 split;[exact (before_ok B)|]. split;[exact (lin3x11_root.over_high k _ K Hi)|]. change (root_power k) with (4^Z.of_nat (upperP k)) in Hi,Lo.
 destruct ap_facts as (_ & F1 & F2). clear - Hi Lo F1 F2. lia.
Qed.
End Even.
Definition shortT (k:nat) (Q:Z) : bool := firstT k Q &&& Nat.eqb (k mod 8) 5 &&& underT k Q (601*1021) 103 &&& overT k Q (20*1021-1) 3.
Definition fullT (k:nat) (Q:Z) : bool := firstT k Q &&& underT k Q (75*1021+1) 11 &&& overT k Q (160*1021) 1.
Definition liftT (k:nat) (Q:Z) : bool := firstT k Q &&& Nat.eqb (k mod 8) 1 &&& underT k Q (9*266864896) 1 &&& overT k Q (160*266864896) 1.
Section Merges.
Variables (n:nat) (Q:Z).
Hypothesis K : (9<=level n)%nat.
Hypothesis T : turnT (level n) Q=true.
Let K7 : (7<=level n)%nat. Proof. clear - K. lia. Qed.
Local Notation y := (measuredL (level n) (lastTurnL (level n))).
Theorem short_ok : shortT (level n) Q=true -> lin3x07_short.twoShort n /\ Nat.even (lin3h94_tail.turnsLeftO true (S n) (S (S (lin3h05_origin.pairsO true (lastTurnL (level n))))))=true.
Proof.
 intro H. unfold shortT in H. repeat rewrite lazy_and in H. destruct H as (((F & M) & A) & B). destruct (band_base n Q T) as (E & Y & P). apply Nat.eqb_eq in M.
 apply (under_ok _ _ Q E Y (601*1021) 103 ltac:(discriminate) ltac:(discriminate)) in A. apply (over_ok _ _ Q E Y (20*1021-1) 3 ltac:(discriminate) ltac:(discriminate)) in B. split.
 - apply (lin3x11_turn.line_two_short n K7 (first_ok n Q K7 T F) P);revert A B P;generalize y (2^pK (level n));clear;intros;lia.
 - pose proof (Nat.div_mod_eq (level n) 8) as D. rewrite M in D.
   rewrite (lin3x07_short.turns_two_even n (2*(level n/8)) ltac:(clear - D;lia) K). apply Nat.even_spec. exists (level n/8)%nat. reflexivity.
Qed.
Theorem fullb_ok : fullT (level n) Q=true -> lin3x28_full.twoFull n.
Proof.
 intro H. unfold fullT in H. repeat rewrite lazy_and in H. destruct H as ((F & A) & B). destruct (band_base n Q T) as (E & Y & P).
 apply (under_ok _ _ Q E Y (75*1021+1) 11 ltac:(discriminate) ltac:(discriminate)) in A. apply (over_ok _ _ Q E Y (160*1021) 1 ltac:(discriminate) ltac:(discriminate)) in B.
 apply (lin3x28_turn.line_two_fullN n K7 (first_ok n Q K7 T F) P);revert A B P;generalize y (2^pK (level n));clear;intros;lia.
Qed.
Theorem lift_ok : liftT (level n) Q=true -> lin3x07_four.fourLift n /\ exists s,(level n=4*s+5)%nat /\ Nat.even s=false.
Proof.
 intro H. unfold liftT in H. repeat rewrite lazy_and in H. destruct H as (((F & M) & A) & B). destruct (band_base n Q T) as (E & Y & P). apply Nat.eqb_eq in M.
 apply (under_ok _ _ Q E Y (9*266864896) 1 ltac:(discriminate) ltac:(discriminate)) in A. apply (over_ok _ _ Q E Y (160*266864896) 1 ltac:(discriminate) ltac:(discriminate)) in B. split.
 - apply (lin3x07_four.lift_of_price n K7 (first_ok n Q K7 T F)).
   apply (lin3x14_turn.line_four_price n K7 (first_ok n Q K7 T F) P);revert A B P;generalize y (2^pK (level n));clear;intros;lia.
 - pose proof (Nat.div_mod_eq (level n) 8) as D. rewrite M in D. exists (2*(level n/8-1)+1)%nat. split;[clear - D K;lia|].
   rewrite <-Nat.negb_odd. replace (Nat.odd (2*(level n/8-1)+1)) with true;[reflexivity|]. symmetry. apply Nat.odd_spec. exists (level n/8-1)%nat. reflexivity.
Qed.
End Merges.
