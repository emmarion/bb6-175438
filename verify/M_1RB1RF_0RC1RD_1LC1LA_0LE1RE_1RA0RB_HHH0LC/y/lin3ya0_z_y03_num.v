(* lin3ya0_z_y03_num: lin3y03_num, NO LEVEL CAP and THE NUMBER WIDTH A PARAMETER (class lin3ya0_width.Width).  Written by work/lin3ya0/gen.py: only the items that depend on them; the rest is imported. *)
From L3 Require lin3e668_law lin3e670_initial lin3e699_pin lin3e787_stop lin3f01_guard lin3i45_band lin3v04_band lin3v08_fold lin3xs6_z_v08_fold lin3v15_empty lin3xs6_z_v15_empty lin3w02_s16gen lin3w13_rootg lin3w14_rootg lin3w15_turn lin3w17_turn lin3w22_mid lin3w23_turn32 lin3w24_rootg lin3w24_turn35 lin3w26_turn44 lin3w27_under lin3w32_low lin3w32_turn68 lin3w41_band lin3w43_contact lin3w48_c_w43_level lin3ya0_z_w48_c_w43_level lin3x05_case.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e35_kap lin3e83_law lin3e309_factors lin3e546_gate lin3e547_product lin3e555_order lin3e671_law lin3e697_power lin3e696_last lin3e695_law lin3e259_index lin3e92_crossz.
From L3 Require Import lin3i04_start lin3e699_guard lin3e547_product lin3i20_start lin3i23_num lin3e695_law.
From L3 Require Import lin3w48_pow lin3ya0_z_w48_pow lin3w48_c_w11_tests lin3ya0_z_w48_c_w11_tests lin3w48_fast lin3ya0_z_w48_fast.
From L3 Require lin3xs6_rel lin3ya0_width.
From L3 Require Import lin3y03_num.
Section WidthS.
Context {wdt:lin3ya0_width.Width}.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque rootDate Z.pow.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow lastTurn.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Local Opaque rootDate Z.pow lastTurn pK P0K Yq.
Local Notation measured := lin3e699_pin.measured.
Lemma leZ_bounds a b f g : UB a f -> LB b g -> leZ f g=true -> a<=b.
Proof. rewrite leZ_eq. exact (leS_bounds a b f g). Qed.
Definition powU2 (k:nat) (a:Z) : fl := mulU (upN (a,0)) (1,scaleT k).
Definition powD2 (k:nat) (a:Z) : fl := mulD (dnN (a,0)) (1,scaleT k).
Lemma powU2_ok k a : 0<=a -> UB (a*2^pK k) (powU2 k a).
Proof. intro A. rewrite (scale_ok k). exact (mulU_ok _ _ _ _ A (Z.pow_nonneg 2 _ ltac:(discriminate)) (UB_const _ A) (UB_two _ (scale_nn k))). Qed.
Lemma powD2_ok k a : 0<=a -> LB (a*2^pK k) (powD2 k a).
Proof. intro A. rewrite (scale_ok k). exact (mulD_ok _ _ _ _ (LB_const _ A) (LB_two _ (scale_nn k))). Qed.
Definition leT (k:nat) (Q c a:Z) : bool := leZ (mulU (zpU (upN (lam2,0)) (Q+2)) (upN (c*Yq k 20 5,0))) (powD2 k a).
Definition geT (k:nat) (Q c a:Z) : bool := leZ (powU2 k a) (mulD (zpD (dnN (lam2,0)) (Q+2)) (dnN (c*Yq k 20 5,0))).
Definition ltT (k:nat) (Q c a:Z) : bool := leT k Q (1048576*c+1) (1048576*a).
Definition gtT (k:nat) (Q c a:Z) : bool := geT k Q (1048576*c) (1048576*a+1).
Section Turn.
Variables (k:nat) (Q:Z).
Hypothesis K : (7<=k)%nat.
Hypothesis Q1 : 1<=Q.
Local Notation q := (Z.to_nat Q).
Local Notation y := (measured k q).
Lemma y_pos : 0<Yq k 20 5. Proof. exact (lin3w13_rootg.yq_pos k K). Qed.
Lemma q_val : Z.of_nat q=Q. Proof. apply Z2Nat.id. clear - Q1. lia. Qed.
Lemma meter_form c : c*y=lam2^(Q+2)*(c*Yq k 20 5).
Proof. unfold lin3e699_pin.measured. rewrite Nat2Z.inj_add,q_val. change (Z.of_nat 2) with 2. ring. Qed.
Lemma cy_nn c : 0<=c -> 0<=c*Yq k 20 5.
Proof. intro C. exact (Z.mul_nonneg_nonneg _ _ C (Z.lt_le_incl _ _ y_pos)). Qed.
Lemma le_ok c a : 0<=c -> 0<=a -> leT k Q c a=true -> c*y<=a*2^pK k.
Proof.
 intros C A H. rewrite meter_form. refine (leZ_bounds _ _ _ _ _ (powD2_ok k a A) H).
 apply mulU_ok;[apply Z.pow_nonneg;exact lam2_nn|exact (cy_nn c C)|apply zpU_ok;[exact lam2_nn|lia|apply UB_const;exact lam2_nn]|apply UB_const;exact (cy_nn c C)].
Qed.
Lemma ge_ok c a : 0<=c -> 0<=a -> geT k Q c a=true -> a*2^pK k<=c*y.
Proof.
 intros C A H. rewrite meter_form. refine (leZ_bounds _ _ _ _ (powU2_ok k a A) _ H).
 apply mulD_ok;[apply zpD_ok;[lia|apply LB_const;exact lam2_nn]|apply LB_const;exact (cy_nn c C)].
Qed.
Lemma meas_pos : 0<y. Proof. exact (lin3w02_s16gen.measured_pos k q). Qed.
Lemma lt_ok c a : 0<=c -> 0<=a -> ltT k Q c a=true -> c*y<a*2^pK k.
Proof. intros C A H. apply (le_ok (1048576*c+1) (1048576*a) ltac:(lia) ltac:(lia)) in H. pose proof meas_pos as P. nia. Qed.
Lemma gt_ok c a : 0<=c -> 0<=a -> 0<=pK k -> gtT k Q c a=true -> a*2^pK k<c*y.
Proof. intros C A X H. apply (ge_ok (1048576*c) (1048576*a+1) ltac:(lia) ltac:(lia)) in H. pose proof (Z.pow_pos_nonneg 2 (pK k) eq_refl X) as P. nia. Qed.
End Turn.
Definition stopT (k:nat) (s:stopKind) (Q:Z) : bool := (1<=?Q) &&& match s with
 | One => ltT k Q 5 8 &&& geT k Q 15 4
 | Two => ltT k Q 5 1 &&& geT k Q (15*1021) 4
 | Three => ltT k Q (160*1021) 1 &&& geT k Q (15*256*1021) 4
 | ThreeLean => ltT k Q (15*256*1021) 4 &&& geT k Q (60*256*1021) 13
 | Four => ltT k Q (5*256*1021) 1 &&& geT k Q (15*1021*256*1021) 4
 | FourLean => ltT k Q (5*256*1021) 1 &&& geT k Q (60*256*1021*1021) 13
 | Short => leT k Q (601*1021) 103 &&& gtT k Q (20*1021) 3
 | Full => ltT k Q (75*1021) 11 &&& geT k Q (160*1021) 1
 | Wide => ltT k Q (28*(1021*256*1021)) 1 &&& geT k Q (160*(1021*256*1021)) 1
 | Lift => ltT k Q (9*(1021*256*1021)) 1 &&& geT k Q (160*(1021*256*1021)) 1 end.
Theorem stop_ok k s Q : (7<=k)%nat -> stopT k s Q=true -> Z.of_nat (lastTurn k)=Q /\ stopP k s.
Proof.
 intros K H. unfold stopT in H. apply both in H. destruct H as (Q1 & H). apply Z.leb_le in Q1.
 assert (X:0<=pK k) by (rewrite scale_ok;exact (scale_nn k)).
 pose proof (Z.pow_pos_nonneg 2 (pK k) eq_refl X) as W. pose proof (meas_pos k Q) as P. pose proof (q_val Q Q1) as V. pose proof (q_succ Q Q1) as Sq.
 enough (G:lastTurn k=Z.to_nat Q /\ (lastTurn k=Z.to_nat Q -> stopP k s)) by (destruct G as (G1 & G2);split;[rewrite G1;exact V|exact (G2 G1)]).
 unfold stopP,tailStop. cbv zeta.
 destruct s;apply both in H;destruct H as (A & B);
 first [apply (lt_ok k Q K Q1) in A;[|discriminate|discriminate]|apply (le_ok k Q K Q1) in A;[|discriminate|discriminate]];
 first [apply (gt_ok k Q K Q1) in B;[|discriminate|discriminate|exact X]|apply (ge_ok k Q K Q1) in B;[|discriminate|discriminate]].
 - rewrite Sq in *. destruct (lin3w26_turn44.cross_one_full k (Z.to_nat (Q-1)) K A B) as (E & S). split;[exact E|]. intro E'. rewrite E'. exact S.
 - rewrite Sq in *. destruct (lin3w17_turn.cross_two_full k (Z.to_nat (Q-1)) K ltac:(clear - A;lia) B) as (E & S). split;[exact E|]. intro E'. rewrite E'. exact S.
 - rewrite Sq in *. destruct (lin3w32_turn68.cross_three_full k (Z.to_nat (Q-1)) K ltac:(clear - A;lia) B) as (E & S). split;[exact E|]. intro E'. rewrite E'. exact S.
 - rewrite Sq in *. destruct (lin3w15_turn.cross_three_turn k (Z.to_nat (Q-1)) K ltac:(clear - A P;lia) ltac:(clear - B P;lia)) as (E & S). split;[exact E|]. intro E'. rewrite E'. exact (conj S (conj A B)).
 - rewrite Sq in *. destruct (lin3w23_turn32.cross_four_full k (Z.to_nat (Q-1)) K ltac:(clear - A;lia) B) as (E & S). split;[exact E|]. intro E'. rewrite E'. exact S.
 - rewrite Sq in *. destruct (lin3w24_turn35.cross_four_lean k (Z.to_nat (Q-1)) K ltac:(clear - A;lia) B) as (E & S). split;[exact E|]. intro E'. rewrite E'. exact (conj S B).
 - assert (W':lin3v04_band.shortBand k (Z.to_nat Q)) by (unfold lin3v04_band.shortBand;cbv zeta;clear - A B;lia).
   split;[|intro E;rewrite E;exact W']. rewrite Sq in *. exact (lin3w02_s16gen.short_turn k (Z.to_nat (Q-1)) K W').
 - assert (W':lin3v04_band.fullBand k (Z.to_nat Q)) by (unfold lin3v04_band.fullBand;cbv zeta;clear - A B;lia).
   split;[|intro E;rewrite E;split;[exact W'|clear - A W;lia]]. rewrite Sq in *. exact (lin3w02_s16gen.full_turn k (Z.to_nat (Q-1)) K W').
 - assert (W':lin3i45_band.wideFour k (Z.to_nat Q)) by (unfold lin3i45_band.wideFour;cbv zeta;clear - A B;lia).
   split;[exact (lin3i45_band.wide_date k _ K W')|intro E;rewrite E;exact W'].
 - assert (W':lin3w41_band.liftFour k (Z.to_nat Q)) by (unfold lin3w41_band.liftFour;cbv zeta;clear - A B;lia).
   split;[exact (lin3w41_band.lift_date k _ K W')|intro E;rewrite E;exact W'].
Qed.
Definition pairU (e c:Z) : fl := mulU (zpU (upN (paired,0)) e) (upN (c,0)).
Definition pairD (e c:Z) : fl := mulD (zpD (dnN (paired,0)) e) (dnN (c,0)).
Lemma pairU_ok e c : 0<=e -> 0<=c -> UB (paired^e*c) (pairU e c).
Proof. intros E C. exact (mulU_ok _ _ _ _ (pn_nn _) C (zpU_ok _ _ _ pair_nn E (UB_const _ pair_nn)) (UB_const _ C)). Qed.
Lemma pairD_ok e c : 0<=e -> 0<=c -> LB (paired^e*c) (pairD e c).
Proof. intros E C. exact (mulD_ok _ _ _ _ (zpD_ok _ _ _ E (LB_const _ pair_nn)) (LB_const _ C)). Qed.
Definition underP (k:nat) (C L f:Z) : bool := leZ (pairU (C/2) ((1000*L+1)*massY k)) (powD2 k (f*N2)).
Definition aboveP (k:nat) (C L c m:Z) : bool := leZ (powU2 k c) (pairD (C/2) (m*L*lowY k)).
Definition limitP (k:nat) (C:Z) : bool := leZ (pairU (if Z.even C then C/2-1 else C/2) ((if Z.even C then muL lam2 else 1)*massY k)) (powD2 k N2).
Definition classT (k:nat) (r:rootKind) (C:Z) : bool := match r with
 | First => aboveP k C (midL C) (lam2*2^37) 3
 | FirstOdd => Z.odd C &&& aboveP k C (midL C) (lam2*2^35) 1
 | Extra => underP k C (midL C) 31999 &&& aboveP k C (topL C) (lam2*2^37) 3
 | Void => Z.even C &&& underP k C (midL C) 31999
 | Low => Z.odd C &&& underP k C (topL C) 7466
 | Mid => underP k C (topL C) 7999 &&& aboveP k C (topL C) (281*lam2*2^32) 150
 | High => underP k C (topL C) 15999 &&& aboveP k C (topL C) (301*lam2*2^32) 150 end.
Definition rootT (k:nat) (r:rootKind) (C:Z) : bool :=
 (64<=?scaleT k) &&& (4<=?C) &&& limitP k C &&& aboveP k C (topL C) (lam2*2^30+1) 1 &&& classT k r C.
Section Root.
Variables (k:nat) (C:Z).
Hypothesis K : (7<=k)%nat.
Hypothesis P : 64<=pK k.
Hypothesis C4 : 4<=C.
Local Notation cn := (Z.to_nat C).
Lemma mass_nn : 0<=massY k. Proof. apply Z.mul_nonneg_nonneg;[exact (Z.lt_le_incl _ _ (y_pos k K))|vm_compute;discriminate]. Qed.
Lemma low_nn : 0<=lowY k. Proof. apply Z.mul_nonneg_nonneg;[vm_compute;discriminate|exact (Z.lt_le_incl _ _ (y_pos k K))]. Qed.
Lemma under_ok L f : 0<=L -> 0<=f<=31999 -> underP k C L f=true -> (1000*(paired^(C/2)*L)+f)*Yq k 20 5*N1<=f*(N2*base_power k).
Proof.
 intros L0 F H. pose proof (half_nn C C4) as A. pose proof mass_nn as M. pose proof (paired_big C C4) as B. assert (N0:0<=N2) by (vm_compute;discriminate).
 pose proof (leZ_bounds _ _ _ _ (pairU_ok (C/2) ((1000*L+1)*massY k) ltac:(lia) ltac:(apply Z.mul_nonneg_nonneg;lia)) (powD2_ok k (f*N2) ltac:(apply Z.mul_nonneg_nonneg;lia)) H) as G.
 unfold base_power. set (p:=paired^(C/2)) in *. clearbody p.
 replace (f*(N2*2^pK k)) with (f*N2*2^pK k) by ring. refine (Z.le_trans _ _ _ _ G).
 replace ((1000*(p*L)+f)*Yq k 20 5*N1) with ((1000*(p*L)+f)*massY k) by (unfold massY;ring).
 replace (p*((1000*L+1)*massY k)) with ((1000*(p*L)+p)*massY k) by ring. apply Z.mul_le_mono_nonneg_r;[exact M|clear - B F;lia].
Qed.
Lemma above_ok L c m : 0<=L -> 0<=c -> 0<=m -> aboveP k C L c m=true -> c*base_power k<=m*(paired^(C/2)*L*lowY k).
Proof.
 intros L0 C0 M0 H. pose proof (half_nn C C4) as A. pose proof low_nn as Y.
 pose proof (leZ_bounds _ _ _ _ (powU2_ok k c C0) (pairD_ok (C/2) (m*L*lowY k) ltac:(lia) (Z.mul_nonneg_nonneg _ _ (Z.mul_nonneg_nonneg _ _ M0 L0) Y)) H) as G.
 unfold base_power. refine (Z.le_trans _ _ _ G _). apply Z.eq_le_incl. ring.
Qed.
Lemma date_ok : limitP k C=true -> aboveP k C (topL C) (lam2*2^30+1) 1=true -> rootDate k=cn.
Proof.
 intros H1 H2. pose proof (half_nn C C4) as A. pose proof (split_c C) as D. pose proof mass_nn as M.
 assert (N3:0<=lam2*2^30+1) by (vm_compute;discriminate). apply (above_ok (topL C) (lam2*2^30+1) 1 (top_nn C) N3 ltac:(discriminate)) in H2. rewrite Z.mul_1_l in H2.
 pose proof (over_at k cn _ K P (top_gain C C4) (Z.mul_nonneg_nonneg _ _ (pn_nn _) (top_nn C)) H2) as Ov.
 assert (Mu:0<=muL lam2) by (vm_compute;discriminate). assert (Nn:0<=N2) by (vm_compute;discriminate).
 assert (Li:rootLimit k (cn-1)%nat).
 { unfold limitP in H1. destruct (Z.even C).
   - apply (leZ_bounds _ _ _ _ (pairU_ok (C/2-1) (muL lam2*massY k) ltac:(lia) (Z.mul_nonneg_nonneg _ _ Mu M)) (powD2_ok k N2 Nn)) in H1.
     pose proof (proj2 (paid_pair (Z.to_nat (C/2-1)))) as I. rewrite Z2Nat.id in I by lia. replace (S (2*Z.to_nat (C/2-1)))%nat with (cn-1)%nat in I by lia.
     refine (limit_at k _ _ _ K P I (Z.mul_nonneg_nonneg _ _ (pn_nn _) Mu) _ H1). rewrite <-Z.mul_assoc. apply Z.le_refl.
   - apply (leZ_bounds _ _ _ _ (pairU_ok (C/2) (1*massY k) ltac:(lia) (Z.mul_nonneg_nonneg _ _ Z.le_0_1 M)) (powD2_ok k N2 Nn)) in H1.
     pose proof (proj1 (paid_pair (Z.to_nat (C/2)))) as I. rewrite Z2Nat.id in I by lia. replace (2*Z.to_nat (C/2))%nat with (cn-1)%nat in I by lia.
     refine (limit_at k _ _ _ K P I (pn_nn _) _ H1). rewrite Z.mul_1_l. apply Z.le_refl. }
 assert (E:cn=S (cn-1)) by lia. rewrite E. apply (lin3w13_rootg.date_between k _ K Li). rewrite <-E. exact Ov.
Qed.
End Root.
Theorem root_ok k r C : (7<=k)%nat -> rootT k r C=true -> Z.of_nat (rootDate k)=C /\ 64<=pK k /\ rootP k r.
Proof.
 intros K H. unfold rootT in H. repeat match goal with X:_ &&& _=true |- _ => apply both in X;destruct X end.
 match goal with X:(64<=?_)=true |- _ => apply Z.leb_le in X;rewrite <-(scale_ok k) in X;rename X into P end.
 match goal with X:(4<=?_)=true |- _ => apply Z.leb_le in X;rename X into C4 end.
 match goal with X:limitP _ _=true, Y:aboveP _ _ _ _ _=true, Z:classT _ _ _=true |- _ => pose proof (date_ok k C K P C4 X Y) as E;rename Z into T end.
 split;[rewrite E;exact (cn_val C C4)|]. split;[exact P|].
 pose proof (top_gain C C4) as Tg. pose proof (mid_gain C C4) as Mg. pose proof (half_le C C4) as Hl.
 change (lin3e547_product.increase (Z.to_nat C)) with (lin3e555_order.gainAt lam2 (Z.to_nat C) (lin3e259_index.markerAt 2 (Z.to_nat C))) in Tg.
 assert (To:0<=lam2*2^37) by (vm_compute;discriminate).
 unfold rootP. cbv zeta. destruct r;cbn [classT] in T;rewrite ?E.
 - left. cbv zeta. apply (lin3w24_rootg.over_toll k _ _ K P Hl). rewrite Mg. exact (above_ok k C K C4 (midL C) (lam2*2^37) 3 (mid_nn C) To ltac:(discriminate) T).
 - apply both in T. destruct T as (Od & T). apply (lin3w14_rootg.first_ap k _ K P (odd_nat C C4 Od)). rewrite Mg.
   pose proof (above_ok k C K C4 (midL C) (lam2*2^35) 1 (mid_nn C) ltac:(vm_compute;discriminate) ltac:(discriminate) T) as B. rewrite Z.mul_1_l in B. exact B.
 - apply both in T. destruct T as (T1 & T2). split.
   + apply (lin3w27_under.not_first k _ K). apply (lin3w27_under.under_ap_sharp k _ _ K P Hl). rewrite Mg. exact (under_ok k C K C4 _ 31999 (mid_nn C) ltac:(lia) T1).
   + apply (lin3w27_under.full_toll k _ K P). rewrite Tg. exact (above_ok k C K C4 (topL C) (lam2*2^37) 3 (top_nn C) To ltac:(discriminate) T2).
 - apply both in T. destruct T as (Ev & T). pose proof (even_nat C C4 Ev) as M. split;[exact M|]. rewrite (lin3v15_empty.mk_even _ M).
   apply (lin3w27_under.under_ap_sharp k _ _ K P Hl). rewrite Mg. exact (under_ok k C K C4 _ 31999 (mid_nn C) ltac:(lia) T).
 - apply both in T. destruct T as (Od & T). apply (lin3w32_low.sharp_low k K P);rewrite E;[exact (odd_nat C C4 Od)|]. rewrite Tg. exact (under_ok k C K C4 _ 7466 (top_nn C) ltac:(lia) T).
 - apply both in T. destruct T as (T1 & T2). apply (lin3w22_mid.mid_root k K P);rewrite E,Tg;[exact (under_ok k C K C4 _ 7999 (top_nn C) ltac:(lia) T1)|].
   exact (above_ok k C K C4 (topL C) (281*lam2*2^32) 150 (top_nn C) ltac:(vm_compute;discriminate) ltac:(discriminate) T2).
 - apply both in T. destruct T as (T1 & T2). apply (lin3w43_contact.high_root k K P);rewrite E,Tg;[exact (under_ok k C K C4 _ 15999 (top_nn C) ltac:(lia) T1)|].
   exact (above_ok k C K C4 (topL C) (301*lam2*2^32) 150 (top_nn C) ltac:(vm_compute;discriminate) ltac:(discriminate) T2).
Qed.
End WidthS.
