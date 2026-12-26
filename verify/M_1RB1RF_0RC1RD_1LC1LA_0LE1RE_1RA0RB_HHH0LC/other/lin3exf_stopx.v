From L3 Require lin3e27_geo lin3e699_guard lin3e699_pin lin3e83_law lin3ex5_tie lin3ex7_exact lin3ex7_pow lin3ex7_tests lin3exd_stop lin3i45_band lin3v04_band lin3w02_s16gen lin3w13_rootg lin3w15_turn lin3w17_turn lin3w23_turn32 lin3w24_turn35 lin3w26_turn44 lin3w32_turn68 lin3w41_band lin3y03_num.
From Coq Require Import Arith NArith ZArith Lia.
Local Open Scope Z_scope.
Notation pK := lin3e83_law.pK.
Notation Yq := lin3e83_law.Yq.
Notation measured := lin3e699_pin.measured.
Notation lam2 := lin3e27_geo.lam2.
Notation stopKind := lin3y03_num.stopKind.
Notation lastTurn := lin3e699_guard.lastTurn.
Notation F4 := (1021*256*1021)%Z (only parsing).
Notation "a &&& b" := (if a then b else false) (at level 40, left associativity).
Lemma both (a b:bool) : a &&& b=true -> a=true /\ b=true. Proof. destruct a;[auto|discriminate]. Qed.
Lemma both_iff (a b:bool) : (a &&& b)=true <-> a=true /\ b=true.
Proof. destruct a;split;intuition discriminate. Qed.
Section Strict.
Variables (k:nat) (Q:Z).
Hypotheses (K:(7<=k)%nat) (Q1:1<=Q).
Local Notation q := (Z.to_nat Q).
Local Notation y := (measured k q).
Lemma y_form : y=Yq k 20 5*lam2^(Q+2).
Proof. unfold measured. rewrite Nat2Z.inj_add,Z2Nat.id by lia. reflexivity. Qed.
Lemma q_bound c a : c*y<=a*2^pK k -> 1<=c -> 1<=a<2^20 -> 16*(Q+2)<=pK k.
Proof.
 intros H C A. rewrite y_form in H. pose proof (lin3w13_rootg.yq_pos k K) as Y.
 assert (L:2^(35*(Q+2))<=lam2^(Q+2)) by (rewrite Z.pow_mul_r by lia;apply Z.pow_le_mono_l;vm_compute;split;discriminate).
 assert (P:0<=pK k) by (pose proof (lin3exd_stop.pK_lin k K);lia).
 assert (M:2^(35*(Q+2))<2^(20+pK k)).
 { rewrite Z.pow_add_r by lia. assert (T0:0<2^pK k) by (apply Z.pow_pos_nonneg;lia). assert (L0:0<lam2^(Q+2)) by (apply Z.pow_pos_nonneg;[reflexivity|lia]).
   set (Lm:=lam2^(Q+2)) in *. set (Yv:=Yq k 20 5) in *. set (T:=2^pK k) in *.
   assert (CY:1<=c*Yv) by (apply Z.le_trans with (1*1);[lia|apply Z.mul_le_mono_nonneg;lia]).
   assert (S1:Lm*1<=Lm*(c*Yv)) by (apply Z.mul_le_mono_nonneg_l;lia). assert (S2:a*T<=(2^20-1)*T) by (apply Z.mul_le_mono_nonneg_r;lia). lia. }
 apply Z.pow_lt_mono_r_iff in M;lia.
Qed.
Lemma no_tie c a : 1<=a<2^20 -> 16*(Q+2)<=pK k -> a*2^pK k<>c*y.
Proof.
 intros A B E. assert (V:Z.of_nat q=Q) by lia. pose proof (lin3ex5_tie.stop_gap k q a c ltac:(rewrite V;exact B)) as G.
 assert (S:0<Z.abs a<1021^(2*(Z.of_nat q+2))).
 { rewrite V. assert (2^20<=1021^(2*(Q+2))).
   { apply Z.le_trans with (1021^4);[vm_compute;discriminate|apply Z.pow_le_mono_r;lia]. }
   lia. }
 specialize (G S). rewrite E,Z.sub_diag in G. change (Z.abs 0) with 0 in G. assert (0<2^(16*(Z.of_nat q+2))) by (apply Z.pow_pos_nonneg;lia). lia.
Qed.
Lemma le_strict c a : c*y<=a*2^pK k -> 1<=a<2^20 -> 16*(Q+2)<=pK k -> c*y<a*2^pK k.
Proof. intros H A B. pose proof (no_tie c a A B). lia. Qed.
Lemma ge_strict c a : a*2^pK k<=c*y -> 1<=a<2^20 -> 16*(Q+2)<=pK k -> a*2^pK k<c*y.
Proof. intros H A B. pose proof (no_tie c a A B). lia. Qed.
End Strict.
Section WidthS.
Context {wdt:lin3ex7_pow.Width}.
From L3 Require Import lin3ex7_c_y03_num.
Definition stopTx (k:nat) (s:stopKind) (Q:Z) : bool := (1<=?Q) &&& match s with
 | lin3y03_num.One => leT k Q 5 8 &&& geT k Q 15 4
 | lin3y03_num.Two => leT k Q 5 1 &&& geT k Q (15*1021) 4
 | lin3y03_num.Three => leT k Q (160*1021) 1 &&& geT k Q (15*256*1021) 4
 | lin3y03_num.ThreeLean => leT k Q (15*256*1021) 4 &&& geT k Q (60*256*1021) 13
 | lin3y03_num.Four => leT k Q (5*256*1021) 1 &&& geT k Q (15*1021*256*1021) 4
 | lin3y03_num.FourLean => leT k Q (5*256*1021) 1 &&& geT k Q (60*256*1021*1021) 13
 | lin3y03_num.Short => leT k Q (601*1021) 103 &&& geT k Q (20*1021) 3
 | lin3y03_num.Full => leT k Q (75*1021) 11 &&& geT k Q (160*1021) 1
 | lin3y03_num.Wide => leT k Q (28*(1021*256*1021)) 1 &&& geT k Q (160*(1021*256*1021)) 1
 | lin3y03_num.Lift => leT k Q (9*(1021*256*1021)) 1 &&& geT k Q (160*(1021*256*1021)) 1 end.
Theorem stopTx_sound k s Q : (7<=k)%nat -> stopTx k s Q=true -> Z.of_nat (lastTurn k)=Q /\ stopP k s.
Proof.
 intros K H. unfold stopTx in H. apply both in H. destruct H as (Q1 & H). apply Z.leb_le in Q1.
 assert (X:0<=pK k) by (rewrite scale_ok;exact (scale_nn k)).
 pose proof (Z.pow_pos_nonneg 2 (pK k) eq_refl X) as W. pose proof (meas_pos k Q) as P. pose proof (q_val Q Q1) as V. pose proof (q_succ Q Q1) as Sq.
 enough (G:lastTurn k=Z.to_nat Q /\ (lastTurn k=Z.to_nat Q -> stopP k s)) by (destruct G as (G1 & G2);split;[rewrite G1;exact V|exact (G2 G1)]).
 unfold stopP,tailStop. cbv zeta.
 destruct s;apply both in H;destruct H as (A & B);apply (le_ok k Q K Q1) in A;try discriminate;apply (ge_ok k Q K Q1) in B;try discriminate;
 pose proof (q_bound k Q K Q1 _ _ A) as QB;specialize (QB ltac:(lia) ltac:(lia)).
 - apply (le_strict k Q K Q1) in A;[|lia|exact QB].
   rewrite Sq in *. destruct (lin3w26_turn44.cross_one_full k (Z.to_nat (Q-1)) K A B) as (E & S). split;[exact E|]. intro E'. rewrite E'. exact S.
 - apply (le_strict k Q K Q1) in A;[|lia|exact QB].
   rewrite Sq in *. destruct (lin3w17_turn.cross_two_full k (Z.to_nat (Q-1)) K ltac:(clear - A;lia) B) as (E & S). split;[exact E|]. intro E'. rewrite E'. exact S.
 - apply (le_strict k Q K Q1) in A;[|lia|exact QB].
   rewrite Sq in *. destruct (lin3w32_turn68.cross_three_full k (Z.to_nat (Q-1)) K ltac:(clear - A;lia) B) as (E & S). split;[exact E|]. intro E'. rewrite E'. exact S.
 - apply (le_strict k Q K Q1) in A;[|lia|exact QB].
   rewrite Sq in *. destruct (lin3w15_turn.cross_three_turn k (Z.to_nat (Q-1)) K ltac:(clear - A P;lia) ltac:(clear - B P;lia)) as (E & S). split;[exact E|]. intro E'. rewrite E'. exact (conj S (conj A B)).
 - apply (le_strict k Q K Q1) in A;[|lia|exact QB].
   rewrite Sq in *. destruct (lin3w23_turn32.cross_four_full k (Z.to_nat (Q-1)) K ltac:(clear - A;lia) B) as (E & S). split;[exact E|]. intro E'. rewrite E'. exact S.
 - apply (le_strict k Q K Q1) in A;[|lia|exact QB].
   rewrite Sq in *. destruct (lin3w24_turn35.cross_four_lean k (Z.to_nat (Q-1)) K ltac:(clear - A;lia) B) as (E & S). split;[exact E|]. intro E'. rewrite E'. exact (conj S B).
 - apply (ge_strict k Q K Q1) in B;[|lia|exact QB].
   assert (W':lin3v04_band.shortBand k (Z.to_nat Q)) by (unfold lin3v04_band.shortBand;cbv zeta;clear - A B;lia).
   split;[|intro E;rewrite E;exact W']. rewrite Sq in *. exact (lin3w02_s16gen.short_turn k (Z.to_nat (Q-1)) K W').
 - apply (le_strict k Q K Q1) in A;[|lia|exact QB].
   assert (W':lin3v04_band.fullBand k (Z.to_nat Q)) by (unfold lin3v04_band.fullBand;cbv zeta;clear - A B;lia).
   split;[|intro E;rewrite E;split;[exact W'|clear - A W;lia]]. rewrite Sq in *. exact (lin3w02_s16gen.full_turn k (Z.to_nat (Q-1)) K W').
 - apply (le_strict k Q K Q1) in A;[|lia|exact QB].
   assert (W':lin3i45_band.wideFour k (Z.to_nat Q)) by (unfold lin3i45_band.wideFour;cbv zeta;clear - A B;lia).
   split;[exact (lin3i45_band.wide_date k _ K W')|intro E;rewrite E;exact W'].
 - apply (le_strict k Q K Q1) in A;[|lia|exact QB].
   assert (W':lin3w41_band.liftFour k (Z.to_nat Q)) by (unfold lin3w41_band.liftFour;cbv zeta;clear - A B;lia).
   split;[exact (lin3w41_band.lift_date k _ K W')|intro E;rewrite E;exact W'].
Qed.
End WidthS.
Definition cellx (s:stopKind) (A B:Z) : Prop := match s with
 | lin3y03_num.One => 5*B<8*A /\ 4*A<=15*B
 | lin3y03_num.Two => 5*B<1*A /\ 4*A<=15*1021*B
 | lin3y03_num.Three => 160*1021*B<1*A /\ 4*A<=15*256*1021*B
 | lin3y03_num.ThreeLean => 15*256*1021*B<4*A /\ 13*A<=60*256*1021*B
 | lin3y03_num.Four => 5*256*1021*B<1*A /\ 4*A<=15*1021*256*1021*B
 | lin3y03_num.FourLean => 5*256*1021*B<1*A /\ 13*A<=60*256*1021*1021*B
 | lin3y03_num.Short => 601*1021*B<=103*A /\ 3*A<20*1021*B
 | lin3y03_num.Full => 75*1021*B<11*A /\ 1*A<=160*1021*B
 | lin3y03_num.Wide => 28*(1021*256*1021)*B<1*A /\ 1*A<=160*(1021*256*1021)*B
 | lin3y03_num.Lift => 9*(1021*256*1021)*B<1*A /\ 1*A<=160*(1021*256*1021)*B end.
Definition gapx (A B:Z) : Prop :=
    (15*B<4*A /\ A<=5*B)
 \/ (15*1021*B<4*A /\ 103*A<601*1021*B)
 \/ (20*1021*B<=3*A /\ 11*A<=75*1021*B)
 \/ (60*256*1021*B<13*A /\ A<=5*256*1021*B)
 \/ (60*256*1021*1021*B<13*A /\ A<=9*(1021*256*1021)*B).
Lemma cellx_window s A B : 0<B -> cellx s A B -> lin3exd_stop.window A B.
Proof. intros P H. unfold lin3exd_stop.window. destruct s;cbn [cellx] in H;lia. Qed.
Theorem split_disjointx s A B : 0<B -> gapx A B -> ~cellx s A B.
Proof. intros P G H. unfold gapx in G. destruct s;cbn [cellx] in H;lia. Qed.
Theorem split_coverx A B : 0<B -> lin3exd_stop.window A B -> (exists s,cellx s A B) \/ gapx A B.
Proof.
 intros P (W1 & W2). unfold gapx.
 destruct (Z_le_gt_dec (4*A) (15*B)) as [H1|H1];[left;exists lin3y03_num.One;cbn [cellx];lia|].
 destruct (Z_le_gt_dec A (5*B)) as [H2|H2];[right;left;lia|].
 destruct (Z_le_gt_dec (4*A) (15*1021*B)) as [H3|H3];[left;exists lin3y03_num.Two;cbn [cellx];lia|].
 destruct (Z_lt_ge_dec (103*A) (601*1021*B)) as [H4|H4];[right;right;left;lia|].
 destruct (Z_lt_ge_dec (3*A) (20*1021*B)) as [H5|H5];[left;exists lin3y03_num.Short;cbn [cellx];lia|].
 destruct (Z_le_gt_dec (11*A) (75*1021*B)) as [H6|H6];[do 3 right;left;lia|].
 destruct (Z_le_gt_dec A (160*1021*B)) as [H7|H7];[left;exists lin3y03_num.Full;cbn [cellx];lia|].
 destruct (Z_le_gt_dec (4*A) (15*256*1021*B)) as [H8|H8];[left;exists lin3y03_num.Three;cbn [cellx];lia|].
 destruct (Z_le_gt_dec (13*A) (60*256*1021*B)) as [H9|H9];[left;exists lin3y03_num.ThreeLean;cbn [cellx];lia|].
 destruct (Z_le_gt_dec A (5*256*1021*B)) as [H10|H10];[do 4 right;left;lia|].
 destruct (Z_le_gt_dec (13*A) (60*256*1021*1021*B)) as [H11|H11];[left;exists lin3y03_num.FourLean;cbn [cellx];lia|].
 destruct (Z_le_gt_dec A (9*(1021*256*1021)*B)) as [H12|H12];[do 5 right;lia|].
 left. exists lin3y03_num.Lift. cbn [cellx]. lia.
Qed.
Section Exact.
Variables (S0:Z) (S1:(S0<=?1073741808)=true).
Local Notation ex := (lin3ex7_exact.ex S0 S1).
Theorem stop_cellx k s Q : (7<=k)%nat -> 1<=Q -> (@stopTx ex k s Q=true <-> cellx s (2^pK k) (measured k (Z.to_nat Q))).
Proof.
 intros K Q1. unfold stopTx. rewrite (proj2 (Z.leb_le 1 Q) Q1). cbv iota.
 destruct s;rewrite both_iff;cbn [cellx];
 rewrite (lin3ex7_tests.le_exact S0 S1) by (first [exact K|exact Q1|lia]);rewrite (lin3ex7_tests.ge_exact S0 S1) by (first [exact K|exact Q1|lia]);
 (split;[intros (H1 & H2);pose proof (q_bound k Q K Q1 _ _ H1) as QB;specialize (QB ltac:(lia) ltac:(lia));
         pose proof (le_strict k Q K Q1 _ _ H1) as T1;specialize (T1 ltac:(lia) QB);pose proof (ge_strict k Q K Q1 _ _ H2) as T2;specialize (T2 ltac:(lia) QB);split;lia
        |intros (H1 & H2);split;lia]).
Qed.
End Exact.
Definition gapAtx (k:nat) : Prop := exists Q,1<=Q /\ lin3exd_stop.window (2^pK k) (measured k (Z.to_nat Q)) /\ gapx (2^pK k) (measured k (Z.to_nat Q)).
Theorem stop_halfx S0 S1 k : (7<=k)%nat -> ((exists s Q,@stopTx (lin3ex7_exact.ex S0 S1) k s Q=true) <-> ~gapAtx k).
Proof.
 intro K. split.
 - intros (s & Q & T) (Q' & L' & W' & G'). assert (L:1<=Q) by (unfold stopTx in T;destruct (1<=?Q) eqn:E1;[apply Z.leb_le;exact E1|discriminate T]).
   apply (stop_cellx S0 S1 k s Q K L) in T. pose proof (cellx_window s _ _ (lin3exd_stop.meas_pos k _ K) T) as W.
   pose proof (lin3exd_stop.window_unique k Q Q' K L L' W W') as ->. exact (split_disjointx s _ _ (lin3exd_stop.meas_pos k _ K) G' T).
 - intro N. destruct (lin3exd_stop.window_exists k K) as (Q & L & W). destruct (split_coverx _ _ (lin3exd_stop.meas_pos k _ K) W) as [(s & C)|G];[|exfalso;exact (N (ex_intro _ Q (conj L (conj W G))))].
   exists s,Q. exact (proj2 (stop_cellx S0 S1 k s Q K L) C).
Qed.
Theorem stopTx_any (w:lin3ex7_pow.Width) k s Q : (7<=k)%nat -> @stopTx w k s Q=true -> ~gapAtx k.
Proof.
 intros K T. apply (stop_halfx 1073741808 eq_refl k K). exists s,Q.
 assert (L:1<=Q) by (unfold stopTx in T;destruct (1<=?Q) eqn:E1;[apply Z.leb_le;exact E1|discriminate T]).
 unfold stopTx in *. rewrite (proj2 (Z.leb_le 1 Q) L) in *. cbv iota in *.
 destruct s;rewrite both_iff in T |- *;destruct T as (T1 & T2);
 apply (lin3ex7_tests.le_sound k Q) in T1;try exact K;try exact L;try lia;
 apply (lin3ex7_tests.ge_sound k Q) in T2;try exact K;try exact L;try lia;
 rewrite (lin3ex7_tests.le_exact 1073741808 eq_refl) by (first [exact K|exact L|lia]);rewrite (lin3ex7_tests.ge_exact 1073741808 eq_refl) by (first [exact K|exact L|lia]);
 split;assumption.
Qed.
