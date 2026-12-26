From L3 Require lin3b1_jump lin3e27_geo lin3e35_kap lin3e699_pin lin3e83_law lin3e92_crossz lin3ex7_c_y03_num lin3ex7_exact lin3ex7_pow lin3ex7_tests lin3w13_rootg lin3y03_num.
From Coq Require Import Arith NArith ZArith Lia.
Local Open Scope Z_scope.
Notation pK := lin3e83_law.pK.
Notation Yq := lin3e83_law.Yq.
Notation measured := lin3e699_pin.measured.
Notation lam2 := lin3e27_geo.lam2.
Notation stopKind := lin3y03_num.stopKind.
Notation E := 1048576%Z (only parsing).
Notation F4 := (1021*256*1021)%Z (only parsing).
Lemma LpN_three n : 3*Z.of_N (lin3b1_jump.LpN n)+1=4^(Z.of_nat n+1).
Proof.
 induction n as [|n IH];[reflexivity|]. cbn [lin3b1_jump.LpN]. rewrite N2Z.inj_add,N2Z.inj_mul. change (Z.of_N 4) with 4. change (Z.of_N 1) with 1.
 replace (Z.of_nat (S n)+1) with (Z.of_nat n+1+1) by lia. rewrite Z.pow_add_r by lia. lia.
Qed.
Theorem pK_closed k : (1<=k)%nat -> 3*pK k=23*4^Z.of_nat k-11.
Proof.
 intro K. rewrite lin3e92_crossz.pK_l. unfold lin3e35_kap.lK. pose proof (LpN_three (k-1)) as H. replace (Z.of_nat (k-1)+1) with (Z.of_nat k) in H by lia. lia.
Qed.
Theorem pK_succ k : (1<=k)%nat -> pK (S k)=4*pK k+11.
Proof.
 intro K. pose proof (pK_closed k K) as A. pose proof (pK_closed (S k) ltac:(lia)) as B. rewrite Nat2Z.inj_succ,Z.pow_succ_r in B by lia. lia.
Qed.
Theorem Yq_closed k : Yq k 20 5=2^50*(1479*1021^3*(87+30*4^Z.of_nat k)).
Proof.
 unfold Yq,lin3e83_law.cqK,lin3e83_law.uK. rewrite lin3e83_law.p2_pow. change (Z.of_nat (5-2)) with 3. change (4*Z.of_nat 20-6-8*3) with 50. ring.
Qed.
Lemma meas_succ k q : measured k (S q)=lam2*measured k q.
Proof. unfold measured. replace (Z.of_nat (S q+2)) with (Z.of_nat (q+2)+1) by lia. rewrite Z.pow_add_r by lia. ring. Qed.
Lemma meas_pos k q : (7<=k)%nat -> 0<measured k q.
Proof. intro K. unfold measured. pose proof (lin3w13_rootg.yq_pos k K). apply Z.mul_pos_pos;[lia|apply Z.pow_pos_nonneg;[reflexivity|lia]]. Qed.
Definition cell (s:stopKind) (A B:Z) : Prop := match s with
 | lin3y03_num.One => (E*5+1)*B<=E*8*A /\ 4*A<=15*B
 | lin3y03_num.Two => (E*5+1)*B<=E*1*A /\ 4*A<=15*1021*B
 | lin3y03_num.Three => (E*(160*1021)+1)*B<=E*1*A /\ 4*A<=15*256*1021*B
 | lin3y03_num.ThreeLean => (E*(15*256*1021)+1)*B<=E*4*A /\ 13*A<=60*256*1021*B
 | lin3y03_num.Four => (E*(5*256*1021)+1)*B<=E*1*A /\ 4*A<=15*1021*256*1021*B
 | lin3y03_num.FourLean => (E*(5*256*1021)+1)*B<=E*1*A /\ 13*A<=60*256*1021*1021*B
 | lin3y03_num.Short => 601*1021*B<=103*A /\ (E*3+1)*A<=E*(20*1021)*B
 | lin3y03_num.Full => (E*(75*1021)+1)*B<=E*11*A /\ 1*A<=160*1021*B
 | lin3y03_num.Wide => (E*(28*(1021*256*1021))+1)*B<=E*1*A /\ 1*A<=160*(1021*256*1021)*B
 | lin3y03_num.Lift => (E*(9*(1021*256*1021))+1)*B<=E*1*A /\ 1*A<=160*(1021*256*1021)*B end.
Definition window (A B:Z) : Prop := 5*B<8*A /\ A<=160*F4*B.
Definition gap (A B:Z) : Prop :=
    (5*B<8*A /\ E*8*A<(E*5+1)*B)
 \/ (15*B<4*A /\ E*1*A<(E*5+1)*B)
 \/ (15*1021*B<4*A /\ 103*A<601*1021*B)
 \/ (E*(20*1021)*B<(E*3+1)*A /\ E*11*A<(E*(75*1021)+1)*B)
 \/ (160*1021*B<A /\ E*A<(E*(160*1021)+1)*B)
 \/ (15*256*1021*B<4*A /\ E*4*A<(E*(15*256*1021)+1)*B)
 \/ (60*256*1021*B<13*A /\ E*A<(E*(5*256*1021)+1)*B)
 \/ (60*256*1021*1021*B<13*A /\ E*A<(E*(9*(1021*256*1021))+1)*B).
Lemma cell_window s A B : 0<B -> cell s A B -> window A B.
Proof. intros P H. unfold window. destruct s;cbn [cell] in H;lia. Qed.
Theorem split_disjoint s A B : 0<B -> gap A B -> ~cell s A B.
Proof. intros P G H. unfold gap in G. destruct s;cbn [cell] in H;lia. Qed.
Theorem split_cover A B : 0<B -> window A B -> (exists s,cell s A B) \/ gap A B.
Proof.
 intros P (W1 & W2). unfold gap.
 destruct (Z_le_gt_dec ((E*5+1)*B) (E*8*A)) as [H1|H1];[|right;left;lia].
 destruct (Z_le_gt_dec (4*A) (15*B)) as [H2|H2];[left;exists lin3y03_num.One;cbn [cell];lia|].
 destruct (Z_le_gt_dec ((E*5+1)*B) (E*1*A)) as [H3|H3];[|right;right;left;lia].
 destruct (Z_le_gt_dec (4*A) (15*1021*B)) as [H4|H4];[left;exists lin3y03_num.Two;cbn [cell];lia|].
 destruct (Z_le_gt_dec (601*1021*B) (103*A)) as [H5|H5];[|do 3 right;left;lia].
 destruct (Z_le_gt_dec ((E*3+1)*A) (E*(20*1021)*B)) as [H6|H6];[left;exists lin3y03_num.Short;cbn [cell];lia|].
 destruct (Z_le_gt_dec ((E*(75*1021)+1)*B) (E*11*A)) as [H7|H7];[|do 4 right;left;lia].
 destruct (Z_le_gt_dec A (160*1021*B)) as [H8|H8];[left;exists lin3y03_num.Full;cbn [cell];lia|].
 destruct (Z_le_gt_dec ((E*(160*1021)+1)*B) (E*1*A)) as [H9|H9];[|do 5 right;left;lia].
 destruct (Z_le_gt_dec (4*A) (15*256*1021*B)) as [H10|H10];[left;exists lin3y03_num.Three;cbn [cell];lia|].
 destruct (Z_le_gt_dec ((E*(15*256*1021)+1)*B) (E*4*A)) as [H11|H11];[|do 6 right;left;lia].
 destruct (Z_le_gt_dec (13*A) (60*256*1021*B)) as [H12|H12];[left;exists lin3y03_num.ThreeLean;cbn [cell];lia|].
 destruct (Z_le_gt_dec ((E*(5*256*1021)+1)*B) (E*1*A)) as [H13|H13];[|do 7 right;left;lia].
 destruct (Z_le_gt_dec (13*A) (60*256*1021*1021*B)) as [H14|H14];[left;exists lin3y03_num.FourLean;cbn [cell];lia|].
 destruct (Z_le_gt_dec ((E*(9*(1021*256*1021))+1)*B) (E*1*A)) as [H15|H15];[|do 7 right;lia].
 left. exists lin3y03_num.Lift. cbn [cell]. lia.
Qed.
Lemma both_iff (a b:bool) : (if a then b else false)=true <-> a=true /\ b=true.
Proof. destruct a;split;intuition discriminate. Qed.
Section Exact.
Variables (S0:Z) (S1:(S0<=?1073741808)=true).
Local Notation ex := (lin3ex7_exact.ex S0 S1).
Theorem stop_cell k s Q : (7<=k)%nat -> 1<=Q ->
 (@lin3ex7_c_y03_num.stopT ex k s Q=true <-> cell s (2^pK k) (measured k (Z.to_nat Q))).
Proof.
 intros K Q1. unfold lin3ex7_c_y03_num.stopT. assert (L:(1<=?Q)=true) by (apply Z.leb_le;exact Q1). rewrite L. cbv iota.
 destruct s;unfold lin3ex7_c_y03_num.ltT,lin3ex7_c_y03_num.gtT;rewrite both_iff;cbn [cell];
 repeat first [rewrite (lin3ex7_tests.le_exact S0 S1) by (first [exact K|exact Q1|lia]) | rewrite (lin3ex7_tests.ge_exact S0 S1) by (first [exact K|exact Q1|lia])];
 split;intros (H1 & H2);split;lia.
Qed.
End Exact.
Lemma LpN_lin n : Z.of_nat (4*n+1)<=Z.of_N (lin3b1_jump.LpN n).
Proof. induction n as [|n IH];[reflexivity|]. cbn [lin3b1_jump.LpN]. rewrite N2Z.inj_add,N2Z.inj_mul. change (Z.of_N 4) with 4. change (Z.of_N 1) with 1. lia. Qed.
Lemma pK_lin k : (7<=k)%nat -> 92*Z.of_nat k-65<=pK k.
Proof. intro K. rewrite lin3e92_crossz.pK_l. unfold lin3e35_kap.lK. pose proof (LpN_lin (k-1)). lia. Qed.
Lemma low_turn k : (7<=k)%nat -> 160*F4*measured k 0<2^pK k.
Proof.
 intro K. unfold measured. rewrite Yq_closed. set (u:=4^Z.of_nat k).
 assert (U:u=2^(2*Z.of_nat k)) by (unfold u;rewrite Z.pow_mul_r by lia;reflexivity).
 assert (U7:2^14<=u) by (rewrite U;apply Z.pow_le_mono_r;lia).
 assert (C:87+30*u<=2^5*u) by lia.
 assert (Kc:160*F4*(2^50*(1479*1021^3))*lam2^Z.of_nat (0+2)<2^210) by (vm_compute;reflexivity).
 set (c0:=160*F4*(2^50*(1479*1021^3))*lam2^Z.of_nat (0+2)) in Kc.
 assert (Cp:0<c0) by (vm_compute;reflexivity).
 replace (160*F4*(2^50*(1479*1021^3*(87+30*u))*lam2^Z.of_nat (0+2))) with (c0*(87+30*u)) by (unfold c0;ring).
 apply Z.le_lt_trans with (2^210*(2^5*u)).
 - apply Z.mul_le_mono_nonneg;lia.
 - pose proof (pK_lin k K). rewrite U,<-!Z.pow_add_r by lia. apply Z.pow_lt_mono_r;lia.
Qed.
Lemma find_least (f:nat->Z) A n : A<=160*F4*f n -> exists m,A<=160*F4*f m /\ (m=O \/ 160*F4*f (pred m)<A).
Proof.
 induction n as [|n IH];intro H;[exists O;split;[exact H|left;reflexivity]|].
 destruct (Z_le_gt_dec A (160*F4*f n)) as [L|L];[exact (IH L)|]. exists (S n). split;[exact H|right;cbn [pred];lia].
Qed.
Theorem window_exists k : (7<=k)%nat -> exists Q,1<=Q /\ window (2^pK k) (measured k (Z.to_nat Q)).
Proof.
 intro K. set (A:=2^pK k). assert (P0:0<=pK k) by (pose proof (pK_lin k K);lia).
 assert (Up:A<=160*F4*measured k (Z.to_nat (pK k))).
 { unfold A,measured. pose proof (lin3w13_rootg.yq_pos k K) as Y.
   assert (L1:2^pK k<=lam2^pK k) by (apply Z.pow_le_mono_l;vm_compute;split;discriminate).
   assert (L2:lam2^pK k<=lam2^Z.of_nat (Z.to_nat (pK k)+2)) by (apply Z.pow_le_mono_r;[reflexivity|lia]).
   assert (L3:0<lam2^Z.of_nat (Z.to_nat (pK k)+2)) by (apply Z.pow_pos_nonneg;[reflexivity|lia]).
   nia. }
 destruct (find_least (measured k) A _ Up) as (m & H1 & H2). destruct H2 as [->|H2];[pose proof (low_turn k K);unfold A in H1;lia|].
 destruct m as [|m];[cbn in H2;pose proof (low_turn k K);unfold A in H2;lia|]. cbn [pred] in H2.
 exists (Z.of_nat (S m)). rewrite Nat2Z.id. split;[lia|]. split;[|exact H1]. rewrite meas_succ. change lam2 with 68317413376. lia.
Qed.
Lemma meas_mono k n d : (7<=k)%nat -> lam2*measured k n<=measured k (S n+d).
Proof.
 intro K. induction d as [|d IH];[rewrite Nat.add_0_r,meas_succ;lia|]. rewrite Nat.add_succ_r,meas_succ.
 pose proof (meas_pos k n K). change lam2 with 68317413376 in *. lia.
Qed.
Theorem window_unique k Q Q' : (7<=k)%nat -> 1<=Q -> 1<=Q' -> window (2^pK k) (measured k (Z.to_nat Q)) -> window (2^pK k) (measured k (Z.to_nat Q')) -> Q=Q'.
Proof.
 intros K L L' (A1 & A2) (B1 & B2). assert (G:forall n m,(n<m)%nat -> 5*measured k m<8*2^pK k -> 2^pK k<=160*F4*measured k n -> False).
 { intros n m H M N. replace m with (S n+(m-S n))%nat in M by lia. pose proof (meas_mono k n (m-S n) K). pose proof (meas_pos k n K). change lam2 with 68317413376 in *. lia. }
 destruct (lt_eq_lt_dec (Z.to_nat Q) (Z.to_nat Q')) as [[H|H]|H];[exfalso;exact (G _ _ H B1 A2)|lia|exfalso;exact (G _ _ H A1 B2)].
Qed.
Definition gapAt (k:nat) : Prop := exists Q,1<=Q /\ window (2^pK k) (measured k (Z.to_nat Q)) /\ gap (2^pK k) (measured k (Z.to_nat Q)).
Theorem stop_half S0 S1 k : (7<=k)%nat -> ((exists s Q,@lin3ex7_c_y03_num.stopT (lin3ex7_exact.ex S0 S1) k s Q=true) <-> ~gapAt k).
Proof.
 intro K. split.
 - intros (s & Q & T) (Q' & L' & W' & G'). assert (L:1<=Q) by (unfold lin3ex7_c_y03_num.stopT in T;destruct (1<=?Q) eqn:E1;[apply Z.leb_le;exact E1|discriminate T]).
   apply (stop_cell S0 S1 k s Q K L) in T. pose proof (cell_window s _ _ (meas_pos k _ K) T) as W.
   pose proof (window_unique k Q Q' K L L' W W') as ->. exact (split_disjoint s _ _ (meas_pos k _ K) G' T).
 - intro N. destruct (window_exists k K) as (Q & L & W). destruct (split_cover _ _ (meas_pos k _ K) W) as [(s & C)|G];[|exfalso;exact (N (ex_intro _ Q (conj L (conj W G))))].
   exists s,Q. exact (proj2 (stop_cell S0 S1 k s Q K L) C).
Qed.
Theorem stop_gap_any (w:lin3ex7_pow.Width) k s Q : (7<=k)%nat -> @lin3ex7_c_y03_num.stopT w k s Q=true -> ~gapAt k.
Proof.
 intros K T. destruct (lin3ex7_c_y03_num.stop_ok k s Q K T) as (_ & _).
 assert (L:1<=Q) by (unfold lin3ex7_c_y03_num.stopT in T;destruct (1<=?Q) eqn:E1;[apply Z.leb_le;exact E1|discriminate T]).
 pose proof (fun c a C A H => @lin3ex7_tests.le_sound w k Q c a K L C A H) as LS. pose proof (fun c a C A H => @lin3ex7_tests.ge_sound w k Q c a K L C A H) as GS.
 assert (C:cell s (2^pK k) (measured k (Z.to_nat Q))).
 { unfold lin3ex7_c_y03_num.stopT in T. rewrite (proj2 (Z.leb_le 1 Q) L) in T. cbv iota in T.
   destruct s;unfold lin3ex7_c_y03_num.ltT,lin3ex7_c_y03_num.gtT in T;apply both_iff in T;destruct T as (T1 & T2);cbn [cell];
   first [apply LS in T1|apply GS in T1];try lia;first [apply LS in T2|apply GS in T2];try lia;split;lia. }
 set (S1:=eq_refl:(1073741808<=?1073741808)=true). apply (stop_half 1073741808 S1 k K). exists s,Q. exact (proj2 (stop_cell _ S1 k s Q K L) C).
Qed.
