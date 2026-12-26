From L3 Require lin3xs8_ladder lin3xs8_grest lin3xs8_sharp lin3b1_jump lin3k_phi lin3e111_conv lin3e136_gap lin3e105_skel lin3e216_room lin3e707_token lin3e707_cost lin3e111_marg lin3e126_foldz lin3w58_band lin3w59_word lin3w59_read lin3e0_fastphi lin3e699_guard lin3e787_stop lin3b1_jump.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e221_loop lin3e35_kap lin3e93_sweep lin3e223_place.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
(* lin3xs8_window: number bands (h = 2400000 Y / 2^pK, R = 2400000/h) on which the one law of the short word (lin3xs8_grest.short_facts) holds.  General in the level.
   Between the windows the small register is within O(4^P0K) .. one hundredth of X^2 of a switch: not a statement about those slivers.  Not a statement that the machine never halts. *)
Local Notation L w := (Z.of_N (lin3b1_jump.LpN w)).
Lemma L4 w : 3*L w+1=p4 (S w).
Proof. rewrite lin3b1_jump.LpN_eq. pose proof (lin3e136_gap.p4_Lp w). lia. Qed.
Lemma L_low w v : (v<w)%nat -> 4*L v+1<=L w.
Proof. intro H. pose proof (lin3e216_room.compare_p4 (S (S v)) (S w) ltac:(lia)) as C. rewrite lin3e105_skel.p4S' in C. rewrite <-!L4 in C. lia. Qed.
Lemma clear_of ka w d : let S0:=p4 (P0K ka) in 2*S0+6<=L w ->
 (2*L w+S0+3<=d<=5*L w-(S0+3) \/ 5*L w+S0+3<=d<=8*L w-(S0+3)) -> lin3xs8_ladder.offEdge ka d.
Proof.
 intros S0 Hs H v _. fold S0. pose proof (lin3e111_conv.p4_pos (P0K ka)) as Sp. fold S0 in Sp. destruct (Nat.lt_trichotomy v w) as [C|[C|C]].
 - pose proof (L_low w v C). assert (0<=L v) by (apply N2Z.is_nonneg). clear - H H0 H1 Hs Sp. lia.
 - subst v. clear - H Hs Sp. lia.
 - pose proof (L_low v w C). clear - H H0 Hs Sp. lia.
Qed.
Definition windows : list (Z*Z) := [(421200,459998);(460084,460193);(460201,460310);(460318,460779);(460787,461248);(461255,463100)].
Section Level.
Variables n q : nat.
Local Notation k := (level n).
Local Notation XX := (p4 (2*PK k)).
Hypothesis K7 : (7<=k)%nat.
Lemma small : 0<p4 (P0K k) /\ 1000000*(p4 (P0K k)+3)<=XX.
Proof.
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _). assert (PKe:PK k=(2*P0K k+2)%nat) by reflexivity.
 pose proof (lin3e111_conv.p4_pos (P0K k)) as P. split;[exact P|].
 pose proof (lin3e216_room.compare_p4 (S (S (S (S (S (S (S (S (S (S (S (S (P0K k))))))))))))) (2*PK k) ltac:(lia)) as C. rewrite !lin3e105_skel.p4S' in C. lia.
Qed.
Lemma need_val : 80000*XX-XX<=1875*lin3xs8_ladder.need k<=80000*XX+XX.
Proof.
 destruct small as (P & S4). destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _). assert (PKe:PK k=(2*P0K k+2)%nat) by reflexivity.
 destruct (lin3w58_band.fzcl_m4 (2*PK k+2) ltac:(lia)) as (z & Ez & Bz).
 assert (V:Z.of_nat (PK k)<=p4 (P0K k)).
 { pose proof (lin3e707_cost.small_cost (P0K k) (PK k) ltac:(lia) ltac:(rewrite Nat.pow_2_r;nia)) as V. pose proof (lin3xs8_ladder.poly_BQ (PK k)). lia. }
 unfold lin3xs8_ladder.need,lin3e126_foldz.bneedG. rewrite lin3e0_fastphi.LpF_eq,Ez. replace (2*PK k+2-1)%nat with (S (2*PK k)) by lia.
 pose proof (L4 (S (2*PK k))) as E. rewrite !lin3e105_skel.p4S' in E. generalize dependent (lin3b1_jump.LpN (S (2*PK k))). intros. lia.
Qed.
Theorem window_clear lo hi : In (lo,hi) windows -> lin3xs8_sharp.hBand lo hi k q -> lin3xs8_grest.restClear n q.
Proof.
 intros I H. assert (W:421200<=lo /\ lo<=hi /\ hi<=463100) by (cbn [In windows] in I;repeat (destruct I as [I|I];[injection I as <- <-;lia|]);contradiction).
 destruct W as (W0 & W1 & W2). destruct (lin3xs8_sharp.sharp_rest n q lo hi W0 W1 W2 K7 H) as (_ & Rs). cbv zeta in Rs.
 destruct small as (P & S4). pose proof need_val as Nv.
 unfold lin3xs8_grest.restClear,lin3xs8_grest.restGap. cbv zeta. set (d:=lin3xs8_ladder.need k-Z.of_nat (lin3w59_word.restOf n q)).
 assert (Dv:(4*lo-1840017)*XX<=1875*d<=(4*hi-1839995)*XX) by (unfold d;clear - Rs Nv;lia). clear Rs Nv H. clearbody d.
 destruct (lin3e707_token.large_scale k ltac:(lia)) as (Big & _). assert (PKe:PK k=(2*P0K k+2)%nat) by reflexivity.
 assert (Low:forall w,(P0K k+2<=w)%nat -> 2*L (P0K k+2)<=2*L w).
 { intros w Hw. destruct (Nat.eq_dec w (P0K k+2)) as [->|Ne];[lia|]. pose proof (L_low w (P0K k+2)%nat ltac:(lia)). pose proof (N2Z.is_nonneg (lin3b1_jump.LpN (P0K k+2))). lia. }
 pose proof (L4 (2*PK k)) as E0. rewrite lin3e105_skel.p4S' in E0.
 pose proof (L4 (2*PK k-1)) as E1. replace (S (2*PK k-1)) with (2*PK k)%nat in E1 by lia.
 pose proof (L4 (2*PK k-2)) as E2. replace (S (2*PK k-2)) with (2*PK k-1)%nat in E2 by lia.
 assert (E3:XX=4*p4 (2*PK k-1)) by (replace (2*PK k)%nat with (S (2*PK k-1)) at 1 by lia;apply lin3e105_skel.p4S').
 pose proof (Low (2*PK k)%nat ltac:(lia)) as M0. pose proof (Low (2*PK k-1)%nat ltac:(lia)) as M1. pose proof (Low (2*PK k-2)%nat ltac:(lia)) as M2. clear Low.
 cbn [In windows] in I.
 destruct I as [I|[I|[I|[I|[I|[I|[]]]]]]];injection I as <- <-.
 - assert (Dn:d<= -(p4 (P0K k)+3)) by (clear - Dv S4 P;lia). split;[left;exact Dn|]. intros v _. pose proof (N2Z.is_nonneg (lin3b1_jump.LpN v)). clear - Dn H P. lia.
 - split;[right;clear - Dv S4 P E2 E3 M2;lia|]. apply (clear_of k (2*PK k-2));[clear - S4 P E2 E3;lia|]. left. clear - Dv S4 P E2 E3. lia.
 - split;[right;clear - Dv S4 P E2 E3 M2;lia|]. apply (clear_of k (2*PK k-2));[clear - S4 P E2 E3;lia|]. right. clear - Dv S4 P E2 E3. lia.
 - split;[right;clear - Dv S4 P E1 M1;lia|]. apply (clear_of k (2*PK k-1));[clear - S4 P E1;lia|]. left. clear - Dv S4 P E1. lia.
 - split;[right;clear - Dv S4 P E1 M1;lia|]. apply (clear_of k (2*PK k-1));[clear - S4 P E1;lia|]. right. clear - Dv S4 P E1. lia.
 - split;[right;clear - Dv S4 P E0 M0;lia|]. apply (clear_of k (2*PK k));[clear - S4 P E0;lia|]. left. clear - Dv S4 P E0. lia.
Qed.
Theorem window_facts lo hi : In (lo,hi) windows -> lin3xs8_sharp.hBand lo hi k q ->
 lin3e699_guard.lastTurn k=q /\ lin3e787_stop.chooseStop k q=lin3e787_stop.MergeFour /\ lin3w59_read.switchBand k q /\ lin3w59_word.collideAt n q.
Proof.
 intros I H. assert (W:421200<=lo /\ hi<=463100) by (cbn [In windows] in I;repeat (destruct I as [I|I];[injection I as <- <-;lia|]);contradiction).
 exact (lin3xs8_grest.short_facts n q K7 (lin3xs8_sharp.hband_short lo hi k q (proj1 W) (proj2 W) H) (window_clear lo hi I H)).
Qed.
End Level.
