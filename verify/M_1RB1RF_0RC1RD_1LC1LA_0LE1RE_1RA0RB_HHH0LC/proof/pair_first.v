(* The number of pairs of a level, and how the start of a level opens its first pair. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require fall_early_word token_formula.
From L3 Require Import row_visit.
Import ListNotations.
Import register_state raw_register register_round size_level list_read machine_rules sweep_tape sweep_round row_visit register_jump register_cost
 child_behind_parent register_end fall_early_word tape_walk.
Local Open Scope Z_scope.
(* The list of a level: from gap 0, or from gap 1 on a line, to the last one. *)
Definition cntA (m : nat) (irr : bool) : nat := (S (size_level.listEnd (S m + 2)) - (if irr then 1 else 0))%nat.
Lemma cnt_long m irr : (12 * (S m + 2) + 2 <= cntA m irr)%nat.
Proof. pose proof (list_read.list_long (S m + 2) ltac:(lia)). unfold cntA. destruct irr; lia. Qed.
(* A regular entrance counts one extra visit at odd m. This leaves just
   the number of complete pairs of levels to add back to the count. *)
Lemma cnt_half m : (cntA m false + m / 2 = 92 * Lp m + 27)%nat.
Proof.
  pose proof (list_read.strip_length (S m + 2) ltac:(lia)) as K. unfold size_level.P0K, size_level.lK in K.
  replace (S m + 2 - 1)%nat with (S (S m)) in K by lia. rewrite !word_block.LpN_S, register_jump.LpN_eq in K.
  rewrite list_read.even_level in K.
  unfold cntA. pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)).
  destruct (Nat.even m) eqn:E; cbn [negb] in K.
  - apply Nat.even_spec in E. destruct E as [h Eh]. lia.
  - assert (O : Nat.odd m = true) by (unfold Nat.odd; rewrite E; reflexivity).
    apply Nat.odd_spec in O. destruct O as [h Eh]. lia.
Qed.
Lemma irr_less m : cntA m false = S (cntA m true).
Proof. pose proof (cnt_long m true). unfold cntA in *. lia. Qed.
Lemma cnt_par m : Nat.even (cntA m false) = Nat.leb 2 (m mod 4).
Proof.
  pose proof (cnt_half m).
  pose proof (Nat.div_mod_eq m 2). pose proof (Nat.mod_upper_bound m 2 ltac:(lia)).
  pose proof (Nat.div_mod_eq m 4). pose proof (Nat.mod_upper_bound m 4 ltac:(lia)).
  symmetry. destruct (Nat.even (cntA m false)) eqn:E.
  - apply Nat.even_spec in E. destruct E as [h Eh]. apply Nat.leb_le. lia.
  - assert (O : Nat.odd (cntA m false) = true) by (unfold Nat.odd; rewrite E; reflexivity).
    apply Nat.odd_spec in O. destruct O as [h Eh]. apply Nat.leb_gt. lia.
Qed.
Theorem first_room ka i : (3 <= ka)%nat -> (i <= 12 * ka)%nat ->
  64*Z.of_nat (P0K ka)+100 <= strength ka i /\
  64*strength ka i + 1024*Z.of_nat (P0K ka)+1024 <= p4 (S (P0K ka)).
Proof.
  intros H I. pose proof (strength_low ka i H) as Low. split; [unfold PbK in Low; lia|]. rewrite A_square. unfold strength. rewrite (PZ ka).
  pose proof (GK_room ka i 2 H (early_fits ka (i + 2) H ltac:(lia))) as R. cbv zeta in R. change (16 ^ Z.of_nat 2) with 256 in R.
  pose proof (A_u ka). pose proof (uK_l ka ltac:(lia)). pose proof (lZ ka H). pose proof (Z.mul_le_mono_nonneg_r 32768 (2 ^ pK ka) (2 ^ pK ka) ltac:(lia) ltac:(lia)). lia.
Qed.
Local Open Scope nat_scope.
Definition obstruction p y r := WOv (S p) *> [S0]^^y *> r.
(* A register without a head digit meets a frozen word. The row that it leaves encodes the next one, including its carry. *)
Theorem collision q V B p x G n :
 Rep (KE,[],q,V) x G -> n+clS (KE,[],q,V) x+N.to_nat G=B ->
 (0<=V)%Z -> 1<=p ->
 exists st, Row q 1 (2*p4 (S q)-4-2*V)%Z (Z.of_nat (B+7)) st /\
 forall l y r, debc p<=y ->
 cfgS (KE,[],q,V) x l n ([S0]^^(N.to_nat G) *> obstruction p y r) -[tm]->+
 launch p (ls l st) (y-debc p) r.
Proof.
 intros (_ & Q & M4 & (_ & L & I) & HV) M A P. unfold whole in M4,HV. cbn [length] in L,M4,HV. rewrite Nat.add_0_r in L. rewrite Z.add_0_r in M4,HV.
 destruct (push p (dig KE x) (N.to_nat G) n q 1 P I L Q ltac:(change (2*digit_sum.fs (dig KE x))%Z with (val KE x);rewrite HV;exact M4)
   ltac:(change (2*digit_sum.fs (dig KE x))%Z with (val KE x);lia)) as (Rw & Go).
 exists (block (dig KE x) (N.to_nat G) n). split.
 - change (2*digit_sum.fs (dig KE x))%Z with (val KE x) in Rw. rewrite L,<-(Nat.add_0_r (2*q+1)),(pow_dig q 0 ltac:(lia)) in Rw. rewrite fourS. unfold clS in M. cbn [kindS isV digit_repair.digit_repair.tipD kT tlen tc length] in M. rewrite rl_enc in M. cbn [dsum length] in M.
   unfold dig in *. cbn [isV digit_repair.digit_repair.bodyD] in *. match type of Rw with Row _ _ ?v ?b _ => replace (2*(4*p4 q)-4-2*V)%Z with v by lia;replace (Z.of_nat (B+7)) with b by lia end. exact Rw.
 - intros l y r Y. unfold launch,obstruction. replace y with (debc p+(y-debc p)) at 1 by lia. rewrite register_jump.zeros_add. exact (Go l _).
Qed.
(* The word that the head leaves on the left when it opens a pair of width p: a row of digits, with a value V near the lower end of
   its range, and a count. *)
Definition opening_data p st := exists V B, (0<V<=p4 (p-2))%Z /\ Row (S p) 1 (2*p4 (S (S p))-4-2*V)%Z B st /\ (B<=p4 (S (S p)))%Z.
(* The first block of a pair overflows. The second one wakes in front of the word that this leaves. *)
Theorem open_pair ka i : 3<=ka -> i<12*ka ->
 let p:=P0K ka in exists st G, opening_data p st /\ first_gap p G /\
 forall l r, ready (residual ka i 2 l) ([S0]^^(6*Lp p) *> r) -[tm]->+ launch p (ls l st) G r.
Proof.
 intros H I p. pose proof (fun g=>list_ends ka i g H (list_read.early_fits ka i H ltac:(lia))) as Ends. cbv zeta in Ends.
 pose proof (GK_low ka H i) as L0. destruct (Z_of_nat_complete (GK ka i) ltac:(lia)) as (a & Ea). rewrite Ea,Nat2Z.id in Ends. remember (3*a+9*P0K ka+29) as g eqn:Eg.
 pose proof (first_room ka i H ltac:(lia)) as A. pose proof (first_room ka (S i) H ltac:(lia)) as A1. pose proof (GK_S ka i) as Next. pose proof (dK_pos ka H) as D0.
 assert (P:3<=P0K ka) by (pose proof (PZ ka);pose proof (lZ ka H);lia).
 pose proof (p4plus 3 (P0K ka-2)) as Low. replace (3+(P0K ka-2)) with (S (P0K ka)) in Low by lia. change (p4 3) with 64%Z in Low.
 pose proof (list_read.early_fits ka (S i) H ltac:(lia)) as F1.
 destruct (proj2 (list_wake ka (S i) H F1) (N.of_nat g) ltac:(unfold strength,PbK in *;lia)) as (x & n & G' & R & GG & N & Wake).
 replace (strength ka (S i)-4+4-Z.of_N (N.of_nat g))%Z with (strength ka (S i)-Z.of_nat g)%Z in * by lia. rewrite Nat2N.id in Wake.
 set (V:=(strength ka (S i)-Z.of_nat g)%Z) in *. assert (V0:(0<V<=p4 (P0K ka-2))%Z) by (unfold V,strength in *;lia).
 destruct (collision (PbK ka) V _ (P0K ka) x G' n R eq_refl ltac:(lia) ltac:(lia)) as (st & D & C).
 pose proof (Lp_Z p) as Lz. fold p in A,A1,P,Low. set (G:=6*Lp p-(2*a+9*p+29)). unfold strength in A,A1. fold p in A,A1.
 exists st,G. split;[|split].
 - do 2 eexists. split;[exact V0|]. split;[exact D|]. fold p. rewrite fourS. unfold PbK in N |- *. fold p in N |- *. lia.
 - unfold first_gap,G. lia.
 - intros l r. replace (6*Lp p) with (2*a+9*P0K ka+25+(4+G)) by (unfold G;fold p;lia).
   eapply progress_trans;[exact (Ends _ _ r)|].
   eapply evstep_progress_trans;[exact (Wake l _)|].
   pose proof (child_cost.debc_K ka H) as D4. specialize (C l (4+G) r ltac:(lia)). rewrite D4 in C. replace (4+G-4) with G in C by lia. exact C.
Qed.
Definition wide p := 2*p+1.
Definition input ka i u l r :=
 row_visit.ready (residual ka i 2 l) ([S0]^^(u-2) *> mk6 *> r).
Definition tsize p := 3+(S p+S (2*p+3)).
