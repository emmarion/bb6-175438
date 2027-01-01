(* The table of a level: size, factor and offset of every row. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require mass_growth register_jump register_state row_gaps row_price_bounds size_costs size_level word_block landing_residue row_price_level.
From L3 Require Import row_visit size_regular size_row register_size.

Module row_table.
Import register_jump row_gaps row_visit mass_growth size_level size_costs size_regular_level row_price_bounds size_row word_block.
Local Open Scope Z_scope.
Theorem res_nextL lam kap n m c : 0 < m -> (kap + (lam - 1) * c) mod m = 0 ->
  (kapLv lam kap n + (lamNext lam - 1) * (4 + CONL n + 10 * c)) mod m = 0.
Proof.
  intros Hm H. rewrite kapLv_form. apply Z.mod_divide in H; [|lia]. destruct H as [t Ht].
  apply Z.mod_divide; [lia|]. exists (spread lam * (10 * t)). rewrite <- Z.mul_assoc, <- (Z.mul_assoc 10), <- Ht. ring.
Qed.
Section K.
Variables ka j : nat.
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hj : (2 * S j <= PbK ka)%nat.
Let P := PK ka.
Let m := mZ j.
Let Hm : m = p4 (S j). Proof. reflexivity. Qed.
Let HjP : (S j <= S P)%nat. Proof. unfold P, PK, PbK in *. lia. Qed.
Theorem hres2_J : (kap2K ka + (lam2 - 1) * c2z ka) mod m = 0.
Proof.
  pose proof (kapLv_form 256 (crK ka) (PK ka) (c2z ka)) as EF. assert (EC:CONL (PL ka 0)=18*Z.of_nat (PL ka 0)+13-64*p4 (PL ka 0)) by reflexivity.
  change (spread 256) with 267911425 in EF. change (lamNext 256) with lam2 in EF. change (PL ka 0) with (PK ka) in EC.
  fold (kap2K ka) in EF. pose proof (P_u ka Hk) as EP. pose proof (uK_l ka ltac:(lia) : p4 ka = _) as El.
  destruct (p4_div (S j) (PK ka) ltac:(unfold PbK,PK in *; lia)) as [t E].
  assert (B : exists z, 2 * 2 ^ pK ka = z * m).
  { exists (2 ^ (Z.of_nat (PbK ka) - 2 * Z.of_nat (S j))). unfold pK. rewrite Hm, p4_eq, <- Z.pow_succ_r by lia.
    replace 4 with (2 ^ 2) by reflexivity. rewrite <- Z.pow_mul_r by lia. rewrite <- Z.pow_add_r by lia. f_equal. unfold PbK in *. lia. }
  destruct B as [z B]. apply Z.mod_divide; [pose proof (mZ_pos j); unfold m; lia|].
  exists (267911425 * (16320 * t + 10200 * z)).
  rewrite EF, EC. unfold c2z,crK. rewrite E. lia.
Qed.
End K.
Fixpoint lamT (i : nat) : Z := match i with O => lam2 | S i' => lamNext (lamT i') end.
Fixpoint kapT (ka i : nat) : Z := match i with O => kap2K ka | S i' => kapLv (lamT i') (kapT ka i') (PL ka (S i')) end.
(* The low price is an ordinary integer. On stepping to the next row
   the large term -64*4^P vanishes in every permitted window. Keep the
   short representative, shared by the landing and marker arguments. *)
Fixpoint cT (ka i : nat) : Z :=
  match i with
  | O => c2z ka
  | S j => 17 + 18 * Z.of_nat (PL ka (S j)) + 10 * cT ka j
  end.
Theorem res_tower ka j i : (3 <= ka)%nat -> (2 * S j <= PbK ka)%nat -> (kapT ka i + (lamT i - 1) * cT ka i) mod mZ j = 0.
Proof.
  intros Hk Hj. induction i as [|i IH]; [exact (hres2_J ka j Hk Hj)|].
  cbn [kapT lamT cT].
  pose proof (res_nextL _ _ (PL ka (S i)) _ _ (mZ_pos j) IH) as R.
  unfold CONL in R.
  assert (B : (S j <= PL ka (S i))%nat).
  { clear IH R. induction i as [|i I]; cbn [PL] in *; unfold Pnx,PK,PbK in *; lia. }
  destruct (p4_div _ _ B) as [q E]. change (p4 (S j)) with (mZ j) in E.
  rewrite E in R. apply Z.mod_divide in R; [|pose proof (mZ_pos j); lia].
  apply Z.mod_divide; [pose proof (mZ_pos j); lia|].
  destruct R as [w R]. exists (w + (lamNext (lamT i) - 1) * 64 * q). rewrite Z.mul_add_distr_r, <- R. ring.
Qed.
Lemma PL_mod4 ka i : exists t, Z.of_nat (PL ka (S i)) = 4 * t.
Proof. exists (Z.of_nat (PL ka i) + 2). cbn [PL]. unfold Pnx. lia. Qed.
Section Land.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Lemma lK_odd : exists t, Z.of_N (lK ka) = 4 * t + 1.
Proof. exists (Z.of_N (LpN (ka - 2))). unfold lK. replace (ka - 1)%nat with (S (ka - 2)) by lia. rewrite LpN_S. lia. Qed.
Theorem cT_mod4 i : cT ka i mod 4 = 3.
Proof.
  induction i as [|i IH].
  - cbn [cT]. unfold c2z. destruct lK_odd as [t Ht]. rewrite Ht.
    rewrite (p4_pred ka) by lia.
    replace (- (397 * (4 * p4 (ka - 1)) + (4 * t + 1) + 8)) with (3 + (- 397 * p4 (ka - 1) - t - 3) * 4) by ring.
    rewrite Z_mod_plus_full. reflexivity.
  - cbn [cT]. destruct (PL_mod4 ka i) as [t E]. rewrite E. lia.
Qed.
End Land.
Lemma res_auto mm l k c r : 0 < mm -> (mm | l) -> (k + (l - 1) * c) mod mm = 0 -> (l * r + k) mod mm = c mod mm.
Proof.
  intros Hm [t Ht] H. apply Z.mod_divide in H; [|lia]. destruct H as [s Hs].
  replace (l * r + k) with (c + (t * r - t * c + s) * mm) by (subst l; lia). apply Z_mod_plus_full.
Qed.
Export size_row(RegA, regA_PL).
Lemma pe_digit P : PEc P mod 4=0.
Proof. unfold PEc, fall_early.exitV. lia. Qed.
(* A row is its size, and the factor and the offset of one visit. The table lists the rows from the root on. *)
Record ldat : Type := Entry { dP:nat; dlam:Z; dkap:Z }.
Definition mkLd ka i := Entry (PL ka (S i)) (lamT i) (kapT ka i).
Definition dlo d := 9*Z.of_nat (dP d)+111.
Definition dD0 d := 12*Z.of_nat (dP d)+16.
Definition dM d := (p4 (dP d)-dD0 d)/4.
(* What every row satisfies: its size is regular, its factor is at least 50 and its offset is not negative. *)
Definition LvD d := size_row.RegA (dP d) /\ 50<=dlam d /\ 0<=dkap d.
Lemma dlo_pos d : 0<=dlo d. Proof. unfold dlo. lia. Qed.
Lemma row_cap d : 12*Z.of_nat (dP d)+16+4*dM d<=p4 (dP d). Proof. unfold dM,dD0. lia. Qed.
Local Open Scope nat_scope.
Definition root ka := mkLd ka 0.
Local Open Scope Z_scope.
Lemma lamT_ge : forall i, 50 <= lamT i.
Proof. induction i as [|i IH]; [unfold lamT, lam2; lia|]. change (lamT (S i)) with (lamNext (lamT i)). apply lamNext_ge. exact IH. Qed.
End row_table.

Module row_target.
Import row_price_bounds row_visit mass_growth size_level row_table size_costs row_gaps register_state.
Local Open Scope Z_scope.
Lemma lamT_S i : lamT (S i) = lamNext (lamT i). Proof. reflexivity. Qed.
Lemma kapT_S ka i : kapT ka (S i) = kapLv (lamT i) (kapT ka i) (PL ka (S i)). Proof. reflexivity. Qed.
Lemma Hj9 ka : (2 * S (ka + 9) <= PbK ka)%nat.
Proof. unfold PbK, P0K, lK. pose proof (LpN_lin (ka - 1)). lia. Qed.
Definition speed i := (8*2^i)%nat.
Lemma scale_fours i : (p4 (speed i) | lamT i).
Proof.
 induction i as [|i IH].
 - exists 1042441. reflexivity.
 - rewrite lamT_S. destruct IH as [q Q].
   replace (speed (S i)) with (speed i+speed i)%nat by (unfold speed;rewrite Nat.pow_succ_r by lia;lia).
   rewrite p4plus.
   exists ((q*muL (lamT i))^2). unfold lamNext. rewrite Q. ring.
Qed.
Lemma lam_four i : (4 | lamT i).
Proof.
 refine (Z.divide_trans 4 _ _ _ (scale_fours i)).
 assert (H:(1<=speed i)%nat) by (pose proof (Nat.pow_nonzero 2 i ltac:(lia));unfold speed;lia).
 replace (speed i) with (S (speed i-1)) at 1 by lia.
 rewrite fourS. apply Z.divide_factor_l.
Qed.
Lemma tier_residue k i : (3<=k)%nat ->
 forall x,((lamT i*x+kapT k i) mod 4=3)%Z.
Proof.
 intros K x.
 rewrite (res_auto 4 _ _ (cT k i) x ltac:(lia) (lam_four i)).
 - exact (cT_mod4 k ltac:(lia) i).
 - apply (res_tower k 0 i ltac:(lia)). pose proof (Hj9 k);lia.
Qed.
Lemma scale_age i t h :
 (S h<=speed i*t)%nat -> (mZ h | lamT i^Z.of_nat t).
Proof.
 intro H. destruct (scale_fours i) as [q E].
 rewrite E,p4_eq,Z.pow_mul_l,<-Z.pow_mul_r,<-Nat2Z.inj_mul by lia.
 apply Z.divide_mul_r. unfold mZ. rewrite p4_eq. apply size_costs.pow_divide. lia.
Qed.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Lemma og_digit P : (P mod 4=0)%nat ->
 OGc P mod 4=2.
Proof.
 intro D. pose proof (pe_digit P). pose proof (OG_PE P).
 apply (f_equal Z.of_nat) in D. rewrite Nat2Z.inj_mod in D. lia.
Qed.
End row_target.
