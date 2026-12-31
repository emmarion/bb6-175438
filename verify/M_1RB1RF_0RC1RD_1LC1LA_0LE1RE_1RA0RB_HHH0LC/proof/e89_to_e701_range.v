(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3e16_lives lin3e36_deb lin3e82_word lin3s7_blk.
From L3 Require Import c4_to_e30_gen d0_to_e18_cycle d25_to_s5_absorb e12_to_e12_place e19_to_e29_pass e21_to_e196_balance e35_to_e702_origin
 e83_to_e105_model e89_to_e493_accept e93_to_e191_boundary e9_to_e16_pi lin3e93_sweep r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e89_climb.
Import lin3b1_jump lin3e35_kap lin3e9_unit lin3e12_place lin3e35_cst.
Notation KR_val := lin3e92_crossz.KRv_eq.
Lemma places_K ka s G (g' : nat) : (3 <= ka)%nat -> (s <= 2 * LpN (S (PK ka)))%N ->
  Z.of_N G = Z.of_N (bOf (S (PK ka)) s) + (8 * Z.of_N (LpN (PK ka)) - 3 * Z.of_nat (PK ka) - 4) + Z.of_nat g' ->
  Places (PK ka) s G (N.of_nat g').
Proof.
  intros Hk Hs E. split; [exact Hs|].
  rewrite E, (UK_K ka Hk). lia.
Qed.
End lin3e89_climb.

Module lin3e92_inv.
Import lin3b1_jump lin3e16_child lin3e35_kap lin3e36_deb List lin3e35_hcr lin3e36_res lin3e16_turn lin3e9_unit lin3e83_law lin3e89_arr lin3e35_cst
 lin3e89_climb lin3e35_wok lin3r_rules lin3t_round lin3k_phi lin3e78_old lin3e13_turn lin3e451_pairs lin3e93_sweep lin3e107_cfold lin3e92_crossz
 lin3e26_step lin3e36_ar ListNotations.
Local Open Scope Z_scope.
Section K.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Local Notation P0 := (P0K ka).
Lemma next_gap i : Z.of_N (GK ka (S i)) = 16 * Z.of_N (GK ka i) + dZK ka.
Proof. rewrite (GK_S ka Hk). unfold dZK. lia. Qed.
(* The value of the child that visit i leaves in front of the register of visit i+1. *)
Lemma child_value i : fits ka (S i) -> let Q := 29 * Z.of_N (GK ka i) + 2 * dZK ka - 3 * pK ka - 11 in
  3 <= Q /\ 2 * Q <= 5 * 4 ^ Z.of_nat (S P0).
Proof.
  intros F Q. pose proof (lZ ka Hk) as Hl. pose proof (o_sz ka _ Hk F) as Z.
  rewrite Nat2N.inj_succ, N.pow_succ_r', N2Z.inj_mul in Z.
  assert (E : Q = Qz (Z.of_N (lK ka)) (Z.of_N (WK ka)) (Z.of_N (16 ^ N.of_nat i)) (Z.of_N (Ai i))).
  { unfold Q, Qz, dZK, pK. rewrite (GKZ ka Hk), (dZ ka Hk), (PZ ka Hk). unfold Czz. ring. }
  rewrite E, (WWZ ka Hk). split.
  - apply Qz_pos; [exact Hl|lia|]. rewrite <- (GKZ ka Hk). lia.
  - exact (sz_q _ _ _ _ Hl (o_E1 ka i Hk) (o_AE ka i Hk) Z).
Qed.
(* A pair is popped and its child started. The two parts of the
   child's token, s and n, are used only through its fee and its value. The child settles in c cells: its fee and its gap fall by c alike. *)
Theorem pair_turn i : fits ka (S i) -> exists s n c : N,
  (s <= 2 * LpN (S (PK ka)))%N /\ Z.of_N c <= 4 * Z.of_nat (S (PK ka)) + 4 /\ 15 * (Z.of_N (bOf (S (PK ka)) s) + Z.of_N c - 4) = fee15 ka i /\
  Z.of_N (6 + 3 * s + n) = tok1 ka i /\
  forall l (g : nat) Z,
    ready (residual ka i 2 l) ([S0]^^(Z.to_nat (Z.of_nat g + Z.of_N c - 4 + room_at ka i)) *> Z) -[tm]->+
    cfgR l (N.to_nat n) (enc (phiO (S (PK ka)) (N.to_nat s))) (tc t1 *> [S0]^^g *> Z).
Proof.
  intro F. set (P := P0K ka). destruct (child_value i F) as [Q0 Q5]. fold P in Q5. pose proof (next_gap i) as Gi. pose proof (P0_ge ka Hk) as P9. fold P in P9.
  pose proof (strength_low ka i Hk) as Lo. assert (Q : PbK ka = S P) by reflexivity. pose proof (Z.pow_pos_nonneg 4 (Z.of_nat (S P)) ltac:(lia) ltac:(lia)) as PP.
  set (G := (3 * N.to_nat (GK ka i) + 9 * P + 29)%nat).
  destruct (list_wake ka (S i) G Hk F ltac:(unfold strength in Lo; fold P in Lo; unfold G; lia)) as (W & n & G' & Ok & (_ & LW & _ & EW) & N & _ & Wake).
  unfold lin3e82_word.Eh in EW. cbn [lin3e82_word.hv] in EW. unfold strength in EW. fold P in EW. rewrite Q in LW. destruct (lin3s7_blk.okG_blk W Ok) as (_ & Lt & HW). rewrite LW in Lt, HW.
  pose proof (lin3e29_pass.psiE_G (S P) W Ok LW) as EP. unfold pK in *. fold P in Q0, Q5.
  destruct (lin3e16_lives.child_lives P (lin3s7_blk.idx W) (N.of_nat G') ltac:(lia) Lt) as (s & inc & c & S1 & Cc & Run & V & C); [rewrite EP; unfold G in *; lia|rewrite EP; unfold G in *; lia|].
  assert (EQ : (2 * P + 3)%nat = S (PK ka)) by (unfold PK, P; lia). rewrite EQ in *.
  assert (V1 : 15 * (lin3r13_psi.psi (FO (S (PK ka)) tE) s + Z.of_N c) = fee15 ka i - 210 * Z.of_nat P - 525).
  { rewrite V, EP. unfold fee15, price_at, pK, FF. rewrite (fZ_pow ka Hk). fold P. unfold G in *. replace (lin3c1_entry.Ew W) with (29 * Z.of_N (GK ka i) + 2 * dZK ka - 3 * Z.of_nat P - 11 + Z.of_nat G') by lia. rewrite nat_N_Z, Nat2Z.inj_succ. ring. }
  assert (CW : cE (S P) (lin3s7_blk.idx W) = Z.of_nat (cl KE [] W)) by (unfold cE, phiEN; rewrite HW; unfold cl; cbn [isV lin3e82_word.rin lin3e82_word.tin kT tlen tc length]; rewrite Nat.add_0_r; reflexivity).
  pose proof (psiO_cells (S (PK ka)) s) as EC. pose proof (lin3e89_tokj.tok1_15 ka i Hk) as T. unfold tok15, pK in T. rewrite (fZ_pow ka Hk) in T. fold P in T.
  exists s, (inc + N.of_nat n)%N, c. split; [exact S1|]. split; [exact Cc|]. split; [|split].
  - change (S (PK ka)) with (S (2 * P + 2)) in *. rewrite (bOf_psi _ _ S1). change (S (2 * P + 2)) with (S (PK ka)) in *.
    rewrite (cQ_K ka Hk), (psiO_K ka Hk). change (Z.of_nat 0) with 0. change (Z.of_nat 4) with 4. rewrite <- EQ in *. lia.
  - destruct (list_push ka (S i) Hk F) as (_ & Wd & _). cbv zeta in Wd. fold P in Wd. rewrite CW in C. unfold FF in C. unfold G in *. lia.
  - intros l g Z. pose proof (U16_nonneg P) as U. pose proof (U16_K ka Hk) as EU. fold P in EU. pose proof (debc_K ka Hk) as D4. fold P in D4.
    replace (Z.to_nat (Z.of_nat g + Z.of_N c - 4 + room_at ka i)) with (2 * N.to_nat (GK ka i) + 9 * P + 25 + (debc P + Z.to_nat (U16 P - 4 + Z.of_N c) + g))%nat by (unfold room_at, pK; fold P; clear - U EU D4; lia).
    rewrite lin3d31_orbit.phiO_N.
    eapply progress_trans; [exact (list_ends ka i _ Hk ltac:(unfold fits in *; lia) _ Z)|]. fold P G.
    eapply evstep_progress_trans; [exact (Wake l _)|].
    specialize (Run l n (debc P + Z.to_nat (U16 P - 4 + Z.of_N c) + g)%nat g Z ltac:(clear - U; lia)). unfold phiEN in Run. rewrite HW, Nat2N.id in Run.
    replace (N.to_nat (inc + N.of_nat n)) with (N.to_nat inc + n)%nat by lia. exact Run.
Qed.
Definition expOK (i j : nat) : Prop := 0 <= 4 * Z.of_nat i - 6 - 8 * Z.of_nat (j - 2).
Definition remT (i j : nat) : Z := (KR (PK ka) + 6 - tokJ ka i j) / 3.
Lemma valOKh_exp i j : valOK ka i j -> expOK i j.
Proof. unfold valOK, expOK. lia. Qed.
Theorem tok_div3 i j : expOK i j -> 3 * remT i j = KR (PK ka) + 6 - tokJ ka i j.
Proof.
  intros He. unfold remT. rewrite KR_K by exact Hk.
  pose proof (lin3e105_model.tokJ_m12 ka i j ltac:(unfold expOK in He;lia)). lia.
Qed.
Theorem vv_tok i j : expOK i j -> vv (crK ka) (remT i j) = 17 * Yq ka i j * (5 * Bq ka - 1).
Proof.
  intros He. apply (register_value ka i j _ Hk He). rewrite <-(KR_val ka Hk).
  pose proof (tok_div3 i j He). lia.
Qed.
Lemma remT_resH i j : valOK ka i j -> atRoot ka (remT i j).
Proof.
  intros Hv. apply (rem_res ka i j _ Hk Hv). rewrite <-(KR_val ka Hk).
  pose proof (tok_div3 i j (valOKh_exp i j Hv)). lia.
Qed.
Lemma remT_range i j : expOK i j -> capK ka <= tokJ ka i j -> 6 <= remT i j <= AP (PK ka) + 1.
Proof.
  intros He Hc. apply (rem_range ka Hk (remT i j) (tokJ ka i j)); [pose proof (tok_div3 i j He); lia | exact Hc |].
  apply (tok_ub ka Hk); assumption.
Qed.
Lemma Yq_pos i j : expOK i j -> 0 < Yq ka i j.
Proof. intros He. destruct (Yq_form ka i j He) as (z & Ez & Hz). lia. Qed.
Lemma Yq_next i j : (2 <= j)%nat -> expOK i j -> Yq ka (i + 2) (S j) = 1021 * Yq ka i j.
Proof.
  intros Hj He. unfold expOK in He.
  pose proof (Yq_step ka (i+2) j Hj ltac:(lia)).
  pose proof (lin3e105_model.Yq_shift ka i j He). lia.
Qed.
End K.
Notation valOKh := lin3e92_crossz.valOK.
End lin3e92_inv.

Module lin3e115_e2.
Import lin3e83_law.
Local Open Scope Z_scope.
Lemma tok1_ge ka i : (3 <= ka)%nat -> lin3e78_old.fits ka (S i) -> 6 <= tok1 ka i.
Proof. intros K F. destruct (lin3e92_inv.pair_turn ka K i F) as (s & n & c & _ & _ & _ & Et & _). lia. Qed.
End lin3e115_e2.

Module lin3e701_range.
Import lin3e35_kap lin3e92_inv.
Definition deficit ka i j := 12*Z.of_nat (PK ka)+16+4*remT ka i j.
End lin3e701_range.
