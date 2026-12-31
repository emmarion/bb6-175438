(* 4 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e29_to_e55_aoff c4_to_e30_gen d0_to_e18_cycle d25_to_s5_absorb e136_to_e608_balance e22_to_e57_ev e35_to_e702_origin
 e50_to_e54_e3end e54_to_e90_res e93_to_e191_boundary lin3c1_entry lin3e82_word lin3e93_sweep r_to_t_count.
From L3 Require lin3e36_ar lin3e36_deb.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e36_res.
Import lin3e19_can lin3e35_kap lin3e35_hcr lin3e36_ar.
Local Open Scope N_scope.
Notation WK ka := (2 ^ N.of_nat (PbK ka)).
Definition uK (ka : nat) : N := 4 ^ N.of_nat ka.
Definition cK (ka : nat) : N := 348 + 120 * uK ka.
Fixpoint Pat (d : N) (k : nat) : N := match k with O => 0 | S k' => 16 * Pat d k' + d end.
Definition Ai := Pat 3.
Definition GK (ka i : nat) : N := 2 * cK ka * WK ka * 16 ^ N.of_nat i + cK ka * Ai i + 61 - (2 * WK ka + 29 * lK ka).
Lemma pow4_2 a : p4 a = 2 ^ N.of_nat (2 * a).
Proof. replace 4 with (N.pow 2 2) at 1 by reflexivity. rewrite <- N.pow_mul_r. f_equal. lia. Qed.
Notation p16 k := (16 ^ N.of_nat k).
Lemma p16_S k : p16 (S k) = 16 * p16 k.
Proof. rewrite Nat2N.inj_succ, N.pow_succ_r'. reflexivity. Qed.
Lemma Pat_eq d k : 15 * Pat d k + d = d * p16 k.
Proof. induction k as [|k IH]; [cbn; lia|]. cbn [Pat]. rewrite p16_S. lia. Qed.
Lemma Ai_5 i : 5 * Ai i + 1 = p16 i.
Proof. unfold Ai. pose proof (Pat_eq 3 i). lia. Qed.
Section Kappa.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Let P := P0K ka.
Let l := Z.of_N (lK ka).
Let W := Z.of_N (WK ka).
Lemma lK_lin : 4 * N.of_nat ka <= lK ka + 3.
Proof. unfold lK. pose proof (LpN_lin (ka - 1)). lia. Qed.
Lemma Pb_val : N.of_nat (PbK ka) = 23 * lK ka + 5.
Proof. unfold PbK, P0K. lia. Qed.
Lemma W_sq : p4 (PbK ka) = WK ka * WK ka.
Proof. rewrite pow4_2, <- N.pow_add_r. f_equal. lia. Qed.
Lemma W_sz x : (4 * x + 2 * ka + 8 <= PbK ka)%nat -> 256 * (uK ka * 16 ^ N.of_nat x) <= WK ka.
Proof.
  intro H. unfold uK. rewrite lin3e22_stop.p16_p4, !pow4_2. change 256 with (2 ^ 8). rewrite <- !N.pow_add_r.
  apply N.pow_le_mono_r; lia.
Qed.
Lemma u_W : uK ka <= WK ka.
Proof.
  pose proof Pb_val as E. pose proof lK_lin as L. unfold uK. rewrite pow4_2. apply N.pow_le_mono_r; lia.
Qed.
Lemma uZ : Z.of_N (uK ka) = (3 * l + 1)%Z.
Proof. unfold uK, l. rewrite <- (lK_4 ka ltac:(lia)). lia. Qed.
Lemma lZ : (21 <= l)%Z.
Proof. unfold l, lK. pose proof (lin3e35_cst.LpN_ge21 (ka - 1) ltac:(lia)). lia. Qed.
Lemma PZ : Z.of_nat P = (23 * l + 4)%Z.
Proof. unfold P, P0K, l. lia. Qed.
Lemma WWZ : (4 ^ Z.of_nat (S P) = W * W)%Z.
Proof. unfold W. rewrite <- N2Z.inj_mul, <- W_sq, lin3e19_can.p4_NZ. reflexivity. Qed.
Lemma dZ : Z.of_N (dK ka) = dz l W.
Proof.
  rewrite dK_Z. unfold dz, W. rewrite N2Z.inj_pow, nat_N_Z. change (Z.of_N 2) with 2%Z.
  rewrite (lK_Z ka ltac:(lia)). reflexivity.
Qed.
Lemma cZ : Z.of_N (cK ka) = cz l.
Proof. unfold cK, cz. rewrite N2Z.inj_add, N2Z.inj_mul, uZ. reflexivity. Qed.
Lemma WuZ : (3 * l + 1 <= W)%Z.
Proof. rewrite <- uZ. unfold W. pose proof u_W. lia. Qed.
Lemma GKZ i : Z.of_N (GK ka i) = Gz l W (Z.of_N (16 ^ N.of_nat i)) (Z.of_N (Ai i)).
Proof.
  assert (HE : (1 <= Z.of_N (16 ^ N.of_nat i))%Z) by (pose proof (N.pow_nonzero 16 (N.of_nat i) ltac:(lia)); lia).
  pose proof (Gz_pos l W _ (Z.of_N (Ai i)) lZ HE ltac:(lia) WuZ) as HG.
  unfold GK. unfold Gz in *. rewrite <- cZ in *. unfold W, l in *.
  rewrite N2Z.inj_sub; [rewrite !N2Z.inj_add, !N2Z.inj_mul; change (Z.of_N 2) with 2%Z; change (Z.of_N 29) with 29%Z; change (Z.of_N 61) with 61%Z; lia|].
  apply N2Z.inj_le. rewrite !N2Z.inj_add, !N2Z.inj_mul. change (Z.of_N 2) with 2%Z. change (Z.of_N 29) with 29%Z. change (Z.of_N 61) with 61%Z. lia.
Qed.
Lemma GK_S i : GK ka (S i) = 16 * GK ka i + dK ka.
Proof.
  apply N2Z.inj. rewrite N2Z.inj_add, N2Z.inj_mul, !GKZ, dZ. change (Z.of_N 16) with 16%Z. rewrite Gz_step. cbn [Ai Pat].
  rewrite Nat2N.inj_succ, N.pow_succ_r', N2Z.inj_add, !N2Z.inj_mul. reflexivity.
Qed.
End Kappa.
End lin3e36_res.

Module lin3e78_old.
Import lin3b1_jump lin3s7_blk lin3e35_kap lin3e36_ar lin3e36_res.
Local Open Scope Z_scope. Local Open Scope N_scope.


(* At width m all terms containing 4^ka vanish. For the smallest
   widths m = j+1. Otherwise j <= 2*m+2. *)

(* The gap i of the list fits in front of the register. *)
Definition fits ka i : Prop := (4*i + 2*ka + 8 <= PbK ka)%nat.
Lemma early_fits ka i : (3 <= ka)%nat -> (i <= 12 * ka + 2)%nat -> fits ka i.
Proof. intros K I. pose proof (Pb_val ka K). pose proof (lK_lin ka K). unfold fits. lia. Qed.
Lemma fits_iff ka i : (3 <= ka)%nat -> fits ka i <-> (i <= listEnd ka)%nat.
Proof.
  intro K. pose proof (Pb_val ka K). pose proof (lK_lin ka K). unfold fits, listEnd, PbK in *.
  pose proof (Nat.div_mod_eq (P0K ka - 2*ka - 7) 4). pose proof (Nat.mod_upper_bound (P0K ka - 2*ka - 7) 4 ltac:(lia)). lia.
Qed.
Lemma last_fits ka : (3 <= ka)%nat -> fits ka (listEnd ka).
Proof. intro K. exact (proj2 (fits_iff ka _ K) (le_n _)). Qed.
Lemma list_long ka : (3 <= ka)%nat -> (12 * ka + 2 <= listEnd ka)%nat.
Proof. intro K. exact (proj1 (fits_iff ka _ K) (early_fits ka _ K (le_n _))). Qed.
(* The strip has four places for each gap; what is left over depends only on the parity. *)
Lemma strip_length ka : (3 <= ka)%nat -> P0K ka = (4*listEnd ka + 2*ka + (if Nat.even ka then 7 else 9))%nat.
Proof.
  intro K. pose proof (list_long ka K). unfold listEnd in *. unfold P0K, lK in *. replace (ka - 1)%nat with (S (ka - 2)) in * by lia. rewrite LpN_S in *.
  set (x := N.to_nat (23 * (4 * LpN (ka - 2) + 1) + 4)) in *.
  assert (X : x = (92 * N.to_nat (LpN (ka - 2)) + 27)%nat) by (unfold x; lia).
  pose proof (Nat.div_mod_eq (x - 2*ka - 7) 4). pose proof (Nat.mod_upper_bound (x - 2*ka - 7) 4 ltac:(lia)).
  destruct (Nat.even ka) eqn:E.
  - apply Nat.even_spec in E as [h E]. lia.
  - assert (O : Nat.odd ka = true) by (unfold Nat.odd; rewrite E; reflexivity). apply Nat.odd_spec in O as [h O]. lia.
Qed.
Lemma even_level m : Nat.even (S m + 2) = negb (Nat.even m).
Proof. rewrite Nat.add_comm. cbn [Nat.add]. rewrite !Nat.even_succ, Nat.odd_succ, Nat.even_succ. reflexivity. Qed.
Section Old.
Variables (ka i : nat).
Hypothesis Hk : (3 <= ka)%nat.
Let P := P0K ka.
Let l := Z.of_N (lK ka).
Let W := Z.of_N (WK ka).
Let E := Z.of_N (16 ^ N.of_nat i).
Let A := Z.of_N (Ai i).
Hypothesis Hi : fits ka i.
Lemma o_AE : (5 * A + 1 = E)%Z.
Proof. unfold A, E. rewrite <- (Ai_5 i). lia. Qed.
Lemma o_E1 : (1 <= E)%Z.
Proof. unfold E. pose proof (N.pow_nonzero 16 (N.of_nat i) ltac:(lia)). lia. Qed.
Lemma o_sz : (256 * ((3 * l + 1) * E) <= W)%Z.
Proof.
  pose proof (Pb_val ka Hk) as EP. pose proof (lK_lin ka Hk) as L.
  pose proof (W_sz ka Hk i Hi) as X. unfold l, W, E. rewrite <- (uZ ka Hk). lia.
Qed.
End Old.
Lemma GK_top ka i : (3 <= ka)%nat -> fits ka i -> (Z.of_N (GK ka i) <= 2 * 4 ^ Z.of_nat (S (P0K ka)) - 3 * Z.of_nat (P0K ka) - 11)%Z.
Proof.
  intros K F. rewrite (GKZ ka K), (WWZ ka K), (PZ ka K). apply sz_gmax; [exact (lZ ka K)|exact (o_E1 ka i K)|exact (o_AE ka i K)|exact (o_sz ka i K F)].
Qed.
End lin3e78_old.

Module lin3e451_pairs.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3s7_blk lin3e90_pair lin3e82_word lin3e16_child lin3m2_ahalf lin3c1_entry
 lin3e13_turn lin3e35_kap lin3e36_ar lin3e36_res lin3e35_cst lin3e78_old lin3e93_sweep lin3e107_cfold lin3e136_gap lin3e55_aoff.
Local Open Scope Z_scope.
(* The block of the gap i: its digits, the count in front of them, both on the stack, and the value that the woken register has with the cells it takes. *)
Definition blockD ka i : list nat := let '(h, U) := pushed [0%nat] (N.to_nat (GK ka i)) (wFresh (P0K ka)) in h ++ dg U.
Definition blockN ka i : nat := (3 + (3 * lin3e93_hd0.reads (N.to_nat (GK ka i) / 4) (wFresh (P0K ka)) + 2))%nat.
Definition chk ka i : list nat := stk (1%nat :: blockD ka i) ++ [0%nat; blockN ka i].
Definition strength ka i : Z := 2 * Z.of_N (GK ka i) + 6 * Z.of_nat (P0K ka) + 18.
Lemma strength_low ka i : (3 <= ka)%nat -> 64 * Z.of_nat (PbK ka) + 100 <= strength ka i.
Proof.
  intro K. unfold strength. rewrite (GKZ ka K). pose proof (lZ ka K). pose proof (WuZ ka K) as W. pose proof (PZ ka K) as P.
  pose proof (o_E1 ka i K) as E1. pose proof (o_AE ka i K) as A. unfold PbK. unfold Gz, cz. nia.
Qed.
(* The block that the register leaves for the gap i: its value, its width, and the way it is made. *)
Theorem list_push ka i : (3 <= ka)%nat -> fits ka i -> let P := P0K ka in
  Row (S P) 0 (strength ka i) (blockD ka i) /\ Z.of_nat (kc (chk ka i)) = Z.of_N (GK ka i) + 7 * Z.of_nat P + 21 /\
  forall l r, cfgR l 2 (enc (phiO P (2 * Lp P - 2))) ([S0]^^(N.to_nat (GK ka i)) *> WOv (S P) *> [S0]^^(debc P) *> r) -[tm]->+
    cfgR (ls l (chk ka i)) 2 (enc (phiO P (2 * Lp P - 2))) r.
Proof.
  intros K F P. unfold blockD, chk, blockD, blockN. set (G := N.to_nat (GK ka i)). fold P.
  assert (P1 : (1 <= P)%nat) by (unfold P, P0K; lia).
  destruct (fresh_word P P1) as (Code & _ & _ & L & _ & E).
  assert (C : Z.of_N (cellsW (wFresh P)) = Z.of_nat P + 1).
  { pose proof (kap3_P0K ka K) as K3. fold P in K3. unfold kapG in K3. unfold wFresh. rewrite K3. lia. }
  pose proof (GK_top ka i K F) as Top. fold P in Top.
  assert (V : lin3e82_word.Eh [0%nat] (wFresh P) - Z.of_nat G = Ew (wFresh P) - Z.of_N (GK ka i)) by (unfold lin3e82_word.Eh, G; cbn [hv]; lia).
  pose proof (push P [0%nat] (wFresh P) G P1 eq_refl ltac:(intros Z0; rewrite Z0 in L; cbn in L; lia) ltac:(rewrite L; cbn [length]; lia)) as Q.
  destruct (pushed [0%nat] G (wFresh P)) as [Hd U]. destruct Q as (O & LH & LU & EU & CU & Run). cbn [length hv] in LH, CU. rewrite L in LU.
  split; [|split].
  - replace (strength ka i) with (2 * 4 ^ Z.of_nat (length U) - 4 - 2 * (lin3e82_word.Eh [0%nat] (wFresh P) - Z.of_nat G)) by (rewrite V, LU; unfold strength; fold P; lia).
    apply row_of; [exact O|lia|lia|lia|rewrite V, LH, LU; lia|exact EU].
  - rewrite (kc_left Hd U _ O), LH, LU. unfold G in *. lia.
  - intros l r. pose proof (Run l 2%nat r) as X. unfold regP in X. rewrite Code in *. exact X.
Qed.
(* In front of a wide gap a block becomes a register again. Its value less the gap and the count of all cells are known, the cells it takes are not. *)
Theorem list_wake ka i G : (3 <= ka)%nat -> fits ka i -> (24 * PbK ka + 32 <= G)%nat -> exists Z n G',
  okG Z /\ lin3e93_sweep.Rep (KE, [], PbK ka, strength ka i - Z.of_nat G) Z (N.of_nat G') /\
  (S (n + cl KE [] Z + G') = kc (chk ka i) + G)%nat /\ (G <= G' + (24 * PbK ka + 32))%nat /\
  forall l r, ready (ls l (chk ka i)) ([S0]^^G *> r) -[tm]->* cfgR l n (regP [] Z) ([S0]^^G' *> r).
Proof.
  intros K F HG. destruct (list_push ka i K F) as (R & _ & _). fold (PbK ka) in R.
  destruct (wake (PbK ka) 0 _ _ (blockN ka i) ltac:(unfold PbK; lia) (Nat.le_0_l _) R ltac:(pose proof (strength_low ka i K); lia))
    as (Hd & Z & c & n & _ & LH & Ok & LZ & E & C & Cn & Run). destruct Hd; [|discriminate LH].
  exists Z, n, (G - c)%nat. split; [exact Ok|]. split; [|split; [|split; [lia|]]].
  - split; [intros ->; cbn in LZ; unfold PbK in LZ; lia|]. split; [exact LZ|]. split; [reflexivity|]. lia.
  - fold (chk ka i) in Cn. unfold cl. cbn [isV rin tin kT tlen tc length]. lia.
  - intros l r. replace G with (c + (G - c))%nat at 1 by lia. rewrite zeros_add. exact (Run l _).
Qed.
(* A block that wakes in front of a wide gap overflows. What it leaves depends only on the gap that made it. *)
Theorem list_ends ka i g : (3 <= ka)%nat -> fits ka i -> forall l r, let P := P0K ka in let G := N.to_nat (GK ka i) in
  ready (ls l (chk ka i)) ([S0]^^(2 * G + 9 * P + 25 + g) *> r) -[tm]->+ ready l ([S0]^^(3 * G + 9 * P + 29) *> WOv (S P) *> [S0]^^g *> r).
Proof.
  intros K F l r P G. pose proof (strength_low ka i K) as Lo. assert (Q : PbK ka = S P) by reflexivity.
  destruct (list_wake ka i (2 * G + 9 * P + 25 + g) K F ltac:(unfold strength in Lo; lia)) as (Z & n & G' & _ & R & N & B & Run).
  pose proof (kap1_PbK ka K) as K1. unfold kapG in K1. destruct (list_push ka i K F) as (_ & Wd & _).
  assert (Gz : lin3e136_frz.gfrz (PbK ka) (strength ka i - Z.of_nat (2 * G + 9 * P + 25 + g)) = Z.of_nat g).
  { unfold lin3e136_frz.gfrz. rewrite lin3e136_frz.cwx_kap. unfold kapG.
    change (PbK ka) with (S (P0K ka)) at 2 3. rewrite K1. unfold strength, G. rewrite Q. unfold P. lia. }
  destruct (lin3e136_frz.freeze KE (PbK ka) _ Z (N.of_nat G') ltac:(cbn [isV]; unfold PbK, P0K; lia) R ltac:(lia) ltac:(rewrite Gz; lia) l [] n r) as (X & End & C).
  eapply evstep_progress_trans; [exact (Run l r)|]. rewrite Gz, Nat2N.id, Nat2Z.id in End.
  replace X with (S (3 * G + 9 * P + 29)) in End by (cbn [tofs] in C; unfold strength, G in *; rewrite Q in C; unfold P in *; lia).
  rewrite ready_zeros in End. unfold lin3e136_frz.freeze_tape in End. cbn [isV kT tc] in End. replace (PbK ka - 1)%nat with P in End by lia.
  unfold WOv. rewrite Str_app_assoc, <- rs_flat, (lin3e58_eb.wov_fzB P _ ltac:(unfold P, P0K; lia)). exact End.
Qed.
Local Open Scope nat_scope.
(* The r blocks from the index a on, left of l, and all blocks from a to the end of the list. *)
Definition residual ka a r l := fold_right (fun i L => ls L (chk ka i)) l (seq a r).
Definition leftFrom ka a l := residual ka a (S (listEnd ka)-a) l.
Lemma residual_app ka a p q l : residual ka a (p + q) l = residual ka a p (residual ka (a + p) q l).
Proof. unfold residual. rewrite seq_app, fold_right_app. reflexivity. Qed.
(* The register writes one block for every gap of the list. *)
Theorem visit_loop ka a j : 3 <= ka -> a+j <= S (listEnd ka) -> forall l R, let P := P0K ka in
  cfgR l 2 (enc (phiO P (2 * Lp P - 2))) (lin3e16_res.memR P 4 (map (fun i => N.to_nat (GK ka i)) (rev (seq a j))) R) -[tm]->*
  cfgR (residual ka a j l) 2 (enc (phiO P (2 * Lp P - 2))) R.
Proof.
  intros K. induction j as [|j IH]; intros A l R P; [apply evstep_refl|].
  rewrite seq_S, rev_app_distr. cbn [rev app map lin3e16_res.memR]. replace (S j) with (j + 1) by lia. rewrite residual_app.
  destruct (list_push ka (a + j) K (proj2 (fits_iff ka (a + j) K) ltac:(lia))) as (_ & _ & Go). fold P in Go.
  pose proof (lin3e36_deb.debc_K ka K) as D4. fold P in D4. rewrite D4 in Go.
  set (Rest := lin3e16_res.memR P 4 _ R). specialize (Go l Rest). rewrite WOv_D7 in Go.
  eapply evstep_trans; [exact (progress_evstep _ _ _ Go)|exact (IH ltac:(lia) _ R)].
Qed.
Lemma left_end ka a n l : a+n=S (listEnd ka) -> leftFrom ka a l=residual ka a n l.
Proof. intro E. unfold leftFrom. f_equal. lia. Qed.
Lemma left_split ka a n l : a+n<=S (listEnd ka) -> leftFrom ka a l=residual ka a n (leftFrom ka (a+n) l).
Proof. intro E. unfold leftFrom. rewrite <-residual_app. f_equal. lia. Qed.
(* Every visit takes two blocks. *)
Lemma left_pair ka i l : 3<=ka -> fits ka (S i) -> leftFrom ka i l=residual ka i 2 (leftFrom ka (i+2) l).
Proof. intros K F. apply left_split. apply (fits_iff ka _ K) in F. lia. Qed.
End lin3e451_pairs.

Module lin3e89_arr.
Import lin3e16_child lin3e35_kap lin3e35_hcr lin3e36_res.
Local Open Scope Z_scope.
Definition dZK (ka : nat) : Z := Z.of_N (dK ka).
Definition wZ (ka : nat) : Z := Z.of_N (WK ka).
Definition fZ (ka : nat) : Z := 4 * (wZ ka * wZ ka).
Lemma fZ_pow ka : (3 <= ka)%nat -> fZ ka = 4 ^ Z.of_nat (P0K ka + 2).
Proof.
  intro Hk. unfold fZ, wZ. rewrite <- N2Z.inj_mul, <- (W_sq ka Hk), lin3e19_can.p4_NZ.
  replace (P0K ka + 2)%nat with (S (PbK ka)) by (unfold PbK; lia). rewrite pow4_SZ. reflexivity.
Qed.
End lin3e89_arr.
