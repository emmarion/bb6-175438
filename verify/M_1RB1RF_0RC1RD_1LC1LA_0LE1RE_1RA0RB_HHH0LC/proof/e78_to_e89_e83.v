(* 5 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_s3_walk c4_to_e30_gen c4_to_r14_win d0_to_e18_cycle d18_to_d26_hand d25_to_s5_absorb e21_to_e196_balance e22_to_e57_ev
 e35_to_e702_origin e72_climb_to_climb e83_to_e105_model e9_to_e16_pi r_to_t_count.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.

Module lin3e78_word.
Import lin3s7_blk lin3e36_res lin3e78_old lin3e35_kap lin3e21_res lin3e19_can.
Local Open Scope N_scope.
Lemma return_word ka i w : (3 <= ka)%nat -> (i < i0K ka)%nat ->
  NF w -> length w = PbK ka ->
  Tv w + 2*(Cn (P0K ka) - GK ka i) + 8 = 4*p4 (PbK ka) -> okW w.
Proof.
  intros K I N L T. apply clear_ok; [exact N|]. rewrite L.
  set (l := (2*ka+4)%nat). set (X := 2*sO ka i-8).
  destruct (sO_size ka i K I) as [A B]. fold l in B.
  assert (E : X + 8 = 2*sO ka i) by (unfold X; lia).
  apply (clear_prefix (Tv w) X l); [|lia|exact (clear_register true ka i X l K (le_n _) E)].
  destruct (o_dec ka i K ltac:(lia)) as [t H].
  assert (M : (S l <= wK ka)%nat) by exact (proj1 (o_room ka i K)).
  destruct (p4_div (S l) (wK ka) M) as [a Ha].
  destruct (p4_div (S l) (PbK ka) ltac:(rewrite (Pb_w ka K); lia)) as [b Hb].
  transitivity (X mod p4 (S l)); [|apply N.mod_small; lia].
  apply (mod_balance _ _ _ (2*(4*t+2)*a) (4*b)).
  rewrite <- (N.mul_assoc _ a), <- (N.mul_assoc _ b), <- Ha, <- Hb.
  clear - T H E. lia.
Qed.
End lin3e78_word.

Module lin3e79_can.
Import lin3k_phi lin3b1_jump lin3e21_chk lin3s7_blk lin3e23_seq lin3e35_kap lin3e72_word lin3e35_hcr lin3e36_res lin3e36_resK lin3e21_res lin3e21_pass
 lin3e78_old lin3e35_wok lin3e36_word lin3e78_word.
Local Open Scope Z_scope. Local Open Scope N_scope.
Section Can.
Variables (ka i : nat).
Hypothesis Hk : (3 <= ka)%nat.
Hypothesis Hi : (i < i0K ka)%nat.
Let P := P0K ka.
Let Y := Cn P - GK ka i.
Theorem old_can :
  rnd (Wk P (dK ka) (GK ka 0) i) = (blk (S P) (rk P (dK ka) (GK ka 0) i), false, true) /\
  (rk P (dK ka) (GK ka 0) i < Lp (S P))%nat.
Proof.
  assert (HP : (1 <= P)%nat) by (unfold P, P0K; lia).
  pose proof (o_mod4 ka i Hk ltac:(lia)) as M4. pose proof (o_lt ka i Hk ltac:(lia)) as LT.
  destruct (chunk_num P Y HP M4 LT) as (C1 & N & L & T & C5).
  destruct (C5 (return_word ka i _ Hk Hi N L T)) as (D1 & D2 & _).
  unfold rk, Bk, Wk, wk, hk, Yk. rewrite (gk_GK ka Hk 0 i). cbn [Nat.add]. fold P Y.
  split; [rewrite C1; f_equal; f_equal; exact D1 | exact D2].
Qed.
End Can.
Definition rkA (ka i : nat) : nat := rk (P0K ka) (dK ka) (GK ka 0) i.
End lin3e79_can.

Module lin3e79_pop.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d27_death lin3m3_child lin3e35_kap lin3e35_hcr lin3e36_res
 lin3e21_res lin3e78_old lin3e36_resK lin3e16_turn lin3e16_res lin3e79_can lin3r13_psi lin3e21_chk lin3e36_deb.
Local Open Scope Z_scope. Local Open Scope nat_scope.
Lemma chk_shift ka a : 3 <= ka ->
  chk ka (i0K ka + a) = (nk (P0K ka) (dK ka) (G0K ka) a, Wk (P0K ka) (dK ka) (G0K ka) a) /\
  rkA ka (i0K ka + a) = rk (P0K ka) (dK ka) (G0K ka) a.
Proof.
  intro Hk. unfold chk, rkA, nk, Wk, rk, Bk, wk, hk, Yk, G0K.
  rewrite (gk_GK ka Hk (i0K ka) a), (gk_GK ka Hk 0 (i0K ka + a)). split; reflexivity.
Qed.
(* The arithmetic splits at i0K, but the machine reads one sequence. *)
Theorem chk_visit ka nn i : 3 <= ka -> fitsK ka nn -> i <= i0K ka + nn ->
  PassOK (P0K ka) (N.to_nat (GK ka i)) (fst (chk ka i)) (snd (chk ka i)) /\
  rnd (snd (chk ka i)) = (blk (S (P0K ka)) (rkA ka i), false, true) /\ rkA ka i < Lp (S (P0K ka)).
Proof.
  intros K F H. destruct (le_lt_dec (i0K ka) i) as [R|O].
  - set (a := i-i0K ka). assert (I : i = i0K ka + a) by (unfold a; lia).
    destruct (chk_shift ka a K) as [C E]. rewrite I, C, E.
    destruct (reservoir_ok ka nn K F) as ((Range & _) & _).
    destruct (res_pass _ _ _ _ _ Range a ltac:(lia)) as (P & A & B & _).
    unfold G0K in P. rewrite (gk_GK ka K (i0K ka) a) in P.
    exact (conj P (conj A B)).
  - split; [exact (old_pass ka i K O)|exact (old_can ka i K O)].
Qed.
Theorem visit_loop ka nn a j : 3 <= ka -> fitsK ka nn -> a+j <= S (i0K ka + nn) -> forall l0 R,
  cfgR l0 2 (enc (phiO (P0K ka) (2 * Lp (P0K ka) - 2)))
       (memR (P0K ka) 4 (map (fun i => N.to_nat (GK ka i)) (rev (seq a j))) R) -[tm]->*
  cfgR (resN l0 (map (chk ka) (seq a j))) 2 (enc (phiO (P0K ka) (2 * Lp (P0K ka) - 2))) R.
Proof.
  intros Hk F Ha l0 R.
  assert (HP : (1 <= P0K ka)%nat) by (unfold P0K; lia).
  pose proof (deb_dsweep (P0K ka) (debB_K ka Hk)) as Hd. rewrite (debc_K ka Hk) in Hd.
  pose proof (e16_loop (P0K ka) 4 HP Hd (map (fun i => (N.to_nat (GK ka i), chk ka i)) (rev (seq a j))) l0 R) as X.
  rewrite !map_map in X. cbn [fst snd] in X. rewrite <- map_rev, rev_involutive in X. apply X.
  apply Forall_forall. intros x Hx. apply in_map_iff in Hx as (i & <- & Hi). apply in_rev, in_seq in Hi.
  exact (proj1 (chk_visit ka nn i Hk F ltac:(lia))).
Qed.
Theorem pop_pair ka nn i ct P1 (sf : N) uf (inc : N) cEc l Ktop W0 r0 G2 g Z :
  3 <= ka -> fitsK ka nn -> S i <= i0K ka + nn ->
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  lin3m3_child.childChk (P0K ka) (N.of_nat (rkA ka (S i))) (N.of_nat (3 * rkA ka i + fst (chk ka i) + 2)) ct = Some (P1, sf, uf, inc, cEc) ->
  (sf <= 2 * LpN P1)%N ->
  (lin3d25_comp.Uout (P0K ka) + lin3d27_death.Kd (P0K ka) + Z.of_nat uf <= Z.of_nat G2)%Z ->
  Z.of_nat g = (Z.of_nat G2 - (lin3d25_comp.Uout (P0K ka) + lin3d27_death.Kd (P0K ka) + Z.of_nat uf))%Z ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S (P0K ka)) tE) (rkA ka i) (rkA ka i) + lin3m2_ahalf.cOv (S (P0K ka)) + (cEc + G2))) *> Z ->
  P1 = 2 * P0K ka + 3 /\
  lin3w_wipe.CHr (resN l [chk ka i; chk ka (S i)]) Ktop W0 r0 -[tm]->+
  cfgR l (N.to_nat inc + (3 + fst (chk ka (S i)))) (enc (phiO P1 (N.to_nat sf))) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros Hk Hfit Hi HK HW HC Hsf HU Hg HZ.
  destruct (chk_visit ka nn i Hk Hfit ltac:(lia)) as (_ & Ha & Hr).
  destruct (chk_visit ka nn (S i) Hk Hfit Hi) as (_ & Hb & _).
  rewrite <- (Nat2N.id (rkA ka (S i))) in Hb.
  destruct (e16_turn (P0K ka) (snd (chk ka i)) (rkA ka i) (fst (chk ka i)) (snd (chk ka (S i))) _ _ (fst (chk ka (S i)))
              ct P1 sf uf inc cEc l [] Ktop W0 r0 G2 g Z HK HW Ha Hb Hr (Nat2N.id _) HC Hsf HU Hg HZ) as (E1 & _ & _ & Run).
  split; [exact E1 | exact Run].
Qed.
End lin3e79_pop.

Module lin3e89_pop.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_comp lin3d27_death lin3m3_child lin3e16_child lin3e35_kap lin3e35_hcr
 lin3e36_res lin3e21_res lin3e78_old lin3e36_resK lin3e16_turn lin3e16_res lin3e79_can lin3e79_pop lin3e89_arr lin3e35_cst lin3r19_jump.
Local Open Scope Z_scope.
Definition sA (ka a : nat) : Z := sA45 ka a / 45.
Definition nA (ka a : nat) : Z := nA3 ka a / 3.
Definition roomK (ka a : nat) : Z := 2 * gZ ka a + 6 * pZ ka + 30 + 8 * Z.of_N (LpN (P0K ka)).
Lemma usedF_top ka nn a : (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  Z.of_nat (usedF (FE (S (P0K ka)) tE) (rkA ka (i0K ka + a)) (rkA ka (i0K ka + a))) = 2 * gZ ka a + 9 * pZ ka + 21.
Proof.
  intros Hk Hfit Ha.
  destruct (chk_shift ka a Hk) as [_ E2]. rewrite E2.
  destruct (chunk_top ka nn a Hk Hfit Ha) as [Ec Hr].
  destruct (pair_facts ka nn a Hk Hfit Ha) as (R1 & _).
  set (rho := rk (P0K ka) (dK ka) (G0K ka) a) in *.
  rewrite <- nat_N_Z, <- usedFN_eq.
  rewrite (used_psi (FE (S (P0K ka)) tE) (N.of_nat rho) (N.of_nat rho) (or_introl eq_refl)); [| |lia].
  - rewrite N.sub_diag, (psiE_K ka Hk), psiE_cells, Ec. unfold pZ in *. lia.
  - cbn [maxSN]. rewrite LpN_eq. lia.
Qed.
Theorem pop_arr ka nn a l Ktop W0 r0 (R g : nat) Z :
  (3 <= ka)%nat -> fitsK ka nn -> (a + 2 <= nn)%nat ->
  Forall (le 2) Ktop -> lin3w_wipe.startsPO' W0 = true ->
  rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 = [S0]^^R *> Z ->
  Z.of_nat R = Z.of_nat g + roomK ka a ->
  lin3w_wipe.CHr (resN l [chk ka (i0K ka + a); chk ka (S (i0K ka + a))]) Ktop W0 r0 -[tm]->+
  cfgR l (Z.to_nat (nA ka a)) (enc (phiO (2 * P0K ka + 3) (Z.to_nat (sA ka a)))) (tc t1 *> [S0]^^g *> Z).
Proof.
  intros Hk Hfit Ha HK HW HR ER.
  destruct (arr_cert ka nn a Hk Hfit Ha) as (ct & sf & inc & Hc & Hsf & Es & En & _).
  destruct (chk_shift ka a Hk) as [E1 E2]. destruct (chk_shift ka (S a) Hk) as [E3 E4].
  replace (i0K ka + S a)%nat with (S (i0K ka + a)) in E3, E4 by lia.
  pose proof (U16_K ka Hk) as EU. unfold lin3e16_turn.U16 in EU. pose proof (hu_K ka Hk) as HU0. unfold lin3e16_turn.U16 in HU0.
  pose proof (usedF_top ka nn a Hk Hfit Ha) as EUs. pose proof (cOv_K ka Hk) as EcOv.
  set (U := (lin3d25_comp.Uout (P0K ka) + lin3d27_death.Kd (P0K ka) + 4)%Z) in *.
  set (G2 := (g + Z.to_nat U)%nat).
  assert (HC : lin3m3_child.childChk (P0K ka) (N.of_nat (rkA ka (S (i0K ka + a))))
                 (N.of_nat (3 * rkA ka (i0K ka + a) + fst (chk ka (i0K ka + a)) + 2)) ct =
               Some ((2 * P0K ka + 3)%nat, sf, 4%nat, inc, 4%nat)).
  { rewrite E2, E4, E1. cbn [fst]. exact Hc. }
  assert (HZ : rs (tl0 (lin3w_episodes.fw Ktop W0)) r0 =
    [S0]^^(4 + (usedF (FE (S (P0K ka)) tE) (rkA ka (i0K ka + a)) (rkA ka (i0K ka + a)) + lin3m2_ahalf.cOv (S (P0K ka)) + (4 + G2))) *> Z).
  { rewrite HR. f_equal. f_equal. unfold roomK in ER. unfold G2. rewrite EcOv. unfold pZ in *. lia. }
  destruct (pop_pair ka nn (i0K ka + a) ct _ sf 4 inc 4 l Ktop W0 r0 G2 g Z Hk Hfit ltac:(lia) HK HW HC Hsf
              ltac:(unfold G2; fold U; lia) ltac:(unfold G2; fold U; lia) HZ) as [_ Run].
  replace (Z.to_nat (nA ka a)) with (N.to_nat inc + (3 + fst (chk ka (S (i0K ka + a)))))%nat.
  2:{ unfold nA. rewrite <- En, Z.mul_comm, Z.div_mul by lia. rewrite E3. cbn [fst]. lia. }
  replace (Z.to_nat (sA ka a)) with (N.to_nat sf).
  2:{ unfold sA. rewrite <- Es, Z.mul_comm, Z.div_mul by lia. lia. }
  exact Run.
Qed.
End lin3e89_pop.

Module lin3e89_e83.
Import lin3b1_jump lin3e35_kap lin3e35_hcr lin3e36_ar lin3e36_res lin3e36_resK lin3e83_law lin3e89_dig lin3e89_arr.
Local Open Scope Z_scope.
Lemma tok15_at ka a : tok15 ka (i0K ka + a) = sA45 ka a + 5 * nA3 ka a + 90.
Proof. unfold tok15, fee15, price_at, sA45, nA3, KzK, gZ. ring. Qed.
End lin3e89_e83.
