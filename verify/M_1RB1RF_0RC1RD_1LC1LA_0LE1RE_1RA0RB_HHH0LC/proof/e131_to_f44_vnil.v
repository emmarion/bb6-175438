(* 14 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From BusyCoq Require BB62 Helper TM.
From L3 Require Import b2_to_e25_far2 c0_to_c0_closure c1_to_e25_sim c2_to_c9_glue c3_to_d28_climb d40_to_r20_jumpc e105_to_e107_skel
 e111_to_e612_bound e126_to_e402_gate e12_to_e17_bval e131_to_e197_turn e22_aend_to_aend e26_to_e485_digits e48_to_e88_norm e493_head_to_word
 e51_to_e111_item e51_to_e93_frz e52_to_e53_q3 e54_to_zg_touch e82_to_e90_run e86_to_e90_vfin e90_dig_to_inv e90_endd_to_res e92_to_e509_factor
 e93_to_e612_life e98_to_e240_wake.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e131_frzt1.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word
 lin3e88_dec lin3c2_coll lin3e51_blife lin3e51_wake lin3e51_wakef lin3e66_t1w lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_v1 lin3e90_endd lin3e93_hd0
 lin3e93_frz lin3zg_touch.
Section FrzT1.
Variable p : nat.
Hypothesis Hp : 1 <= p.
Variables N g : nat.
Hypothesis HN : N + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Theorem frozen_t1_g1_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 44 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 18 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 1) - 34 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^1 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc t1 *> [S0]^^(6 * Lp p - 6 - c) *> fbehind p g r).
Proof. exact (touch1_hd 0 _ _ _ _ ltac:(lia) (frozen_dies p N g Hp HN) h X). Qed.
Theorem frozen_t1_g1_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 40 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 14 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 1) - 34 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^1 *> fzB p ([S0]^^(N + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc t1 *> [S0]^^(6 * Lp p - 6 - c) *> fbehind p g r).
Proof. exact (touch1_nil 0 _ _ _ _ ltac:(lia) (frozen_dies p N g Hp HN) X). Qed.
End FrzT1.
End lin3e131_frzt1.

Module lin3e131_foldw.
Import lin3r_rules lin3k_phi lin3b1_jump lin3c3_marker lin3d25_train lin3e50_btrain lin3e17_val lin3e82_word lin3e51_wake lin3e51_wakef lin3e51_vbf
 lin3e51_sweepv lin3e93_frz lin3e93_sweep lin3e107_sweep lin3e107_cfold lin3e126_foldz lin3e131_frzt1 lin3e131_frzv3.
Definition mv3Z (n P : Z) : Z := (2 * (n + 1) * (P + 6))%Z.
Lemma mv3_Z n P : mv3Z (Z.of_nat n) (Z.of_nat P) = Z.of_nat (mv3 n P). Proof. unfold mv3Z, mv3. lia. Qed.
Definition isW (s : sst) : bool :=
  match s with
  | (K1, _, _, Iv) => Nat.eqb (bres Iv) 1
  | (KV, _, _, Iv) => (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool
  | _ => false
  end.
Definition pW (s : sst) (p : nat) : nat := if isW s then p else pZ s p.
Definition bnW (s : sst) (p : nat) : N := if isW s then bneed p else bnZ s p.
Definition frz1F (Hd : list nat) (q : nat) (Iv : Z) (p : nat) : option sst :=
  let L := lval Hd q Iv in let qz := Z.of_nat q in let room := Z.of_N (6 * LpN p) in
  match Hd with
  | [hd] => if ((Z.of_nat hd <=? 1) && (8 <=? L) && (2 * L + 4 * (mfZ qz + 1) + 12 * qz + 44 <=? 8 * p4 q * (Z.of_nat hd + 1))
                && (4 * (mfZ qz + 1) + 12 * qz + 18 <=? room))%Z
            then Some (K1, [], S q, -2 * Iv - 34 + 8 * p4 q - (room - 6))%Z else None
  | _ => let F := (-2 * Iv - 34 + 4 * p4 q)%Z in let cb := (4 * (mfZ qz + 1) + 32 * qz + 8)%Z in
         if ((1 <=? qz) && (8 <=? L) && (2 * L + 4 * (mfZ qz + 1) + 32 * qz + 40 <=? 8 * p4 q) && (cb + 6 <=? room))%Z
         then (if (0 <=? F - cb)%Z then Some (K1, [0%nat], q, F - (room - 6))%Z
               else if (F <? -5 * qz)%Z then Some (K1, [1%nat], q, F - (room - 6))%Z else None)
         else None
  end.
Definition frzv3F (Hd : list nat) (q : nat) (Iv : Z) (p : nat) : option sst :=
  let L := lval Hd q Iv in let qz := Z.of_nat q in let room := Z.of_N (6 * LpN p) in let b := Z.of_nat (bres Iv) in
  match Hd with
  | [hd] => let m := mv3Z (2 * qz) qz in
            if ((Z.of_nat hd <=? 1) && (1 <=? qz) && (24 <=? L) && (L + 8 * (m + 1) + 24 * qz <=? 4 * p4 q * (Z.of_nat hd + 1))
                && (4 * (m + 1) + 12 * qz <=? room))%Z
            then Some (KE, [], q, (- Iv + 3 * b + 4 + 4 * p4 q) / 2 - room)%Z else None
  | _ => let m := mv3Z (2 * qz - 1) qz in let F := ((- Iv + 3 * b + 4 + 2 * p4 q) / 2)%Z in let cb := (4 * (m + 1) + 32 * qz)%Z in
         if ((2 <=? qz) && (24 <=? L) && (L + 8 * (m + 1) + 64 * qz <=? 4 * p4 q) && (cb <=? room))%Z
         then (if (0 <=? F - cb)%Z then Some (KE, [0%nat], (q - 1)%nat, F - room)%Z
               else if (F <? -5 * (qz - 1))%Z then Some (KE, [1%nat], (q - 1)%nat, F - room)%Z else None)
         else None
  end.
Definition vfrzW (s : sst) (p : nat) (g2 : N) : option sst :=
  match s with
  | (K1, Hd, q, Iv) => if Nat.eqb (bres Iv) 1 then (if bchk p g2 then frz1F Hd q Iv p else None) else vfrzZ s p g2
  | (KV, Hd, q, Iv) => if (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool then (if bchk p g2 then frzv3F Hd q Iv p else None) else vfrzZ s p g2
  | _ => vfrzZ s p g2
  end.
Theorem vfrzWC_ok s p g2 s1 : vfrzW s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN (pW s p))) (Db *> [S0]^^(N.to_nat (g2 - bnW s p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL (pW s p) (N.to_nat (g2 - bnW s p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. unfold vfrzW in HV. unfold pW, bnW, isW.
  destruct k; try exact (vfrzZC_ok _ p g2 s1 HV W G HR).
  -
    destruct (Nat.eqb (bres Iv) 1) eqn:CO; [|exact (vfrzZC_ok _ p g2 s1 HV W G HR)].
    pose proof HR as (Hne & LW & HH & HE). cbn [cfgS clS kT isV] in *. apply Nat.eqb_eq in CO.
    destruct (bchk p g2) eqn:CB; [|discriminate]. unfold frz1F in HV. cbv zeta in HV.
    destruct (bchk_ok p g2 CB) as (Hp & Hg2 & _ & HN).
    assert (Eg : N.to_nat g2 = N.to_nat (bneed p) + N.to_nat (g2 - bneed p)) by lia.
    assert (ER : Z.of_N (6 * LpN p) = Z.of_nat (6 * Lp p)) by (rewrite LpN_eq; lia).
    rewrite dts_dtsN, Eg. change (trainR (dts p) (Db *> [S0]^^(N.to_nat (g2 - bneed p)) *> ?r)) with (fbehind p (N.to_nat (g2 - bneed p)) r).
    set (g := N.to_nat (g2 - bneed p)) in *. set (Nb := N.to_nat (bneed p)) in *.
    destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
    + destruct ((1 <=? Z.of_nat q) && (8 <=? lval [] q Iv) && (2 * lval [] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 40 <=? 8 * p4 q)
                && (4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 8 + 6 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools.
      destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
      rewrite CO in *.
      destruct (frozen_t1_g1_law_nil p Hp Nb g HN X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
        as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
      assert (ES : s1 = (K1, [h'], q, -2 * Iv - 34 + 4 * 4 ^ Z.of_nat q - Z.of_nat (6 * Lp p - 6))%Z).
      { destruct (0 <=? -2 * Iv - 34 + 4 * 4 ^ Z.of_nat q - (4 * (Z.of_nat (mf q) + 1) + 32 * Z.of_nat q + 8))%Z eqn:C2.
        - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
        - destruct (-2 * Iv - 34 + 4 * 4 ^ Z.of_nat q <? -5 * Z.of_nat q)%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV. subst s1.
          rewrite D1 by lia. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC K1 [] Iv W G K1 [h'] q (-2 * Iv - 34 + 4 * 4 ^ Z.of_nat q)%Z (6 * Lp p - 6) (4 * (mf q + 1) + 32 * q + 8) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind p g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L p g r)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
        split; [lia|]. split; [lia|]. rewrite CO. exact RL.
    + destruct ((Z.of_nat hd <=? 1) && (8 <=? lval [hd] q Iv)
                && (2 * lval [hd] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 44 <=? 8 * p4 q * (Z.of_nat hd + 1))
                && (4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 18 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV.
      destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
      rewrite CO in *.
      destruct (frozen_t1_g1_law_hd p Hp Nb g HN hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
        as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      assert (ES : s1 = (K1, [], S q, -2 * Iv - 34 + 8 * 4 ^ Z.of_nat q - Z.of_nat (6 * Lp p - 6))%Z).
      { subst s1. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC K1 [hd] Iv W G K1 [] (S q) (-2 * Iv - 34 + 8 * 4 ^ Z.of_nat q)%Z (6 * Lp p - 6) (4 * (mf q + 1) + 12 * q + 12) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind p g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L p g r)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. rewrite CO. exact RL.
  -
    destruct (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool eqn:CO; [|exact (vfrzZC_ok _ p g2 s1 HV W G HR)].
    pose proof HR as (Hne & LW & HH & HE). cbn [cfgS clS kT isV] in *.
    assert (Hgg : 2 <= bres Iv <= 3) by (apply orb_true_iff in CO as [CO|CO]; apply Nat.eqb_eq in CO; lia).
    destruct (bchk p g2) eqn:CB; [|discriminate]. unfold frzv3F in HV. cbv zeta in HV.
    destruct (bchk_ok p g2 CB) as (Hp & Hg2 & _ & HN).
    assert (Eg : N.to_nat g2 = N.to_nat (bneed p) + N.to_nat (g2 - bneed p)) by lia.
    assert (ER : Z.of_N (6 * LpN p) = Z.of_nat (6 * Lp p)) by (rewrite LpN_eq; lia).
    rewrite dts_dtsN, Eg. change (trainR (dts p) (Db *> [S0]^^(N.to_nat (g2 - bneed p)) *> ?r)) with (fbehind p (N.to_nat (g2 - bneed p)) r).
    set (g := N.to_nat (g2 - bneed p)) in *. set (Nb := N.to_nat (bneed p)) in *.
    destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
    + destruct ((2 <=? Z.of_nat q) && (24 <=? lval [] q Iv) && (lval [] q Iv + 8 * (mv3Z (2 * Z.of_nat q - 1) (Z.of_nat q) + 1) + 64 * Z.of_nat q <=? 4 * p4 q)
                && (4 * (mv3Z (2 * Z.of_nat q - 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools.
      replace (2 * Z.of_nat q - 1)%Z with (Z.of_nat (2 * q - 1)) in * by lia. rewrite mv3_Z in *.
      destruct (landingC KV [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
      destruct (frozen_V_g23_law_nil p Hp Nb g HN (bres Iv) X Hgg ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
        as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      assert (EF2 : (Eh [h'] Z + Z.of_nat c = (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q) / 2)%Z).
      { assert (E2 : (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q = 2 * (Eh [h'] Z + Z.of_nat c))%Z) by lia. rewrite E2, Z.mul_comm, Z.div_mul by lia. reflexivity. }
      destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
      assert (LZ : length Z = q - 1) by lia.
      assert (ES : s1 = (KE, [h'], (q - 1)%nat, (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q) / 2 - Z.of_nat (6 * Lp p))%Z).
      { destruct (0 <=? (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q) / 2 - (4 * (Z.of_nat (mv3 (2 * q - 1) q) + 1) + 32 * Z.of_nat q))%Z eqn:C2.
        - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
        - destruct ((- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q) / 2 <? -5 * (Z.of_nat q - 1))%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV. subst s1.
          rewrite D1 by lia. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC KV [] Iv W G KE [h'] (q - 1) ((- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q) / 2)%Z (6 * Lp p) (4 * (mv3 (2 * q - 1) q + 1) + 32 * q) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind p g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L p g r)).
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact LZ|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
        split; [exact EF2|]. split; [lia|]. exact RL.
    + destruct ((Z.of_nat hd <=? 1) && (1 <=? Z.of_nat q) && (24 <=? lval [hd] q Iv)
                && (lval [hd] q Iv + 8 * (mv3Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 24 * Z.of_nat q <=? 4 * p4 q * (Z.of_nat hd + 1))
                && (4 * (mv3Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools.
      apply Some_inj in HV.
      replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia. rewrite mv3_Z in *.
      destruct (landingC KV [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
      destruct (frozen_V_g23_law_hd p Hp Nb g HN (bres Iv) hd X Hgg ltac:(lia) HXne ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
        as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      assert (EF2 : (Eh [] Z + Z.of_nat c = (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 4 * 4 ^ Z.of_nat q) / 2)%Z).
      { assert (E2 : (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 4 * 4 ^ Z.of_nat q = 2 * (Eh [] Z + Z.of_nat c))%Z) by lia. rewrite E2, Z.mul_comm, Z.div_mul by lia. reflexivity. }
      assert (ES : s1 = (KE, [], q, (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 4 * 4 ^ Z.of_nat q) / 2 - Z.of_nat (6 * Lp p))%Z).
      { subst s1. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC KV [hd] Iv W G KE [] q ((- Iv + 3 * Z.of_nat (bres Iv) + 4 + 4 * 4 ^ Z.of_nat q) / 2)%Z (6 * Lp p) (4 * (mv3 (2 * q) q + 1) + 12 * q) X
               (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind p g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L p g r)).
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [reflexivity|].
        split; [exact EF2|]. split; [lia|]. exact RL.
Qed.
Inductive witem := WO (o : zobj) | WM (h : N).
Definition itemW (it : witem) (r : side) : side := match it with WO o => objZ o r | WM h => mk6 *> [S0]^^(N.to_nat h) *> r end.
Fixpoint itemsW (its : list witem) (r : side) : side := match its with [] => r | it :: t => itemW it (itemsW t r) end.
Definition ilenW1 (it : witem) : nat := match it with WO o => olenZ1 o | WM h => 6 + N.to_nat h end.
Fixpoint ilenW (its : list witem) : nat := match its with [] => 0 | it :: t => ilenW1 it + ilenW t end.
Definition vobjW (s : sst) (o : zobj) : option sst :=
  match o with
  | ZO (OB p g2) => match vfrzW s p g2 with
                    | Some s1 => match vtrain s1 (dtsN (pW s p)) with Some s2 => vend s2 false (g2 - bnW s p) | None => None end
                    | None => None
                    end
  | _ => vobjZ s o
  end.
Definition vitemW (s : sst) (it : witem) : option sst := match it with WO o => vobjW s o | WM h => vmk s h end.
Fixpoint vsweepW (s : sst) (its : list witem) : option sst :=
  match its with [] => Some s | it :: t => match vitemW s it with Some s1 => vsweepW s1 t | None => None end end.
Theorem vobjWC_ok s o s' : vobjW s o = Some s' -> StepOKC s (objZ o) (olenZ1 o) s'.
Proof.
  intro H. destruct o as [[gs g|p g2|hs g]|hs g]; try exact (vobjZC_ok s _ s' H). cbn [vobjW objZ olenZ1] in *.
  destruct (vfrzW s p g2) as [s1|] eqn:E1; [|discriminate]. destruct (vtrain s1 (dtsN (pW s p))) as [s2|] eqn:E2; [|discriminate].
  pose proof (StepOKC_trans s1 _ _ s2 _ _ s' (vtrainC_ok (dtsN (pW s p)) s1 s2 E2) (vendC_ok s2 false (g2 - bnW s p) s' H)) as B.
  intros W G HR l n r. destruct (vfrzWC_ok s p g2 s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2, G2, n2. split; [exact HR2|]. split.
  + eapply evstep_trans; [exact R1|exact R2].
  + rewrite fbL_len in Q1. change (length (endc false)) with 14 in Q2. cbn [olen1]. lia.
Qed.
Theorem sweep_lawCW its : forall s s', vsweepW s its = Some s' -> StepOKC s (itemsW its) (ilenW its) s'.
Proof.
  induction its as [|it t IH]; intros s s' H; cbn [vsweepW] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|cbn [ilenW]; lia].
  - destruct (vitemW s it) as [s1|] eqn:E; [|discriminate]. destruct it as [o|h]; cbn [vitemW] in E.
    + exact (StepOKC_trans s _ _ s1 _ _ s' (vobjWC_ok s o s1 E) (IH s1 s' H)).
    + exact (StepOKC_trans s _ _ s1 _ _ s' (StepOKC_mk s h s1 E) (IH s1 s' H)).
Qed.
Lemma vfrzX_K1 Hd q Iv p g2 s1 : vfrzX (K1, Hd, q, Iv) p g2 = Some s1 -> bres Iv = 3.
Proof.
  unfold vfrzX. cbv zeta. destruct (bchk p g2 && Nat.eqb (bres Iv) 3)%bool eqn:C; [|discriminate]. intros _.
  apply andb_true_iff in C as [_ C]. apply Nat.eqb_eq in C. exact C.
Qed.
Lemma vfrzX_KV Hd q Iv p g2 s1 : vfrzX (KV, Hd, q, Iv) p g2 = Some s1 -> bres Iv = 1.
Proof.
  unfold vfrzX. cbv zeta. destruct (bchkV p g2 && Nat.eqb (bres Iv) 1)%bool eqn:C; [|discriminate]. intros _.
  apply andb_true_iff in C as [_ C]. apply Nat.eqb_eq in C. exact C.
Qed.
Lemma vfrzZ_W s p g2 s1 : vfrzZ s p g2 = Some s1 -> vfrzW s p g2 = Some s1 /\ pW s p = pZ s p /\ bnW s p = bnZ s p.
Proof.
  destruct s as [[[k Hd] q] Iv]. intro H. unfold vfrzW, pW, bnW, isW. destruct k; try (split; [exact H|split; reflexivity]).
  - destruct (Nat.eqb (bres Iv) 1) eqn:CO; [|split; [exact H|split; reflexivity]].
    apply Nat.eqb_eq in CO. unfold vfrzZ in H. rewrite CO in H. cbn [Nat.eqb] in H. apply vfrzX_K1 in H. lia.
  - destruct (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool eqn:CO; [|split; [exact H|split; reflexivity]].
    unfold vfrzZ in H. apply vfrzX_KV in H. rewrite H in CO. discriminate CO.
Qed.
Lemma vobjZ_W s o s' : vobjZ s o = Some s' -> vobjW s o = Some s'.
Proof.
  destruct o as [[gs g|p g2|hs g]|hs g]; cbn [vobjZ vobjW]; try (intro H; exact H).
  destruct (vfrzZ s p g2) as [s1|] eqn:E; [|discriminate]. destruct (vfrzZ_W s p g2 s1 E) as (-> & -> & ->). intro H; exact H.
Qed.
Theorem vsweepZ_W os : forall s s', vsweepZ s os = Some s' -> vsweepW s (map WO os) = Some s'.
Proof.
  induction os as [|o t IH]; intros s s' H; [exact H|]. cbn [vsweepZ] in H. cbn [map vsweepW vitemW].
  destruct (vobjZ s o) as [s1|] eqn:E; [|discriminate]. rewrite (vobjZ_W s o s1 E). exact (IH s1 s' H).
Qed.
Lemma ilenW_O os : ilenW (map WO os) = olenZ os.
Proof. induction os as [|o t IH]; [reflexivity|]. cbn [map ilenW ilenW1 olenZ]. rewrite IH. reflexivity. Qed.
End lin3e131_foldw.

Module lin3e133_vcell.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3e15_psi lin3e17_any lin3e82_tok lin3e82_word lin3e88_dec lin3c2_coll lin3e51_blife
 lin3e90_dig lin3e90_inv lin3e90_pair lin3e90_mark lin3e90_v1 lin3e90_endd lin3e93_hd0 lin3e93_frz lin3s3_vdesc lin3e52_odd lin3e66_t1w lin3e98_frz0
 lin3e107_frzt lin3e107_frzv lin3e126_frz2 lin3e131_frzt1 lin3e131_frzv3 lin3e133_vlife lin3e133_frzb lin3zg_touch.
Section VCell.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = XV p (2 * Lp p - 1).
Variable g : nat.
Lemma v_wakes : Wakes Y (fun r => tc (vTl p) *> [S0]^^(NV p + g) *> r) (fbehindV p g) (6 * Lp p).
Proof. intros [|[|c]] D l m r Hc HD; [exact (life_walk0V p Y Hp EY D l m g r HD)|exact (life_walkV p Y Hp EY D l m g r HD)|lia]. Qed.
Lemma v_dies : Dies Y (fun r => tc (vTl p) *> [S0]^^(NV p + g) *> r) (fbehindV p g) (6 * Lp p).
Proof.
  intros L r. eapply evstep_trans; [exact (contact7 L [] Y _)|].
  eapply evstep_trans; [apply (Vlife_tok p Y Hp EY 3); lia|].
  assert (HW : walk (dstkV p ++ [3]) WdV = Some (enc [2] ++ wtlV p)) by (rewrite walk_app, (walk_dstkV p Hp); reflexivity).
  eapply evstep_trans; [exact (walk_soundr _ _ _ _ _ HW sPO_WdV)|].
  unfold CHr, fbehindV. rewrite rs_app, (rs_wtlV p _ Hp). apply evstep_refl.
Qed.
Theorem vword_tE_g0_law_hd h X : h <= 1 -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (lin3e98_frz0.mf0 (length X)) + 1) + 12 * Z.of_nat (length X) + 16 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (lin3e98_frz0.mf0 (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * Eh [h] X - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (lin3e98_frz0.mf0 (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->+
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof. exact (touch0_hd _ _ _ (touch_wakes 0 _ _ _ _ ltac:(lia) v_wakes) h X). Qed.
Theorem vword_tE_g0_law_nil X : 1 <= length X -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (lin3e98_frz0.mf0 (length X)) + 1) + 32 * Z.of_nat (length X) + 12 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (lin3e98_frz0.mf0 (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * Eh [] X - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (lin3e98_frz0.mf0 (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->+
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof. exact (touch0_nil _ _ _ (touch_wakes 0 _ _ _ _ ltac:(lia) v_wakes) X). Qed.
Theorem vword_tE_g1_law_hd h X : h <= 1 -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 14 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 1) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^1 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof. exact (touchE_hd 1 _ _ _ ltac:(lia) (touch_wakes 1 _ _ _ _ ltac:(lia) v_wakes) h X). Qed.
Theorem vword_tE_g1_law_nil X : 1 <= length X -> (0 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 10 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 1) - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> [S0]^^1 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof. exact (touchE_nil 1 _ _ _ ltac:(lia) (touch_wakes 1 _ _ _ _ ltac:(lia) v_wakes) X). Qed.
Theorem vword_tE_g3_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 10 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 3) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^3 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof. exact (touchE_hd 3 _ _ _ ltac:(lia) (touch_wakes 3 _ _ _ _ ltac:(lia) v_wakes) h X). Qed.
Theorem vword_tE_g3_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 6 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 3) - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> [S0]^^3 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof. exact (touchE_nil 3 _ _ _ ltac:(lia) (touch_wakes 3 _ _ _ _ ltac:(lia) v_wakes) X). Qed.
Theorem vword_tE_g2_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 12 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 12 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 2) - 4 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc tE *> [S0]^^2 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof. exact (touchE_hd 2 _ _ _ ltac:(lia) (touch_wakes 2 _ _ _ _ ltac:(lia) v_wakes) h X). Qed.
Theorem vword_tE_g2_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 8 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 8 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 2) - 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc tE *> [S0]^^2 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof. exact (touchE_nil 2 _ _ _ ltac:(lia) (touch_wakes 2 _ _ _ _ ltac:(lia) v_wakes) X). Qed.
Theorem vword_t1_g3_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 40 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 18 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 3) - 34 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^3 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc t1 *> [S0]^^(6 * Lp p - 6 - c) *> fbehindV p g r).
Proof. exact (touch1_hd 1 _ _ _ _ ltac:(lia) v_dies h X). Qed.
Theorem vword_t1_g1_law_hd h X : h <= 1 -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 12 * Z.of_nat (length X) + 44 <= 8 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mf (length X) + 1) + 12 * length X + 18 <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = 1 + length X /\
    (Eh [] Z + Z.of_nat c = -2 * (Eh [h] X - 1) - 34 + 8 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 12 * length X + 12 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^1 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc t1 *> [S0]^^(6 * Lp p - 6 - c) *> fbehindV p g r).
Proof. exact (touch1_hd 0 _ _ _ _ ltac:(lia) v_dies h X). Qed.
Theorem vword_t1_g1_law_nil X : 1 <= length X -> (8 <= Ew X)%Z ->
  (2 * Ew X + 4 * (Z.of_nat (mf (length X)) + 1) + 32 * Z.of_nat (length X) + 40 <= 8 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mf (length X) + 1) + 32 * length X + 14 <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (Eh [h] Z + Z.of_nat c = -2 * (Eh [] X - 1) - 34 + 4 * 4 ^ Z.of_nat (length X))%Z /\ c <= 4 * (mf (length X) + 1) + 32 * length X + 8 /\
    forall l n r, cfgR l n (regP [] X) (tc t1 *> [S0]^^1 *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc t1 *> [S0]^^(6 * Lp p - 6 - c) *> fbehindV p g r).
Proof. exact (touch1_nil 0 _ _ _ _ ltac:(lia) v_dies X). Qed.
Lemma v3_stack l gg D L m r : l <= 1 -> 2 <= gg <= 3 -> D <> [] ->
  CBr (base L m) (stk D) [] (tc (tailOf l) *> [S0]^^gg *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
  cfgR L m (enc (inc_head D ++ [l + gg + 2])) ([S0]^^(6 * Lp p) *> fbehindV p g r).
Proof.
  intros Hl Hg HD. unfold fzW.
  eapply evstep_trans; [apply (fcontact l gg (base L m) (stk D) Y _ Hl Hg)|].
  eapply evstep_trans; [apply (Vlife_tok p Y Hp EY (l + gg + 4)); lia|].
  assert (HW : walk (dstkV p ++ (l + gg + 4) :: stk D) WdV = Some (enc (inc_head D ++ [l + gg + 2]) ++ wtlV p)).
  { rewrite walk_app, (walk_dstkV p Hp).
    assert (C : l + gg = 2 \/ l + gg = 3 \/ l + gg = 4) by lia.
    replace (l + gg + 4) with (l + gg + 4 + 0) by lia. replace (l + gg + 2) with (l + gg + 2 + 0) by lia.
    destruct C as [-> | [-> | ->]]; cbn [Nat.add walk Nat.leb nz andb]; unfold wstep; cbn [Nat.sub tl0 repeat app];
      (rewrite walk_stk by (try exact HD; reflexivity)); rewrite enc_app, <- app_assoc; reflexivity. }
  eapply evstep_trans; [exact (walk_soundr _ _ _ _ _ HW sPO_WdV)|].
  unfold cfgR, CHr, fbehindV. rewrite rs_app, (rs_wtlV p _ Hp). apply evstep_refl.
Qed.
Theorem vword_V_g23_law_hd gg h X : 2 <= gg <= 3 -> h <= 1 -> X <> [] -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X) (length X)) + 1) + 24 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X) * (Z.of_nat h + 1))%Z ->
  4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X <= 6 * Lp p ->
  exists Z k c, okG Z /\ (1 <= idx Z)%N /\ length Z = length X /\
    (2 * (Eh [] Z + Z.of_nat c) = - (Eh [h] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 4 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X) (length X) + 1) + 12 * length X /\
    forall l n r, cfgR l n (regV [h] X) (tc (vtail X) *> [S0]^^gg *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof. exact (objV_g23_hd _ _ _ v3_stack gg h X). Qed.
Theorem vword_V_g23_law_nil gg X : 2 <= gg <= 3 -> 2 <= length X -> (24 <= Ew X)%Z ->
  (Ew X + 8 * (Z.of_nat (mv3 (2 * length X - 1) (length X)) + 1) + 64 * Z.of_nat (length X) <= 4 * 4 ^ Z.of_nat (length X))%Z ->
  4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X <= 6 * Lp p ->
  exists h Z k c, h <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ S (length Z) = length X /\
    (2 * (Eh [h] Z + Z.of_nat c) = - (Eh [] X - Z.of_nat gg) + 3 * Z.of_nat gg + 4 + 2 * 4 ^ Z.of_nat (length X))%Z /\
    c <= 4 * (mv3 (2 * length X - 1) (length X) + 1) + 32 * length X /\
    forall l n r, cfgR l n (regV [] X) (tc (vtail X) *> [S0]^^gg *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h] Z) (tc tE *> [S0]^^(6 * Lp p - c) *> fbehindV p g r).
Proof. exact (objV_g23_nil _ _ _ v3_stack gg X). Qed.
End VCell.
Section VCell2.
Variables (p' : nat) (Y : list rt).
Hypothesis Hp : 2 <= p'.
Hypothesis EY : Tp :: T1 :: Y = XV p' (2 * Lp p' - 2).
Variable g : nat.
Theorem vword_t1_g2_law_hd h X : h <= 1 -> X <> [] -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X + 1) (length X)) + 1) + 32 * Z.of_nat (length X) + 46 <= 4 * Ew X + 16 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h))%Z ->
  4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 43 <= 6 * Lp p' ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [h'] Z + Z.of_nat c = 4 * (Eh [h] X - 2) + 2)%Z /\ c <= 4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> [S0]^^2 *> fzW2 p' Y ([S0]^^(NV2 p' + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h'] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehindV p' g r).
Proof.
 exact (frozen_t1_g2_law_hdN (6 * Lp p') Y (fun r => tc (vT2 p') *> [S0]^^(NV2 p' + g) *> r) (fun r => fbehindV p' g r) (wake_touchV p' Y Hp EY g) h X).
Qed.
Theorem vword_t1_g0_law_hd h X : h <= 1 -> X <> [] -> (0 <= Ew X)%Z ->
  (4 * (Z.of_nat (mk2 (2 * length X + 1) (length X)) + 1) + 32 * Z.of_nat (length X) + 46 <= 4 * Ew X + 16 * 4 ^ Z.of_nat (length X) * (1 - Z.of_nat h))%Z ->
  4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 43 <= 6 * Lp p' ->
  exists h' Z k c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = S (length X) /\
    (Eh [h'] Z + Z.of_nat c = 4 * Eh [h] X + 2)%Z /\ c <= 4 * (mk2 (2 * length X + 1) (length X) + 1) + 32 * length X + 40 /\
    forall l n r, cfgR l n (regP [h] X) (tc t1 *> fzW2 p' Y ([S0]^^(NV2 p' + g) *> r)) -[tm]->*
                  cfgR l (3 * k + n) (regP [h'] Z) (tc tE *> [S0]^^(6 * Lp p' - 3 - c) *> fbehindV p' g r).
Proof.
 exact (frozen_t1_g0_law_hdN (6 * Lp p') Y (fun r => tc (vT2 p') *> [S0]^^(NV2 p' + g) *> r) (fun r => fbehindV p' g r) (wake_touchV p' Y Hp EY g) h X).
Qed.
End VCell2.
End lin3e133_vcell.

Module lin3e133_foldv.
Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e17_val lin3e82_word lin3e51_wake lin3e93_frz lin3e93_sweep lin3e107_cons
 lin3e107_cfold lin3e126_dv lin3e126_foldz lin3e131_frzv3 lin3s3_vdesc lin3e52_even lin3e131_foldw lin3e133_vlife lin3e133_vcell.
Section FoldV.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = XV p (2 * Lp p - 1).
Definition fzWL (x : nat) : list sym := [S1]^^7 ++ flat (T1 :: Y) ++ tc (vTl p) ++ [S0]^^x.
Lemma fzW_L x r : fzW p Y ([S0]^^x *> r) = fzWL x *> r.
Proof. unfold fzW, fzWL. rewrite rs_flat, !Str_app_assoc. reflexivity. Qed.
Definition fbVL (g : nat) : list sym := trainL (dts p) ++ Dv ++ [S0]^^g.
Lemma fbehindV_L g r : fbehindV p g r = fbVL g *> r.
Proof. unfold fbehindV, fbVL. rewrite trainR_L, !Str_app_assoc. reflexivity. Qed.
Lemma fbVL_len g : length (fbVL g) = tlenN (dtsN p) + (10 + g).
Proof. unfold fbVL. rewrite !length_app, len_p1, <- dts_dtsN, trainL_len. reflexivity. Qed.
Lemma fzWL_len g : length (fzWL (NV p + g)) = 8 * Lp p + 4 * p + 14 + g.
Proof.
  unfold fzWL. rewrite !length_app, !len_p1, flat_len. pose proof (NV_closed p Hp) as E. unfold clV, vTl in *. rewrite <- EY in E.
  unfold tlen in E. cbn [rl rtl] in *. lia.
Qed.
Definition vfrzV (s : sst) : option sst :=
  match s with
  | (K1, Hd, q, Iv) => if Nat.eqb (bres Iv) 1 then frz1F Hd q Iv p else None
  | (KV, Hd, q, Iv) => if (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool then frzv3F Hd q Iv p else None
  | _ => None
  end.
Theorem vfrzV_ok g s s1 : vfrzV s = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzW p Y ([S0]^^(NV p + g) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> fbehindV p g r) /\
  n' + clS s1 W' + N.to_nat G' + length (fbVL g) = n + clS s W + N.to_nat G + length (fzWL (NV p + g)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. unfold vfrzV in HV.
  destruct k; try discriminate HV.
  -
    destruct (Nat.eqb (bres Iv) 1) eqn:CO; [|discriminate HV].
    pose proof HR as (Hne & LW & HH & HE). cbn [cfgS clS kT isV] in *. apply Nat.eqb_eq in CO.
    unfold frz1F in HV. cbv zeta in HV.
    assert (ER : Z.of_N (6 * LpN p) = Z.of_nat (6 * Lp p)) by (rewrite LpN_eq; lia).
    destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
    + destruct ((1 <=? Z.of_nat q) && (8 <=? lval [] q Iv) && (2 * lval [] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 40 <=? 8 * p4 q)
                && (4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 8 + 6 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools.
      destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
      rewrite CO in *.
      destruct (vword_t1_g1_law_nil p Y Hp EY g X ltac:(clear - H LX;lia) ltac:(clear - EL H2;lia) ltac:(rewrite LX; (clear - EL H1;lia)) ltac:(rewrite LX; (clear - ER H0;lia)))
        as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
      assert (ES : s1 = (K1, [h'], q, -2 * Iv - 34 + 4 * 4 ^ Z.of_nat q - Z.of_nat (6 * Lp p - 6))%Z).
      { destruct (0 <=? -2 * Iv - 34 + 4 * 4 ^ Z.of_nat q - (4 * (Z.of_nat (mf q) + 1) + 32 * Z.of_nat q + 8))%Z eqn:C2.
        - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
        - destruct (-2 * Iv - 34 + 4 * 4 ^ Z.of_nat q <? -5 * Z.of_nat q)%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV. subst s1.
          rewrite D1 by lia. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC K1 [] Iv W G K1 [h'] q (-2 * Iv - 34 + 4 * 4 ^ Z.of_nat q)%Z (6 * Lp p - 6) (4 * (mf q + 1) + 32 * q + 8) X
               (fun r => fzW p Y ([S0]^^(NV p + g) *> r)) (fun r => fbehindV p g r) _ _ (fun r => fzW_L (NV p + g) r) (fun r => fbehindV_L g r)).
      * intros l n r. rewrite CO. apply R.
      * clear - ER H0 LW;lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [(clear - A3;lia)|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
        split; [lia|]. split; [lia|]. rewrite CO. exact RL.
    + destruct ((Z.of_nat hd <=? 1) && (8 <=? lval [hd] q Iv)
                && (2 * lval [hd] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 44 <=? 8 * p4 q * (Z.of_nat hd + 1))
                && (4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 18 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV.
      destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
      rewrite CO in *.
      destruct (vword_t1_g1_law_hd p Y Hp EY g hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
        as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      assert (ES : s1 = (K1, [], S q, -2 * Iv - 34 + 8 * 4 ^ Z.of_nat q - Z.of_nat (6 * Lp p - 6))%Z).
      { subst s1. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC K1 [hd] Iv W G K1 [] (S q) (-2 * Iv - 34 + 8 * 4 ^ Z.of_nat q)%Z (6 * Lp p - 6) (4 * (mf q + 1) + 12 * q + 12) X
               (fun r => fzW p Y ([S0]^^(NV p + g) *> r)) (fun r => fbehindV p g r) _ _ (fun r => fzW_L (NV p + g) r) (fun r => fbehindV_L g r)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. rewrite CO. exact RL.
  -
    destruct (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool eqn:CO; [|discriminate HV].
    pose proof HR as (Hne & LW & HH & HE). cbn [cfgS clS kT isV] in *.
    assert (Hgg : 2 <= bres Iv <= 3) by (apply orb_true_iff in CO as [CO|CO]; apply Nat.eqb_eq in CO; lia).
    unfold frzv3F in HV. cbv zeta in HV.
    assert (ER : Z.of_N (6 * LpN p) = Z.of_nat (6 * Lp p)) by (rewrite LpN_eq; lia).
    destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
    + destruct ((2 <=? Z.of_nat q) && (24 <=? lval [] q Iv) && (lval [] q Iv + 8 * (mv3Z (2 * Z.of_nat q - 1) (Z.of_nat q) + 1) + 64 * Z.of_nat q <=? 4 * p4 q)
                && (4 * (mv3Z (2 * Z.of_nat q - 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools.
      replace (2 * Z.of_nat q - 1)%Z with (Z.of_nat (2 * q - 1)) in * by lia. rewrite mv3_Z in *.
      destruct (landingC KV [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
      destruct (vword_V_g23_law_nil p Y Hp EY g (bres Iv) X Hgg ltac:(clear - H LX;lia) ltac:(clear - EL H2;lia) ltac:(rewrite LX; (clear - EL H1;lia)) ltac:(rewrite LX; (clear - ER H0;lia)))
        as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      assert (EF2 : (Eh [h'] Z + Z.of_nat c = (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q) / 2)%Z).
      { assert (E2 : (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q = 2 * (Eh [h'] Z + Z.of_nat c))%Z) by lia. rewrite E2, Z.mul_comm, Z.div_mul by lia. reflexivity. }
      destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
      assert (LZ : length Z = q - 1) by lia.
      assert (ES : s1 = (KE, [h'], (q - 1)%nat, (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q) / 2 - Z.of_nat (6 * Lp p))%Z).
      { destruct (0 <=? (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q) / 2 - (4 * (Z.of_nat (mv3 (2 * q - 1) q) + 1) + 32 * Z.of_nat q))%Z eqn:C2.
        - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
        - destruct ((- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q) / 2 <? -5 * (Z.of_nat q - 1))%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV. subst s1.
          rewrite D1 by lia. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC KV [] Iv W G KE [h'] (q - 1) ((- Iv + 3 * Z.of_nat (bres Iv) + 4 + 2 * 4 ^ Z.of_nat q) / 2)%Z (6 * Lp p) (4 * (mv3 (2 * q - 1) q + 1) + 32 * q) X
               (fun r => fzW p Y ([S0]^^(NV p + g) *> r)) (fun r => fbehindV p g r) _ _ (fun r => fzW_L (NV p + g) r) (fun r => fbehindV_L g r)).
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; (clear - A3 H;lia)|]. split; [exact LZ|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
        split; [exact EF2|]. split; [lia|]. exact RL.
    + destruct ((Z.of_nat hd <=? 1) && (1 <=? Z.of_nat q) && (24 <=? lval [hd] q Iv)
                && (lval [hd] q Iv + 8 * (mv3Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 24 * Z.of_nat q <=? 4 * p4 q * (Z.of_nat hd + 1))
                && (4 * (mv3Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools.
      apply Some_inj in HV.
      replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia. rewrite mv3_Z in *.
      destruct (landingC KV [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
      destruct (vword_V_g23_law_hd p Y Hp EY g (bres Iv) hd X Hgg ltac:(clear - H;lia) HXne ltac:(clear - EL H2;lia) ltac:(rewrite LX; (clear - EL H1;lia)) ltac:(rewrite LX; (clear - ER H0;lia)))
        as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      assert (EF2 : (Eh [] Z + Z.of_nat c = (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 4 * 4 ^ Z.of_nat q) / 2)%Z).
      { assert (E2 : (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 4 * 4 ^ Z.of_nat q = 2 * (Eh [] Z + Z.of_nat c))%Z) by lia. rewrite E2, Z.mul_comm, Z.div_mul by lia. reflexivity. }
      assert (ES : s1 = (KE, [], q, (- Iv + 3 * Z.of_nat (bres Iv) + 4 + 4 * 4 ^ Z.of_nat q) / 2 - Z.of_nat (6 * Lp p))%Z).
      { subst s1. repeat f_equal. lia. }
      rewrite ES.
      apply (fin_stepC KV [hd] Iv W G KE [] q ((- Iv + 3 * Z.of_nat (bres Iv) + 4 + 4 * 4 ^ Z.of_nat q) / 2)%Z (6 * Lp p) (4 * (mv3 (2 * q) q + 1) + 12 * q) X
               (fun r => fzW p Y ([S0]^^(NV p + g) *> r)) (fun r => fbehindV p g r) _ _ (fun r => fzW_L (NV p + g) r) (fun r => fbehindV_L g r)).
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [reflexivity|].
        split; [exact EF2|]. split; [lia|]. exact RL.
Qed.
Definition vwordV (s : sst) (g : N) : option sst :=
  match vfrzV s with Some s1 => vobjZ s1 (ZV (dtsN p) g) | None => None end.
Theorem vwordV_ok s g s' : vwordV s g = Some s' ->
  StepOKC s (fun r => fzW p Y ([S0]^^(NV p + N.to_nat g) *> r)) (8 * Lp p + 4 * p + 14 + N.to_nat g) s'.
Proof.
  unfold vwordV. destruct (vfrzV s) as [s1|] eqn:E1; [|discriminate]. intro E2.
  pose proof (vobjZC_ok s1 _ s' E2) as B. intros W G HR l n r.
  destruct (vfrzV_ok (N.to_nat g) s s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & C1).
  destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & C2).
  exists W2, G2, n2. split; [exact HR2|]. split.
  - eapply evstep_trans; [exact R1|]. cbn [objZ] in R2. rewrite dts_dtsN in R2. exact R2.
  - rewrite fbVL_len, fzWL_len in C1. cbn [olenZ1] in C2. lia.
Qed.
End FoldV.
Theorem vwordV_fzV p s g s' : 1 <= p -> vwordV p s g = Some s' ->
  StepOKC s (fun r => lin3e52_even.fzV (S p) ([S0]^^(NV p + N.to_nat g) *> r)) (8 * Lp p + 4 * p + 14 + N.to_nat g) s'.
Proof.
  intros Hp H. destruct (fzV_fzW p Hp) as (Y & EY & EF). intros W G HR l n r.
  destruct (vwordV_ok p Y Hp EY s g s' H W G HR l n r) as (W2 & G2 & n2 & A & B & C).
  exists W2, G2, n2. split; [exact A|]. split; [rewrite EF; exact B|exact C].
Qed.
End lin3e133_foldv.

Module lin3e136_foldv.
Import lin3k_phi lin3e93_sweep lin3e107_cfold lin3e52_even lin3e131_foldw lin3e133_vlife lin3e133_foldv.
Inductive vitem := VW (it : witem) | VV (p : nat) (g : N).
Definition itemV (it : vitem) (r : side) : side :=
  match it with VW i => itemW i r | VV p g => lin3e52_even.fzV (S p) ([S0]^^(NV p + N.to_nat g) *> r) end.
Fixpoint itemsV (its : list vitem) (r : side) : side := match its with [] => r | it :: t => itemV it (itemsV t r) end.
Definition ilenV1 (it : vitem) : nat := match it with VW i => ilenW1 i | VV p g => 8 * Lp p + 4 * p + 14 + N.to_nat g end.
Fixpoint ilenV (its : list vitem) : nat := match its with [] => 0 | it :: t => ilenV1 it + ilenV t end.
Definition vitemV (s : sst) (it : vitem) : option sst :=
  match it with VW i => vitemW s i | VV p g => if 1 <=? p then vwordV p s g else None end.
Fixpoint vsweepV (s : sst) (its : list vitem) : option sst :=
  match its with [] => Some s | it :: t => match vitemV s it with Some s1 => vsweepV s1 t | None => None end end.
Lemma vitemVC_ok s it s' : vitemV s it = Some s' -> StepOKC s (itemV it) (ilenV1 it) s'.
Proof.
  destruct it as [i|p g]; cbn [vitemV itemV ilenV1]; intro H.
  - assert (H1 : vsweepW s [i] = Some s') by (cbn [vsweepW]; rewrite H; reflexivity).
    pose proof (sweep_lawCW [i] s s' H1) as L. cbn [itemsW ilenW] in L.
    intros W G HR l n r. destruct (L W G HR l n r) as (W' & G' & n' & A & B & C). exists W', G', n'. split; [exact A|]. split; [exact B|lia].
  - destruct (1 <=? p) eqn:E; [|discriminate]. apply Nat.leb_le in E. exact (vwordV_fzV p s g s' E H).
Qed.
Theorem sweep_lawCV its : forall s s', vsweepV s its = Some s' -> StepOKC s (itemsV its) (ilenV its) s'.
Proof.
  induction its as [|it t IH]; intros s s' H; cbn [vsweepV] in H.
  - apply Some_inj in H. subst s'. intros W G HR l n r. exists W, G, n. split; [exact HR|]. split; [apply evstep_refl|cbn [ilenV]; lia].
  - destruct (vitemV s it) as [s1|] eqn:E; [|discriminate]. cbn [itemsV ilenV].
    exact (StepOKC_trans s _ _ s1 _ _ s' (vitemVC_ok s it s1 E) (IH s1 s' H)).
Qed.
Theorem vsweepV_W its : forall s s', vsweepW s its = Some s' -> vsweepV s (map VW its) = Some s'.
Proof.
  induction its as [|it t IH]; intros s s' H; cbn [vsweepW map vsweepV vitemV] in *; [exact H|].
  destruct (vitemW s it) as [s1|]; [exact (IH s1 s' H)|discriminate].
Qed.
Lemma ilenV_W its : ilenV (map VW its) = ilenW its.
Proof. induction its as [|it t IH]; cbn [map ilenV ilenW ilenV1]; [reflexivity|rewrite IH; reflexivity]. Qed.
End lin3e136_foldv.

Module lin3e240_count.
Import lin3r_rules lin3k_phi lin3e51_wakef lin3e82_word lin3e93_frz lin3e98_frz0 lin3e107_cfold lin3e240_wake lin3e93_sweep.
Definition waking q I := (KE,[],q,I):sst.
Definition wakeV q p I := (wakeF q I-Z.of_nat (6*Lp p))%Z.
Definition awake q p I : sst := (KE,[0],q,wakeV q p I).
Theorem counted_wake q p I g :
 1<=p -> 1<=q -> (8<=I)%Z ->
 (2*I+Z.of_nat (wakeCost q)+10<=8*p4 q)%Z ->
 wakeCost q<=6*Lp p -> (Z.of_nat (wakeCost q)<=wakeF q I)%Z ->
 forall W G, Rep (waking q I) W G -> forall l n r,
 exists W' G' n', Rep (awake q p I) W' G' /\
 cfgS (waking q I) W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(Nfz p+g) *> r)) -[tm]->*
 cfgS (awake q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehind p g r) /\
 n'+clS (awake q p I) W'+N.to_nat G'+length (fbL p g)=
 n+clS (waking q I) W+N.to_nat G+length (fzBL p (Nfz p+g)).
Proof.
 intros P Q H U R B W G T.
 assert (J:(0<=lval [] q I)%Z) by (unfold lval;change (hv []) with 0%Z;lia).
 destruct (landingC KE [] q I W G T J) as (X & _ & L & V & E & Run).
 unfold lval in E. change (hv []) with 0%Z in E.
 destruct (bres_spec I) as (_ & _ & D).
 eapply (fin_stepC KE [] I W G KE [0] q (wakeF q I) (6*Lp p) (wakeCost q)
    X (fun r => fzB p ([S0]^^(Nfz p+g) *> r)) (fbehind p g)
    (fzBL p (Nfz p+g)) (fbL p g) (fzB_L p _) (fbehind_L p g) Run R).
 pose proof (wake_cases p _ g X I P (frz_room0 p)) as A. cbv zeta in A.
 rewrite L in A. apply A;try assumption;lia.
Qed.
End lin3e240_count.

Module lin3e249_wake.
Import lin3r_rules lin3r_round lin3k_phi lin3e17_any lin3e82_word lin3e93_frz lin3e98_frz0 lin3s3_vdesc lin3e133_vlife lin3e133_vcell lin3e240_wake
 lin3e93_sweep.
Lemma wakeV_cases p Y g X I :
 1<=p -> Tp::T1::Y=XV p (2*Lp p-1) ->
 let q:=length X in
 1<=q -> (8<=Ew X)%Z -> (Eh [] X=I+Z.of_nat (bres I))%Z ->
 (2*Ew X+Z.of_nat (wakeCost q)+4<=8*p4 q)%Z ->
 wakeCost q<=6*Lp p -> (Z.of_nat (wakeCost q)<=wakeF q I)%Z ->
 exists Z k c, Z<>[] /\ length Z=q /\ hok [0%nat]=true /\
 (Eh [0%nat] Z+Z.of_nat c=wakeF q I)%Z /\ c<=wakeCost q /\
 forall l n r, cfgK KE [] X l n ([S0]^^(bres I) *> fzW p Y ([S0]^^(NV p+g) *> r)) -[tm]->*
 cfgK KE [0%nat] Z l (3*k+n) ([S0]^^(6*Lp p-c) *> fbehindV p g r).
Proof.
 intros P E q Q H V U R B.
 unfold wakeCost,wakeF,q in *. rewrite p4_eq in U,B |- *.
 assert (J:mf0 (length X)<=mf (length X)) by (unfold mf0,mf;nia).
 destruct (bres_spec I) as (_ & _ & T).
 destruct (bres I) as [|[|[|[|b]]]];[ | | | |lia].
 - destruct (vword_tE_g0_law_nil p Y P E g X Q ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & D & A & M & L & Eq & C & Run).
   assert (h=0) by (apply (proj1 (head_of Z h _ A M D eq_refl));lia).
   subst h. exists Z,k,c. split;[intro W;rewrite W in L;cbn in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   intros. apply progress_evstep. apply Run.
 - destruct (vword_tE_g1_law_nil p Y P E g X Q ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & D & A & M & L & Eq & C & Run).
   assert (h=0) by (apply (proj1 (head_of Z h _ A M D eq_refl));lia).
   subst h. exists Z,k,c. split;[intro W;rewrite W in L;cbn in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
 - destruct (vword_tE_g2_law_nil p Y P E g X Q ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & D & A & M & L & Eq & C & Run).
   assert (h=0) by (apply (proj1 (head_of Z h _ A M D eq_refl));lia).
   subst h. exists Z,k,c. split;[intro W;rewrite W in L;cbn in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
 - destruct (vword_tE_g3_law_nil p Y P E g X Q ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & D & A & M & L & Eq & C & Run).
   assert (h=0) by (apply (proj1 (head_of Z h _ A M D eq_refl));lia).
   subst h. exists Z,k,c. split;[intro W;rewrite W in L;cbn in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
Qed.
End lin3e249_wake.

Module lin3e249_count.
Import lin3r_rules lin3r_round lin3k_phi lin3e82_word lin3e107_cfold lin3e240_wake lin3s3_vdesc lin3e133_vlife lin3e133_foldv lin3e240_count
 lin3e249_wake lin3e93_sweep.
Theorem counted_V q p Y I g :
 Tp::T1::Y=XV p (2*Lp p-1) ->
 1<=p -> 1<=q -> (8<=I)%Z ->
 (2*I+Z.of_nat (wakeCost q)+10<=8*p4 q)%Z ->
 wakeCost q<=6*Lp p -> (Z.of_nat (wakeCost q)<=wakeF q I)%Z ->
 forall W G, Rep (waking q I) W G -> forall l n r,
 exists W' G' n', Rep (awake q p I) W' G' /\
 cfgS (waking q I) W l n ([S0]^^(N.to_nat G) *> fzW p Y ([S0]^^(NV p+g) *> r)) -[tm]->*
 cfgS (awake q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehindV p g r) /\
 n'+clS (awake q p I) W'+N.to_nat G'+length (fbVL p g)=
 n+clS (waking q I) W+N.to_nat G+length (fzWL p Y (NV p+g)).
Proof.
 intros EY P Q H U R B W G T.
 assert (J:(0<=lval [] q I)%Z) by (unfold lval;change (hv []) with 0%Z;lia).
 destruct (landingC KE [] q I W G T J) as (X & _ & L & V & E & Run).
 unfold lval in E. change (hv []) with 0%Z in E.
 destruct (bres_spec I) as (_ & _ & D).
 eapply (fin_stepC KE [] I W G KE [0] q (wakeF q I) (6*Lp p) (wakeCost q)
    X (fun r => fzW p Y ([S0]^^(NV p+g) *> r)) (fbehindV p g)
    (fzWL p Y (NV p+g)) (fbVL p g) (fzW_L p Y _) (fbehindV_L p g) Run R).
 pose proof (wakeV_cases p Y g X I P EY) as A. cbv zeta in A.
 rewrite L in A. apply A;try assumption;lia.
Qed.
End lin3e249_count.

Module lin3e493_accept.
Import Individual62 lin3k_phi lin3b1_jump lin3s7_blk lin3r20_round lin3r20_jumpc lin3e9_unit lin3e9_inv lin3e22_climb lin3e35_kap lin3e92_crossz
 lin3e35_wok lin3e493_head lin3e493_slack.
Local Open Scope N_scope.
Lemma last_word p m : lastP (digit p m)=pD.
Proof.
 unfold digit,body.
 assert (H:altT [pB;pD] m <> []) by (apply altT_ne;discriminate).
 induction p as [|x v IH].
 - cbn [app]. rewrite altT_last by discriminate. reflexivity.
 - cbn [app]. rewrite lastP_cons by (destruct v;[exact H|discriminate]). exact IH.
Qed.
Lemma out_word p m : removelast (digit p m)++[pC;pC]=body p m [pB;pC;pC].
Proof.
 unfold digit,body.
 rewrite removelast_app by (apply altT_ne;discriminate).
 rewrite <-app_assoc,altT_rl by discriminate. rewrite altT_app. reflexivity.
Qed.
Lemma prefix_space ka j d q p m t l s : prefix_ok j d q p -> (3<=m)%nat ->
 (10<=ka)%nat -> (d+2*m=ka)%nat -> (2<=length t)%nat ->
 okS t=Some(l,s) -> 4<=s ->
 exists a b, okS (body p m t)=Some(a,b) /\ N.of_nat (PK ka)<=b.
Proof.
 intros A M K E L T B. destruct (accept_body _ _ _ _ m _ _ _ A M T) as (a & b & U & W).
 exists a,b. split;[exact U|].
 rewrite (plen _ _ _ _ _ _ A) in W. pose proof (proj1 A) as Rq.
 assert (R:exists x,(d+q-2+(2*m+length t)-1=S (S (S (ka-1+x))))%nat).
 { exists (length t+q-5)%nat. lia. }
 destruct R as [x Eq]. rewrite Eq,!LpN_S in W. clear Eq.
 assert (G:LpN (ka-1)<=LpN (ka-1+x)).
 { clear W. induction x as [|x IH];[rewrite Nat.add_0_r;lia|].
   rewrite Nat.add_succ_r,LpN_S. lia. }
 unfold PK,P0K,lK. lia.
Qed.
Theorem prefix_accept ka j d q p m : prefix_ok j d q p -> (3<=m)%nat ->
 (10<=ka)%nat -> (d+2*m=ka)%nat ->
 let h:=(ka+q)%nat in
 Wok (PK ka) h ((AP (PK ka)+1-Z.of_N (Tv (digit p m))) mod mZ h)%Z=true.
Proof.
 intros A U K E h. pose proof (proj1 A) as Rq. assert (K3:(3<=ka)%nat) by lia.
 assert (L:length (digit p m)=h)
   by (unfold digit,h;rewrite (plen _ _ _ _ _ _ A);cbn [length];lia).
 assert (D:NF (digit p m)).
 { unfold digit,body. apply NF_app. split;[exact (proj1 (proj2 (proj2 A)))|].
   apply altT_NF. repeat constructor. }
 assert (M:(Z.of_N (Tv (digit p m)) mod 4=0)%Z).
 { rewrite <-N2Z.inj_0. change 4%Z with (Z.of_N 4). rewrite <-N2Z.inj_mod,Tv_mod4. reflexivity. }
 assert (R:(0<=Z.of_N (Tv (digit p m))<mZ h)%Z).
 { pose proof (Tv_ub (digit p m)) as T. rewrite L in T. unfold mZ.
   change 4%Z with (Z.of_N 4). rewrite <-nat_N_Z,<-N2Z.inj_pow. lia. }
 destruct (Ym_c _ _ h (APmod4 ka K3) M R) as (X & Y).
 destruct (prefix_space ka j d q p m [pB;pD] 21 7 A U K E ltac:(cbn;(clear - R h;lia)) eq_refl ltac:(clear - R h;lia)) as (a & b & AA & B).
 destruct (prefix_space ka j d q p m [pB;pC;pC] 85 32 A U K E ltac:(cbn;lia) eq_refl ltac:(lia)) as (f & g & F & G).
 apply (Wok_word _ _ _ (digit p m) a b f g).
 - unfold h. clear - K R Rq h;lia.
 - unfold h,PK,P0K. pose proof (lK_lin ka ltac:(lia)). clear - H K R Rq h;lia.
 - exact X.
 - rewrite Y,N2Z.id. reflexivity.
 - exact D.
 - exact L.
 - apply last_word.
 - exact AA.
 - rewrite out_word. exact F.
 - lia.
 - clear - G K M R Rq X Y h;lia.
Qed.
End lin3e493_accept.

Module lin3e471_wake.
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e17_any lin3e51_wakef lin3e82_word lin3e93_frz lin3e98_frz0 lin3e133_frzb lin3e107_cfold
 lin3e93_sweep.
Definition head_cost q := 4*(mf q+1)+12*q+12.
Definition head_value q I := (-2*I-4+8*p4 q)%Z.
Lemma head_cases p N g h X I :
 1<=p -> N+rl (Tp::T1::fzr p)=8*Lp p+4*p+12 ->
 let q:=length X in
 h<=1 -> (8<=Ew X)%Z -> (Eh [h] X=I+Z.of_nat (bres I))%Z ->
 (2*Ew X+Z.of_nat (head_cost q)+4<=8*p4 q*(Z.of_nat h+1))%Z ->
 head_cost q<=6*Lp p ->
 exists Z k c, Z<>[] /\ length Z=S q /\ hok []=true /\
 (Eh [] Z+Z.of_nat c=head_value q I)%Z /\ c<=head_cost q /\
 forall l n r, cfgK KE [h] X l n ([S0]^^(bres I) *> fzB p ([S0]^^(N+g) *> r)) -[tm]->*
 cfgK KE [] Z l (3*k+n) ([S0]^^(6*Lp p-c) *> fbehind p g r).
Proof.
 intros P E q Hh H V U R.
 unfold head_cost,head_value,q in *. rewrite p4_eq in U |- *.
 assert (J:mf0 (length X)<=mf (length X)) by (unfold mf0,mf;nia).
 destruct (bres_spec I) as (_ & _ & T).
 destruct (bres I) as [|[|[|[|b]]]];[ | | | |lia].
 - destruct (frozen_tE_g0_law_hd p P N g E h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   intros. apply progress_evstep. apply Run.
 - destruct (frozen_tE_g1_law_hd p P N g E h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
 - destruct (frozen_tE_g2_law_hd p P N g E h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
 - destruct (frozen_tE_g3_law_hd p P N g E h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
Qed.
Definition woke q p I := (KE,[],S q,(head_value q I-Z.of_nat (6*Lp p))%Z):sst.
Theorem counted_head q p I h g :
 1<=p -> h<=1 -> (8<=lval [h] q I)%Z ->
 (2*lval [h] q I+Z.of_nat (head_cost q)+4<=8*p4 q*(Z.of_nat h+1))%Z ->
 head_cost q<=6*Lp p ->
 forall W G, Rep (KE,[h],q,I) W G -> forall l n r,
 exists W' G' n', Rep (woke q p I) W' G' /\
 cfgS (KE,[h],q,I) W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(Nfz p+g) *> r)) -[tm]->*
 cfgS (woke q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehind p g r) /\
 n'+clS (woke q p I) W'+N.to_nat G'+length (fbL p g)=
 n+clS (KE,[h],q,I) W+N.to_nat G+length (fzBL p (Nfz p+g)).
Proof.
 intros P Hh H U R W G T.
 destruct (landingC KE [h] q I W G T ltac:(lia)) as (X & _ & L & V & E & Run).
 eapply (fin_stepC KE [h] I W G KE [] (S q) (head_value q I) (6*Lp p) (head_cost q)
    X (fun r => fzB p ([S0]^^(Nfz p+g) *> r)) (fbehind p g)
    (fzBL p (Nfz p+g)) (fbL p g) (fzB_L p _) (fbehind_L p g) Run R).
 pose proof (head_cases p _ g h X I P (frz_room0 p)) as A. cbv zeta in A.
 rewrite L in A. apply A;try assumption;lia.
Qed.
End lin3e471_wake.

Module lin3e471_margin.
Import lin3k_phi lin3b1_jump lin3e19_can lin3e82_word lin3e105_skel lin3e111_marg lin3e471_wake lin3e93_sweep.
Lemma head_bound q : (Z.of_nat (head_cost q)+20<=BQ q)%Z.
Proof.
 unfold head_cost,BQ. cbv zeta. rewrite mf_Z. polys q. rewrite mf_Z in *. lia.
Qed.
Lemma head_room p : frzroom KE p=Z.of_nat (6*Lp p).
Proof. unfold frzroom. cbn [isV]. rewrite LpN_eq. lia. Qed.
Lemma head_margin h q I p m :
 Mg (KE,[h],q,I) m -> (BQ q<=m)%Z -> (BQ q<=frzroom KE p)%Z ->
 h<=1 /\ (8<=lval [h] q I)%Z /\
 (2*lval [h] q I+Z.of_nat (head_cost q)+4<=8*p4 q*(Z.of_nat h+1))%Z /\
 head_cost q<=6*Lp p /\
 Mg (woke q p I) (frzM KE m (frzroom KE p)) /\
 (2*zl (woke q p I)=4*zl (KE,[h],q,I))%Z.
Proof.
 intros [H M] B R. pose proof (head_bound q). rewrite head_room in *.
 pose proof (p4S' q). pose proof (p4_pos q). pose proof (bres_lt I).
 unfold lval,woke,frzM,head_value. cbn [hv isV Mg zl].
 destruct h as [|[|h]]; [ | |lia]; cbn [Z.of_nat] in M |- *; repeat split;lia.
Qed.
Definition new_res b := if Nat.even b then 2 else 0.
Lemma head_res q I p :
 bres (head_value q I-Z.of_nat (6*Lp p))=new_res (bres I).
Proof.
 pose proof (LpN_m4 p) as L. rewrite LpN_eq in L.
 unfold head_value. destruct (bres_spec I) as (d & D & M).
 destruct (bres_spec (-2*I-4+8*p4 q-Z.of_nat (6*Lp p))) as (j & J & H).
 destruct (bres I) as [|[|[|[|b]]]];cbn [new_res Nat.even];lia.
Qed.
End lin3e471_margin.

Module lin3f79_pot.
Import lin3k_phi lin3b1_jump lin3e17_val lin3e17_any lin3e82_word lin3e51_blife lin3e51_wakef lin3e51_vbf lin3e93_sweep lin3e107_sweep lin3e107_cons
 lin3e107_cfold lin3e126_foldz lin3e131_foldw lin3e133_foldv.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Local Opaque p4 lval mqZ mdZ mrZ mfZ.
Definition ivS (s:sst) : Z := let '(_,_,_,Iv) := s in Iv.
Definition szS (s:sst) : nat := let '(_,_,q,_) := s in q.
Definition rho (s:sst) : nat := let '(k,Hd,q,_) := s in (2*q+length Hd+(if isV k then 0 else 2))%nat.
Definition Phi (s:sst) : Z := 16384*2^(Z.of_nat (rho s)).
Definition Law (s:sst) (len:nat) (s':sst) : Prop := 16*ivS s'+Z.of_nat len<=16*ivS s+Phi s'-Phi s.
Lemma Law_refl s : Law s 0 s.
Proof. unfold Law. lia. Qed.
Lemma Law_trans s a s1 b s2 : Law s a s1 -> Law s1 b s2 -> Law s (a+b) s2.
Proof. unfold Law. lia. Qed.
Lemma p4_gt q : 0<p4 q.
Proof. rewrite p4_eq. apply Z.pow_pos_nonneg;lia. Qed.
Lemma p4_suc q : p4 (S q)=4*p4 q.
Proof. rewrite !p4_eq. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. Qed.
Lemma phi_ge s : 16384*p4 (szS s)<=Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. unfold Phi. cbn [szS rho].
 assert (p4 q<=2^Z.of_nat (2*q+length Hd+(if isV k then 0 else 2))).
 { rewrite p4_eq. change 4 with (2^2). rewrite <-Z.pow_mul_r by lia. apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
Lemma phi_step s s' : (rho s+1<=rho s')%nat -> 2*Phi s<=Phi s'.
Proof.
 intro H. unfold Phi.
 assert (2*2^Z.of_nat (rho s)<=2^Z.of_nat (rho s')).
 { rewrite <-Z.pow_succ_r by lia. apply Z.pow_le_mono_r;lia. }
 lia.
Qed.
Lemma law_key s s' c : (rho s+1<=rho s')%nat -> 16*ivS s'+c-16*ivS s<=16384*p4 (szS s) ->
 16*ivS s'+c<=16*ivS s+Phi s'-Phi s.
Proof. intros H A. pose proof (phi_step s s' H). pose proof (phi_ge s). lia. Qed.
Lemma Ew_ub W : Ew W<=4^Z.of_nat (S (length W))-4.
Proof.
 induction W as [|x v IH].
 - cbn [Ew length]. change (4^Z.of_nat 1) with 4. lia.
 - cbn [Ew length]. rewrite (p4S (S (length v))).
   assert (0<4^Z.of_nat (S (length v))) by (apply Z.pow_pos_nonneg;lia).
   set (P:=4^Z.of_nat (S (length v))) in *. destruct x;cbn [edg];lia.
Qed.
Lemma rep_up k Hd q Iv W G : Rep (k,Hd,q,Iv) W G -> hok Hd=true /\ Iv<=4*p4 q.
Proof.
 intros (Hne & LW & HH & HE). split;[exact HH|].
 pose proof (Ew_ub W) as U. unfold Eh in HE. rewrite LW in *. rewrite p4_eq.
 rewrite (p4S q) in *. assert (0<4^Z.of_nat q) by (apply Z.pow_pos_nonneg;lia).
 assert (0<=hv Hd) by (destruct Hd as [|a [|b t]];cbn [hv];lia).
 assert (0<=hv Hd*(4*4^Z.of_nat q)) by nia. lia.
Qed.
Lemma low_iv Hd q Iv : hok Hd=true -> -4<=lval Hd q Iv -> -7-4*p4 q<=Iv.
Proof.
Local Transparent lval.
unfold lval,bres. intros HH L. pose proof (Z.mod_pos_bound (-Iv) 4 ltac:(lia)) as B.
 pose proof (p4_gt q) as P. rewrite p4_suc in L.
 destruct Hd as [|a [|c t]];cbn [hok hv] in *;[lia| |discriminate].
 apply Nat.leb_le in HH. assert (Z.of_nat a*(4*p4 q)<=4*p4 q) by nia. lia.
Local Opaque lval.
Qed.
Lemma bres_lt Iv : (bres Iv<4)%nat.
Proof. destruct (bres_spec Iv) as (d & _ & B). exact B. Qed.
Ltac brk H :=
 repeat (match type of H with context[match ?x with _ => _ end] => destruct x eqn:? end;try discriminate H).
Ltac props :=
 repeat match goal with
 | E:(_ && _)%bool=true |- _ => apply andb_prop in E;destruct E
 | E:(_ <=? _)%Z=true |- _ => apply Z.leb_le in E
 | E:(_ <? _)%Z=true |- _ => apply Z.ltb_lt in E
 | E:(_ <=? _)%nat=true |- _ => apply Nat.leb_le in E
 | E:(_ <? _)%nat=true |- _ => apply Nat.ltb_lt in E
 end.
Ltac getS H s' := apply (f_equal (fun o => match o with Some x => x | None => s' end)) in H;cbv beta iota in H;subst s'.
Ltac fin HH q :=
 first [cbn [hok] in HH;discriminate HH
 |apply law_key;[cbn [rho isV length];lia|cbn [ivS szS];pose proof (p4_gt q);try rewrite !p4_suc;lia]].
Lemma vmk_law s h s' W G : vmk s h=Some s' -> Rep s W G -> Law s (6+N.to_nat h) s'.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. unfold Law. unfold vmk in H. cbv zeta in H.
 brk H;props;getS H s';fin HH q.
Qed.
Lemma vend_law s o g s' W G : vend s o g=Some s' -> Rep s W G -> Law s (length (endc o)+N.to_nat g) s'.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. unfold Law. unfold vend in H. cbv zeta in H.
 assert (EL:(length (endc o)<=15)%nat) by (destruct o;cbv;lia). revert EL. generalize (length (endc o)). intros c EL.
 brk H;props;getS H s';fin HH q.
Qed.
Lemma vendV_law s g s' W G : vendV s g=Some s' -> Rep s W G -> Law s (10+N.to_nat g) s'.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. unfold Law. unfold vendV in H.
 brk H;props;getS H s';fin HH q.
Qed.
Lemma cellsB p g2 : bchk p g2=true ->
 Z.of_nat (length (fzBL p (N.to_nat g2)))<=14+Z.of_N (g2-bneed p)+16*Z.of_N (6*LpN p)+1000.
Proof.
 intro H. destruct (bchk_ok p g2 H) as (Hp & Hg & _ & HN).
 unfold fzBL. rewrite !length_app,flat_len,!len_p1. cbn [rl rtl] in *. pose proof (Lp_ge p). rewrite LpN_eq. lia.
Qed.
Lemma cellsV p g2 : bchkV p g2=true ->
 Z.of_nat (length (fzBL p (N.to_nat g2)))<=14+Z.of_N (g2-bneedV p)+16*Z.of_N (6*LpN (p-1))+1000.
Proof.
 intro H. destruct (bchkV_ok p g2 H) as (Hp & Hg & _ & Y & EY & EF & HN).
 unfold fzBL. rewrite EF. rewrite !length_app,flat_len,!len_p1. cbn [rl rtl] in *.
 pose proof (Lp_ge (p-1)). rewrite LpN_eq. lia.
Qed.
Lemma cellsG p g2 : bchkG p g2=true ->
 Z.of_nat (length (fzBL p (N.to_nat g2)))<=14+Z.of_N (g2-bneedG p)+16*Z.of_N (6*LpN (p-1))+1000.
Proof.
 intro H. destruct (bchkG_ok p g2 H) as (Hp & Hg & _ & Y & EY & EF & HN).
 unfold fzBL. rewrite EF. rewrite !length_app,flat_len,!len_p1. cbn [rl rtl] in *.
 pose proof (Lp_ge (p-1)). rewrite LpN_eq. lia.
Qed.
Ltac cells :=
 repeat match goal with
 | E:bchk ?p ?g=true |- _ => pose proof (cellsB p g E);clear E
 | E:bchkV ?p ?g=true |- _ => pose proof (cellsV p g E);clear E
 | E:bchkG ?p ?g=true |- _ => pose proof (cellsG p g E);clear E
 end.
Ltac fin2 HH q :=
 first [cbn [hok] in HH;discriminate HH
 |match goal with |- 16*ivS ?s1+?A<=16*ivS ?s+?B+Phi _-Phi _ =>
    enough (16*ivS s1+(A-B)<=16*ivS s+Phi s1-Phi s) by lia end;
  apply law_key;[cbn [rho isV length];lia|cbn [ivS szS];pose proof (p4_gt q);try rewrite !p4_suc;lia]].
Lemma vfrzX_law s p g2 s1 W G : vfrzX s p g2=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g2)))
 <=16*ivS s+Z.of_nat (length (fbL (pX s p) (N.to_nat (g2-bnX s p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. rewrite fbL_len. unfold vfrzX in H. cbv zeta in H.
 destruct k;cbn [pX bnX kOf isV];[unfold vfrz in H;cbv zeta in H| |];
  brk H;props;cells;getS H s1;fin2 HH q.
Qed.
Lemma vfrzZ_law s p g2 s1 W G : vfrzZ s p g2=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g2)))
 <=16*ivS s+Z.of_nat (length (fbL (pZ s p) (N.to_nat (g2-bnZ s p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. unfold vfrzZ in H. unfold pZ,bnZ,isZ.
 destruct k;try exact (vfrzX_law _ p g2 s1 W G H HR).
 destruct (Nat.eqb (bres Iv) 2) eqn:CO;[|exact (vfrzX_law _ p g2 s1 W G H HR)].
 destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. rewrite fbL_len. unfold frz2F in H.
 brk H;props;cells;getS H s1;fin2 HH q.
Qed.
Lemma vfrzW_law s p g2 s1 W G : vfrzW s p g2=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (length (fzBL p (N.to_nat g2)))
 <=16*ivS s+Z.of_nat (length (fbL (pW s p) (N.to_nat (g2-bnW s p))))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. unfold vfrzW in H. unfold pW,bnW,isW.
 destruct k;try exact (vfrzZ_law _ p g2 s1 W G H HR).
 - destruct (Nat.eqb (bres Iv) 1) eqn:CO;[|exact (vfrzZ_law _ p g2 s1 W G H HR)].
   destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
   pose proof (low_iv Hd q Iv HH) as LO. pose proof (bres_lt Iv) as BL. cbv beta iota. rewrite fbL_len. unfold frz1F in H. cbv zeta in H.
   brk H;props;cells;getS H s1;fin2 HH q.
 - destruct (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool eqn:CO;[|exact (vfrzZ_law _ p g2 s1 W G H HR)].
   destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
   pose proof (low_iv Hd q Iv HH) as LO. pose proof (bres_lt Iv) as BL. cbv beta iota. rewrite fbL_len. unfold frzv3F in H. cbv zeta in H.
   brk H;props;cells;getS H s1;fin2 HH q.
Qed.
Lemma vfrzV_law p s s1 W G g : vfrzV p s=Some s1 -> Rep s W G ->
 16*ivS s1+Z.of_nat (8*Lp p+4*p+14+g)<=16*ivS s+Z.of_nat (tlenN (dtsN p)+(10+g))+Phi s1-Phi s.
Proof.
 destruct s as [[[k Hd] q] Iv]. intros H HR. unfold vfrzV in H.
 destruct (rep_up _ _ _ _ _ _ HR) as [HH UP].
 pose proof (low_iv Hd q Iv HH) as LO. pose proof (bres_lt Iv) as BL.
 pose proof (Lp_ge p) as LG. pose proof (LpN_eq p) as LE.
 destruct k;try discriminate H.
 - destruct (Nat.eqb (bres Iv) 1) eqn:CO;[|discriminate H]. unfold frz1F in H. cbv zeta in H.
   brk H;props;getS H s1;fin2 HH q.
 - destruct (Nat.eqb (bres Iv) 2 || Nat.eqb (bres Iv) 3)%bool eqn:CO;[|discriminate H]. unfold frzv3F in H. cbv zeta in H.
   brk H;props;getS H s1;fin2 HH q.
Qed.
End lin3f79_pot.

Module lin3f39_nil.
Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3e19_can lin3e17_any lin3e15_psi lin3e51_wakef lin3e82_word lin3e93_frz lin3e98_frz0
 lin3e133_frzb lin3e107_cfold lin3e471_margin lin3e93_sweep.
Definition nil_cost q := 4*(mf q+1)+32*q+8.
Definition nil_value q I := (-2*I-4+4*p4 q)%Z.
Lemma nil_cases p N g X I :
 1<=p -> N+rl (Tp::T1::fzr p)=8*Lp p+4*p+12 ->
 let q:=length X in
 1<=q -> (8<=Ew X)%Z -> (Eh [] X=I+Z.of_nat (bres I))%Z ->
 (2*Ew X+Z.of_nat (nil_cost q)+4<=8*p4 q)%Z ->
 nil_cost q<=6*Lp p ->
 exists h Z k c, h<=1 /\ okG Z /\ (1<=idx Z)%N /\ length Z=q /\
 (Eh [h] Z+Z.of_nat c=nil_value q I)%Z /\ c<=nil_cost q /\
 forall l n r, cfgK KE [] X l n ([S0]^^(bres I) *> fzB p ([S0]^^(N+g) *> r)) -[tm]->*
 cfgK KE [h] Z l (3*k+n) ([S0]^^(6*Lp p-c) *> fbehind p g r).
Proof.
 intros P E q Q H V U R.
 unfold nil_cost,nil_value,q in *. rewrite p4_eq in U |- *.
 assert (J:mf0 (length X)<=mf (length X)) by (unfold mf0,mf;nia).
 destruct (bres_spec I) as (_ & _ & T).
 destruct (bres I) as [|[|[|[|b]]]];[ | | | |lia].
 - destruct (frozen_tE_g0_law_nil p P N g E X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
   intros. apply progress_evstep. apply Run.
 - destruct (frozen_tE_g1_law_nil p P N g E X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
 - destruct (frozen_tE_g2_law_nil p P N g E X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
 - destruct (frozen_tE_g3_law_nil p P N g E X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
Qed.
Definition nilHead q I h :=
 ((Z.of_nat (nil_cost q)<=nil_value q I)%Z -> h=0) /\ ((nil_value q I< -5*Z.of_nat q)%Z -> h=1).
Theorem counted_nil q p I g :
 1<=p -> 1<=q -> (8<=lval [] q I)%Z ->
 (2*lval [] q I+Z.of_nat (nil_cost q)+4<=8*p4 q)%Z ->
 nil_cost q<=6*Lp p ->
 forall W G, Rep (KE,[],q,I) W G ->
 exists h, h<=1 /\ nilHead q I h /\
 forall l n r,
 exists W' G' n', Rep (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z) W' G' /\
 cfgS (KE,[],q,I) W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(Nfz p+g) *> r)) -[tm]->*
 cfgS (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z) W' l n' ([S0]^^(N.to_nat G') *> fbehind p g r) /\
 n'+clS (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z) W'+N.to_nat G'+length (fbL p g)=
 n+clS (KE,[],q,I) W+N.to_nat G+length (fzBL p (Nfz p+g)).
Proof.
 intros P Q H U R W G T.
 destruct (landingC KE [] q I W G T ltac:(lia)) as (X & _ & L & V & E & Run).
 pose proof (nil_cases p _ g X I P (frz_room0 p)) as A. cbv zeta in A.
 rewrite L in A.
 destruct (A Q ltac:(lia) V ltac:(lia) R) as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Law).
 destruct (head_of Z h _ A1 A2 A0 eq_refl) as [D0 D1]. rewrite A3 in D1.
 exists h. split;[exact A0|]. split;[split;intro;[apply D0|apply D1];lia|].
 eapply (fin_stepC KE [] I W G KE [h] q (nil_value q I) (6*Lp p) (nil_cost q)
    X (fun r => fzB p ([S0]^^(Nfz p+g) *> r)) (fbehind p g)
    (fzBL p (Nfz p+g)) (fbL p g) (fzB_L p _) (fbehind_L p g) Run R).
 exists Z,k,c. split;[intro W0;rewrite W0 in A3;cbn [length] in A3;lia|].
 split;[exact A3|]. split;[cbn [hok];apply Nat.leb_le;exact A0|].
 split;[exact A4|]. split;[exact A5|exact Law].
Qed.
Import lin3e105_skel lin3e111_marg.
Lemma nil_bound q : (Z.of_nat (nil_cost q)+20<=BQ q)%Z.
Proof.
 unfold nil_cost,BQ. cbv zeta. rewrite mf_Z. polys q. rewrite mf_Z in *. lia.
Qed.
Lemma nil_res q I p : 1<=q ->
 bres (nil_value q I-Z.of_nat (6*Lp p))=new_res (bres I).
Proof.
 intro Q. pose proof (LpN_m4 p) as L. rewrite LpN_eq in L.
 unfold nil_value. destruct (bres_spec I) as (d & D & M).
 destruct (bres_spec (-2*I-4+4*p4 q-Z.of_nat (6*Lp p))) as (j & J & H).
 destruct (bres I) as [|[|[|[|b]]]];cbn [new_res Nat.even];lia.
Qed.
Lemma nil_margin q I p m h :
 Mg (KE,[],q,I) m -> (BQ q<=m)%Z -> (BQ q<=frzroom KE p)%Z ->
 h<=1 -> nilHead q I h ->
 (8<=lval [] q I)%Z /\
 (2*lval [] q I+Z.of_nat (nil_cost q)+4<=8*p4 q)%Z /\
 nil_cost q<=6*Lp p /\
 Mg (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z) (frzM KE m (frzroom KE p)) /\
 (zl (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z)=2*zl (KE,[]:list nat,q,I))%Z.
Proof.
 intros M B R Hh [H0 H1]. pose proof (nil_bound q) as NB. rewrite head_room in *.
 pose proof (p4_pos q). pose proof (bres_lt I).
 unfold lval,frzM,nil_value in *. cbn [hv isV Mg zl] in *.
 assert (C:(32*Z.of_nat q+28<=BQ q)%Z) by (unfold nil_cost in NB;lia).
 destruct M as [M|M].
 - assert (h=0) by (apply H0;lia). subst h. cbn [Z.of_nat]. repeat split;lia.
 - assert (h=1) by (apply H1;lia). subst h. cbn [Z.of_nat]. repeat split;lia.
Qed.
Lemma nil_pick q I m :
 Mg (KE,[],q,I) m -> (BQ q<=m)%Z ->
 exists h0, h0<=1 /\ nilHead q I h0 /\ forall h, nilHead q I h -> h=h0.
Proof.
 intros M B. pose proof (nil_bound q) as NB. pose proof (p4_pos q).
 unfold nilHead,nil_value. cbn [Mg] in M.
 assert (C:(32*Z.of_nat q+28<=BQ q)%Z) by (unfold nil_cost in NB;lia).
 destruct M as [M|M].
 - exists 0. split;[lia|]. split;[split;intro;lia|]. intros h [H0 _]. apply H0. lia.
 - exists 1. split;[lia|]. split;[split;intro;lia|]. intros h [_ H1]. apply H1. lia.
Qed.
End lin3f39_nil.

Module lin3f44_vnil.
Import lin3r_rules lin3r_round lin3k_phi lin3e17_any lin3e15_psi lin3e82_word lin3e93_frz lin3e98_frz0 lin3e107_cfold lin3e471_wake lin3f39_nil
 lin3s3_vdesc lin3e133_vlife lin3e133_vcell lin3e133_foldv lin3e93_sweep.
Section VWake.
Variables (p : nat) (Y : list rt).
Hypothesis Hp : 1 <= p.
Hypothesis EY : Tp :: T1 :: Y = XV p (2 * Lp p - 1).
Lemma v_head_cases g h X I :
 let q:=length X in
 h<=1 -> (8<=Ew X)%Z -> (Eh [h] X=I+Z.of_nat (bres I))%Z ->
 (2*Ew X+Z.of_nat (head_cost q)+4<=8*p4 q*(Z.of_nat h+1))%Z ->
 head_cost q<=6*Lp p ->
 exists Z k c, Z<>[] /\ length Z=S q /\ hok []=true /\
 (Eh [] Z+Z.of_nat c=head_value q I)%Z /\ c<=head_cost q /\
 forall l n r, cfgK KE [h] X l n ([S0]^^(bres I) *> fzW p Y ([S0]^^(NV p+g) *> r)) -[tm]->*
 cfgK KE [] Z l (3*k+n) ([S0]^^(6*Lp p-c) *> fbehindV p g r).
Proof.
 intros q Hh H V U R.
 unfold head_cost,head_value,q in *. rewrite p4_eq in U |- *.
 assert (J:mf0 (length X)<=mf (length X)) by (unfold mf0,mf;nia).
 destruct (bres_spec I) as (_ & _ & T).
 destruct (bres I) as [|[|[|[|b]]]];[ | | | |lia].
 - destruct (vword_tE_g0_law_hd p Y Hp EY g h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y0 & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   intros. apply progress_evstep. apply Run.
 - destruct (vword_tE_g1_law_hd p Y Hp EY g h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y0 & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
 - destruct (vword_tE_g2_law_hd p Y Hp EY g h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y0 & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
 - destruct (vword_tE_g3_law_hd p Y Hp EY g h X Hh ltac:(lia) ltac:(lia) ltac:(lia))
     as (Z & k & c & A & M & L & Y0 & C & Run).
   exists Z,k,c. split;[intro W;rewrite W in L;cbn [length] in L;lia|].
   split;[exact L|]. split;[reflexivity|]. split;[lia|]. split;[lia|].
   exact Run.
Qed.
Lemma v_nil_cases g X I :
 let q:=length X in
 1<=q -> (8<=Ew X)%Z -> (Eh [] X=I+Z.of_nat (bres I))%Z ->
 (2*Ew X+Z.of_nat (nil_cost q)+4<=8*p4 q)%Z ->
 nil_cost q<=6*Lp p ->
 exists h Z k c, h<=1 /\ okG Z /\ (1<=idx Z)%N /\ length Z=q /\
 (Eh [h] Z+Z.of_nat c=nil_value q I)%Z /\ c<=nil_cost q /\
 forall l n r, cfgK KE [] X l n ([S0]^^(bres I) *> fzW p Y ([S0]^^(NV p+g) *> r)) -[tm]->*
 cfgK KE [h] Z l (3*k+n) ([S0]^^(6*Lp p-c) *> fbehindV p g r).
Proof.
 intros q Q H V U R.
 unfold nil_cost,nil_value,q in *. rewrite p4_eq in U |- *.
 assert (J:mf0 (length X)<=mf (length X)) by (unfold mf0,mf;nia).
 destruct (bres_spec I) as (_ & _ & T).
 destruct (bres I) as [|[|[|[|b]]]];[ | | | |lia].
 - destruct (vword_tE_g0_law_nil p Y Hp EY g X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
   intros. apply progress_evstep. apply Run.
 - destruct (vword_tE_g1_law_nil p Y Hp EY g X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
 - destruct (vword_tE_g2_law_nil p Y Hp EY g X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
 - destruct (vword_tE_g3_law_nil p Y Hp EY g X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
     as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Run).
   exists h,Z,k,c. repeat split;try assumption;try lia.
Qed.
Theorem counted_vhead q I h g :
 h<=1 -> (8<=lval [h] q I)%Z ->
 (2*lval [h] q I+Z.of_nat (head_cost q)+4<=8*p4 q*(Z.of_nat h+1))%Z ->
 head_cost q<=6*Lp p ->
 forall W G, Rep (KE,[h],q,I) W G -> forall l n r,
 exists W' G' n', Rep (woke q p I) W' G' /\
 cfgS (KE,[h],q,I) W l n ([S0]^^(N.to_nat G) *> fzW p Y ([S0]^^(NV p+g) *> r)) -[tm]->*
 cfgS (woke q p I) W' l n' ([S0]^^(N.to_nat G') *> fbehindV p g r) /\
 n'+clS (woke q p I) W'+N.to_nat G'+length (fbVL p g)=
 n+clS (KE,[h],q,I) W+N.to_nat G+length (fzWL p Y (NV p+g)).
Proof.
 intros Hh H U R W G T.
 destruct (landingC KE [h] q I W G T ltac:(lia)) as (X & _ & L & V & E & Run).
 eapply (fin_stepC KE [h] I W G KE [] (S q) (head_value q I) (6*Lp p) (head_cost q)
    X (fun r => fzW p Y ([S0]^^(NV p+g) *> r)) (fbehindV p g)
    (fzWL p Y (NV p+g)) (fbVL p g) (fun r => fzW_L p Y (NV p+g) r) (fun r => fbehindV_L p g r) Run R).
 pose proof (v_head_cases g h X I) as A. cbv zeta in A.
 rewrite L in A. apply A;try assumption;lia.
Qed.
Theorem counted_vnil q I g :
 1<=q -> (8<=lval [] q I)%Z ->
 (2*lval [] q I+Z.of_nat (nil_cost q)+4<=8*p4 q)%Z ->
 nil_cost q<=6*Lp p ->
 forall W G, Rep (KE,[],q,I) W G ->
 exists h, h<=1 /\ nilHead q I h /\
 forall l n r,
 exists W' G' n', Rep (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z) W' G' /\
 cfgS (KE,[],q,I) W l n ([S0]^^(N.to_nat G) *> fzW p Y ([S0]^^(NV p+g) *> r)) -[tm]->*
 cfgS (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z) W' l n' ([S0]^^(N.to_nat G') *> fbehindV p g r) /\
 n'+clS (KE,[h],q,(nil_value q I-Z.of_nat (6*Lp p))%Z) W'+N.to_nat G'+length (fbVL p g)=
 n+clS (KE,[],q,I) W+N.to_nat G+length (fzWL p Y (NV p+g)).
Proof.
 intros Q H U R W G T.
 destruct (landingC KE [] q I W G T ltac:(lia)) as (X & _ & L & V & E & Run).
 pose proof (v_nil_cases g X I) as A. cbv zeta in A.
 rewrite L in A.
 destruct (A Q ltac:(lia) V ltac:(lia) R) as (h & Z & k & c & A0 & A1 & A2 & A3 & A4 & A5 & Law).
 destruct (head_of Z h _ A1 A2 A0 eq_refl) as [D0 D1]. rewrite A3 in D1.
 exists h. split;[exact A0|]. split;[split;intro;[apply D0|apply D1];lia|].
 eapply (fin_stepC KE [] I W G KE [h] q (nil_value q I) (6*Lp p) (nil_cost q)
    X (fun r => fzW p Y ([S0]^^(NV p+g) *> r)) (fbehindV p g)
    (fzWL p Y (NV p+g)) (fbVL p g) (fun r => fzW_L p Y (NV p+g) r) (fun r => fbehindV_L p g r) Run R).
 exists Z,k,c. split;[intro W0;rewrite W0 in A3;cbn [length] in A3;lia|].
 split;[exact A3|]. split;[cbn [hok];apply Nat.leb_le;exact A0|].
 split;[exact A4|]. split;[exact A5|exact Law].
Qed.
End VWake.
End lin3f44_vnil.
