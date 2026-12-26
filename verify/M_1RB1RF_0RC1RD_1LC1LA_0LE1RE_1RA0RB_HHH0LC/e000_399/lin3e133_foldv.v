From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3k_phi lin3b1_jump lin3e17_val lin3e82_word lin3e51_wake lin3e93_frz lin3e93_sweep lin3e107_cons.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e107_cfold lin3e126_dv lin3e126_foldz lin3e131_frzv3 lin3s3_vdesc lin3e52_even lin3e131_foldw lin3e133_vlife lin3e133_vcell.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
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
      destruct (vword_t1_g1_law_nil p Y Hp EY g X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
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
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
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
      destruct (vword_V_g23_law_nil p Y Hp EY g (bres Iv) X Hgg ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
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
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact LZ|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
        split; [exact EF2|]. split; [lia|]. exact RL.
    + destruct ((Z.of_nat hd <=? 1) && (1 <=? Z.of_nat q) && (24 <=? lval [hd] q Iv)
                && (lval [hd] q Iv + 8 * (mv3Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 24 * Z.of_nat q <=? 4 * p4 q * (Z.of_nat hd + 1))
                && (4 * (mv3Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools.
      apply Some_inj in HV.
      replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia. rewrite mv3_Z in *.
      destruct (landingC KV [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
      destruct (vword_V_g23_law_hd p Y Hp EY g (bres Iv) hd X Hgg ltac:(lia) HXne ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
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
