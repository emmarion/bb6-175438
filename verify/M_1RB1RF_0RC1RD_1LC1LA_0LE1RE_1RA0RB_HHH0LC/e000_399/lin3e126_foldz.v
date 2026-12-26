From BusyCoq Require BB62 Helper TM.
From L3 Require lin3e0_fastphi.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e17_val lin3e82_word lin3e51_wake lin3e51_wakef lin3e51_vbf lin3e51_sweepv lin3e93_frz lin3e93_sweep lin3e107_frzv lin3e107_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e107_cfold lin3e126_frz2 lin3e126_dv.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition mk2Z (n0 q : Z) : Z := (2 * (n0 + 4) * (2 * (n0 + 1) * (q + 1) + 2 * n0 * q + 4 * (n0 + 5) + 1))%Z.
Lemma mk2_Z n0 q : mk2Z (Z.of_nat n0) (Z.of_nat q) = Z.of_nat (mk2 n0 q). Proof. unfold mk2Z, mk2. lia. Qed.
Definition mdvZ (q : Z) : Z := (2 * (2 * q + 1) * (q + 1) + 2 * (2 * q + 3))%Z.
Lemma mdv_Z q : mdvZ (Z.of_nat q) = Z.of_nat (mdv q). Proof. unfold mdvZ, mdv. lia. Qed.
Definition mdeZ (q : Z) : Z := (2 * q * (2 * q + 2) + 4 * (2 * q + 3))%Z.
Lemma mde_Z q : mdeZ (Z.of_nat q) = Z.of_nat (mde q). Proof. unfold mdeZ, mde. lia. Qed.
Definition bneedG (p : nat) : N := 8 * lin3e0_fastphi.LpF (p - 1) + 4 * N.of_nat p + 12 - N.of_nat (fzcl p).
Definition bchkG (p : nat) (g2 : N) : bool :=
  (Nat.leb 3 p && (N.of_nat (fzcl p) <=? 8 * lin3e0_fastphi.LpF (p - 1) + 4 * N.of_nat p + 12)%N && (bneedG p <=? g2)%N)%bool.
Lemma bchkG_ok p g2 : bchkG p g2 = true ->
  (3 <= p)%nat /\ (bneedG p <= g2)%N /\ True /\
  exists Y, Tp :: T1 :: Y = enc (phiO (p - 1) (2 * Lp (p - 1) - 2)) /\ fzr p = T0 :: T1 :: Y /\
    (N.to_nat (bneedG p) + rl (Tp :: T1 :: Y) = 8 * Lp (p - 1) + 4 * (p - 1) + 9)%nat.
Proof.
  unfold bchkG. intro H. apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2].
  apply Nat.leb_le in H1. apply N.leb_le in H2. apply N.leb_le in H3.
  destruct (fzr_split p ltac:(lia)) as (Y & EY & EF).
  pose proof (fzcl_eq p) as EC. rewrite EF in EC. cbn [rl rtl] in EC.
  unfold bneedG in *. rewrite lin3e0_fastphi.LpF_eq in *. rewrite LpN_eq in *.
  split; [exact H1|]. split; [exact H3|]. split; [exact I|].
  exists Y. split; [exact EY|]. split; [exact EF|]. cbn [rl rtl]. lia.
Qed.
Definition isZ (s : sst) : bool := match s with (K1, _, _, Iv) => Nat.eqb (bres Iv) 2 | _ => false end.
Definition pZ (s : sst) (p : nat) : nat := if isZ s then p - 1 else pX s p.
Definition bnZ (s : sst) (p : nat) : N := if isZ s then bneedG p else bnX s p.
Definition frz2F (Hd : list nat) (q : nat) (Iv : Z) (pm : nat) : option sst :=
  match Hd with
  | [hd] => if ((Z.of_nat hd <=? 1) && (0 <=? lval [hd] q Iv)
                && (4 * (mk2Z (2 * Z.of_nat q + 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q + 46 <=? 4 * lval [hd] q Iv + 16 * p4 q * (1 - Z.of_nat hd))
                && (4 * (mk2Z (2 * Z.of_nat q + 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q + 43 <=? Z.of_N (6 * LpN pm)))%Z
            then (if (0 <=? 4 * Iv + 2 - (4 * (mk2Z (2 * Z.of_nat q + 1) (Z.of_nat q) + 1) + 32 * Z.of_nat q + 40))%Z
                  then Some (KE, [0%nat], S q, 4 * Iv + 2 - (Z.of_N (6 * LpN pm) - 3))%Z
                  else if (4 * Iv + 2 <? -5 * (Z.of_nat q + 1))%Z
                       then Some (KE, [1%nat], S q, 4 * Iv + 2 - (Z.of_N (6 * LpN pm) - 3))%Z else None)
            else None
  | _ => if ((1 <=? Z.of_nat q) && (8 <=? lval [] q Iv)
             && (4 * (mk2Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q + 18 <=? 4 * lval [] q Iv)
             && (4 * (mk2Z (2 * Z.of_nat q) (Z.of_nat q) + 1) + 12 * Z.of_nat q + 15 <=? Z.of_N (6 * LpN pm)))%Z
         then Some (KE, [], S q, 4 * Iv + 2 - (Z.of_N (6 * LpN pm) - 3))%Z else None
  end.
Definition vfrzZ (s : sst) (p : nat) (g2 : N) : option sst :=
  match s with
  | (K1, Hd, q, Iv) =>
      if Nat.eqb (bres Iv) 2 then (if bchkG p g2 then frz2F Hd q Iv (p - 1) else None) else vfrzX s p g2
  | _ => vfrzX s p g2
  end.
Tactic Notation "dif" hyp(H) ident(C) := match type of H with (if ?c then _ else _) = _ => destruct c eqn:C; [|try discriminate H] end.
Theorem vfrzZC_ok s p g2 s1 : vfrzZ s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN (pZ s p))) (Db *> [S0]^^(N.to_nat (g2 - bnZ s p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL (pZ s p) (N.to_nat (g2 - bnZ s p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. unfold vfrzZ in HV. unfold pZ, bnZ, isZ.
  destruct k; try exact (vfrzXC_ok _ p g2 s1 HV W G HR).
  destruct (Nat.eqb (bres Iv) 2) eqn:CO; [|exact (vfrzXC_ok _ p g2 s1 HV W G HR)].
  pose proof HR as (Hne & LW & HH & HE). cbn [cfgS clS kT isV] in *. apply Nat.eqb_eq in CO.
  destruct (bchkG p g2) eqn:CB; [|discriminate]. unfold frz2F in HV. destruct (bchkG_ok p g2 CB) as (Hp & Hg2 & _ & Y & EY & EF & HN).
  assert (Eg : N.to_nat g2 = N.to_nat (bneedG p) + N.to_nat (g2 - bneedG p)) by lia.
  assert (ER : Z.of_N (6 * LpN (p - 1)) = Z.of_nat (6 * Lp (p - 1))) by (rewrite LpN_eq; lia).
  assert (EZ : forall x, fzB p x = fzV Y x) by (intro x; unfold fzB, fzV; rewrite EF; reflexivity).
  rewrite dts_dtsN, Eg.
  change (trainR (dts (p - 1)) (Db *> [S0]^^(N.to_nat (g2 - bneedG p)) *> ?r)) with (fbehind (p - 1) (N.to_nat (g2 - bneedG p)) r).
  set (g := N.to_nat (g2 - bneedG p)) in *. set (Nb := N.to_nat (bneedG p)) in *.
  assert (Hp' : 2 <= p - 1) by lia. pose proof (Lp_pos (p - 1)) as HLp.
  destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
  + dif HV C. bools. apply Some_inj in HV.
    replace (2 * Z.of_nat q)%Z with (Z.of_nat (2 * q)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
    destruct (frozen_t1_g2_law_nil (p - 1) Y Hp' EY Nb g HN X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    assert (ES : s1 = (KE, [], S q, 4 * Iv + 2 - Z.of_nat (6 * Lp (p - 1) - 3))%Z) by (subst s1; repeat f_equal; lia).
    rewrite ES.
    apply (fin_stepC K1 [] Iv W G KE [] (S q) (4 * Iv + 2)%Z (6 * Lp (p - 1) - 3) (4 * (mk2 (2 * q) q + 1) + 12 * q + 12) X
             (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind (p - 1) g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L (p - 1) g r)).
    * intros l n r. rewrite CO. apply R.
    * lia.
    * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [reflexivity|].
      split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. cbv beta. rewrite EZ. apply RL.
  + dif HV C. bools.
    replace (2 * Z.of_nat q + 1)%Z with (Z.of_nat (2 * q + 1)) in * by lia. rewrite mk2_Z in *.
    destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
    destruct (frozen_t1_g2_law_hd (p - 1) Y Hp' EY Nb g HN hd X ltac:(lia) HXne ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
      as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
    rewrite LX in *.
    destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
    assert (ES : s1 = (KE, [h'], S q, 4 * Iv + 2 - Z.of_nat (6 * Lp (p - 1) - 3))%Z).
    { dif HV C2.
      - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. repeat f_equal. lia.
      - dif HV C3. bools. apply Some_inj in HV. subst s1. rewrite D1 by lia. repeat f_equal. lia. }
    rewrite ES.
    apply (fin_stepC K1 [hd] Iv W G KE [h'] (S q) (4 * Iv + 2)%Z (6 * Lp (p - 1) - 3) (4 * (mk2 (2 * q + 1) q + 1) + 32 * q + 40) X
             (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind (p - 1) g r) _ _ (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L (p - 1) g r)).
    * intros l n r. rewrite CO. apply R.
    * lia.
    * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [exact A3|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
      split; [lia|]. split; [lia|]. rewrite CO. intros l0 n0 r0. cbv beta. rewrite EZ. apply RL.
Qed.
Definition vendV (s : sst) (g : N) : option sst :=
  match s with
  | (K1, Hd, q, Iv) =>
      if Nat.eqb (bres Iv) 2 then
        match Hd with
        | [hd] => if ((Z.of_nat hd <=? 1) && (8 <=? lval [hd] q Iv)
                      && (8 * lval [hd] q Iv + 4 * (mdvZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 24 <=? 32 * p4 q * (Z.of_nat hd + 1))
                      && (4 * (mdvZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 28 <=? Z.of_N g))%Z
                  then Some (K1, [], (2 + q)%nat, -8 * Iv + 8 + 32 * p4 q - Z.of_N g)%Z else None
        | _ => if ((1 <=? Z.of_nat q) && (8 <=? lval [] q Iv)
                   && (8 * lval [] q Iv + 4 * (mdvZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 20 <=? 32 * p4 q)
                   && (4 * (mdvZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 44 <=? Z.of_N g))%Z
               then (if (0 <=? -8 * Iv + 8 + 16 * p4 q - (4 * (mdvZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 44))%Z
                     then Some (K1, [0%nat], (1 + q)%nat, -8 * Iv + 8 + 16 * p4 q - Z.of_N g)%Z
                     else if (-8 * Iv + 8 + 16 * p4 q <? -5 * (Z.of_nat q + 1))%Z
                          then Some (K1, [1%nat], (1 + q)%nat, -8 * Iv + 8 + 16 * p4 q - Z.of_N g)%Z else None)
               else None
        end
      else None
  | (KE, Hd, q, Iv) =>
        match Hd with
        | [hd] => if ((Z.of_nat hd <=? 1) && (2 <=? lval [hd] q Iv)
                      && (8 * lval [hd] q Iv + 4 * (mdeZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 40 <=? 32 * p4 q * (Z.of_nat hd + 1))
                      && (4 * (mdeZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 24 <=? Z.of_N g))%Z
                  then Some (KE, [], (2 + q)%nat, -8 * Iv - 16 + 32 * p4 q - Z.of_N g)%Z else None
        | _ => if ((1 <=? Z.of_nat q) && (2 <=? lval [] q Iv)
                   && (8 * lval [] q Iv + 4 * (mdeZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 56 <=? 32 * p4 q)
                   && (4 * (mdeZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 40 <=? Z.of_N g))%Z
               then (if (0 <=? -8 * Iv - 16 + 16 * p4 q - (4 * (mdeZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 40))%Z
                     then Some (KE, [0%nat], (1 + q)%nat, -8 * Iv - 16 + 16 * p4 q - Z.of_N g)%Z
                     else if (-8 * Iv - 16 + 16 * p4 q <? -5 * (Z.of_nat q + 1))%Z
                          then Some (KE, [1%nat], (1 + q)%nat, -8 * Iv - 16 + 16 * p4 q - Z.of_N g)%Z else None)
               else None
        end
  | _ => None
  end.
Theorem vendVC_ok s g s' : vendV s g = Some s' -> StepOKC s (fun r => Dv *> [S0]^^(N.to_nat g) *> r) (10 + N.to_nat g) s'.
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. pose proof HR as (Hne & LW & HH & HE).
  destruct (bres_spec Iv) as (d & Ed & Hb). unfold vendV in HV. cbn [cfgS clS].
  change (10 + N.to_nat g) with (length Dv + N.to_nat g).
  destruct k; cbn [isV kT] in *; [| |discriminate].
  -
    destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
    + dif HV C. bools. rewrite mde_Z in *.
      destruct (landingC KE [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
      destruct (endword_tE_Dv_law_nil (bres Iv) X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia))
        as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
      assert (ES : s' = (KE, [h'], (1 + q)%nat, -8 * Iv - 16 + 16 * 4 ^ Z.of_nat q - Z.of_N g)%Z).
      { dif HV C2.
        - bools. apply Some_inj in HV. subst s'. rewrite D0 by lia. reflexivity.
        - dif HV C3. bools. apply Some_inj in HV. subst s'. rewrite D1 by lia. reflexivity. }
      rewrite ES.
      apply (norm_stepC KE [] q Iv W G KE [h'] (1 + q) (-8 * Iv - 16 + 16 * 4 ^ Z.of_nat q)%Z (4 * (mde q + 1) + 32 * q + 40) g (fun r => Dv *> r) Dv X (fun _ => eq_refl)).
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
        split; [lia|]. split; [lia|]. intros l n r. apply RL.
      * endmid g.
    + dif HV C. bools. rewrite mde_Z in *. apply Some_inj in HV. subst s'.
      destruct (landingC KE [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *.
      destruct (endword_tE_Dv_law_hd (bres Iv) hd X ltac:(lia) ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia))
        as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      apply (norm_stepC KE [hd] q Iv W G KE [] (2 + q) (-8 * Iv - 16 + 32 * 4 ^ Z.of_nat q)%Z (4 * (mde q + 1) + 12 * q + 24) g (fun r => Dv *> r) Dv X (fun _ => eq_refl)).
      * intros l n r. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. intros l n r. apply RL.
      * endmid g.
  -
    destruct (Nat.eqb (bres Iv) 2) eqn:CO; [|discriminate]. apply Nat.eqb_eq in CO.
    destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
    + dif HV C. bools. rewrite mdv_Z in *.
      destruct (landingC K1 [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
      destruct (endword_t1_Dv_g2_law_nil X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia))
        as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
      assert (ES : s' = (K1, [h'], (1 + q)%nat, -8 * Iv + 8 + 16 * 4 ^ Z.of_nat q - Z.of_N g)%Z).
      { dif HV C2.
        - bools. apply Some_inj in HV. subst s'. rewrite D0 by lia. reflexivity.
        - dif HV C3. bools. apply Some_inj in HV. subst s'. rewrite D1 by lia. reflexivity. }
      rewrite ES.
      apply (norm_stepC K1 [] q Iv W G K1 [h'] (1 + q) (-8 * Iv + 8 + 16 * 4 ^ Z.of_nat q)%Z (4 * (mdv q + 1) + 32 * q + 44) g (fun r => Dv *> r) Dv X (fun _ => eq_refl)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
        split; [lia|]. split; [lia|]. rewrite CO. intros l n r. apply RL.
      * endmid g.
    + dif HV C. bools. rewrite mdv_Z in *. apply Some_inj in HV. subst s'.
      destruct (landingC K1 [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq in *. rewrite CO in *.
      destruct (endword_t1_Dv_g2_law_hd hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia))
        as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
      rewrite LX in *.
      apply (norm_stepC K1 [hd] q Iv W G K1 [] (2 + q) (-8 * Iv + 8 + 32 * 4 ^ Z.of_nat q)%Z (4 * (mdv q + 1) + 12 * q + 28) g (fun r => Dv *> r) Dv X (fun _ => eq_refl)).
      * intros l n r. rewrite CO. apply R.
      * lia.
      * exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. rewrite CO. intros l n r. apply RL.
      * endmid g.
Qed.
Inductive zobj := ZO (o : sobj) | ZV (hs : list N) (g : N).
Definition objZ (o : zobj) (r : side) : side :=
  match o with ZO o => objsV [o] r | ZV hs g => trainR (map N.to_nat hs) (Dv *> [S0]^^(N.to_nat g) *> r) end.
Definition olenZ1 (o : zobj) : nat := match o with ZO o => olen1 o | ZV hs g => tlenN hs + (10 + N.to_nat g) end.
Fixpoint olenZ (os : list zobj) : nat := match os with [] => 0 | o :: t => olenZ1 o + olenZ t end.
Definition vobjZ (s : sst) (o : zobj) : option sst :=
  match o with
  | ZO (OB p g2) => match vfrzZ s p g2 with
                    | Some s1 => match vtrain s1 (dtsN (pZ s p)) with Some s2 => vend s2 false (g2 - bnZ s p) | None => None end
                    | None => None
                    end
  | ZO o => vobj s o
  | ZV hs g => match vtrain s hs with Some s1 => vendV s1 g | None => None end
  end.
Fixpoint vsweepZ (s : sst) (os : list zobj) : option sst :=
  match os with [] => Some s | o :: t => match vobjZ s o with Some s1 => vsweepZ s1 t | None => None end end.
Theorem vobjZC_ok s o s' : vobjZ s o = Some s' -> StepOKC s (objZ o) (olenZ1 o) s'.
Proof.
  intro H. destruct o as [[gs g|p g2|hs g]|hs g]; cbn [vobjZ objZ olenZ1] in *.
  - exact (vobjXC_ok s (OA gs g) s' H).
  - destruct (vfrzZ s p g2) as [s1|] eqn:E1; [|discriminate]. destruct (vtrain s1 (dtsN (pZ s p))) as [s2|] eqn:E2; [|discriminate].
    pose proof (StepOKC_trans s1 _ _ s2 _ _ s' (vtrainC_ok (dtsN (pZ s p)) s1 s2 E2) (vendC_ok s2 false (g2 - bnZ s p) s' H)) as B.
    intros W G HR l n r. destruct (vfrzZC_ok s p g2 s1 E1 W G HR l n r) as (W1 & G1 & n1 & HR1 & R1 & Q1).
    destruct (B W1 G1 HR1 l n1 r) as (W2 & G2 & n2 & HR2 & R2 & Q2). exists W2, G2, n2. split; [exact HR2|]. split.
    + eapply evstep_trans; [exact R1|exact R2].
    + rewrite fbL_len in Q1. change (length (endc false)) with 14 in Q2. cbn [olen1]. lia.
  - exact (vobjXC_ok s (OT hs g) s' H).
  - destruct (vtrain s hs) as [s1|] eqn:E1; [|discriminate].
    exact (StepOKC_trans s _ _ s1 _ _ s' (vtrainC_ok hs s s1 E1) (vendVC_ok s1 g s' H)).
Qed.
Lemma olenZ_O os : olenZ (map ZO os) = olen os.
Proof. induction os as [|o t IH]; [reflexivity|]. cbn [map olenZ olen olenZ1]. rewrite IH. reflexivity. Qed.
Lemma vfrzX_Z s p g2 s1 : vfrzX s p g2 = Some s1 -> vfrzZ s p g2 = Some s1 /\ pZ s p = pX s p /\ bnZ s p = bnX s p.
Proof.
  destruct s as [[[k Hd] q] Iv]. intro H. unfold vfrzZ, pZ, bnZ, isZ. destruct k; try (split; [exact H|split; reflexivity]).
  destruct (Nat.eqb (bres Iv) 2) eqn:CO; [|split; [exact H|split; reflexivity]].
  apply Nat.eqb_eq in CO. unfold vfrzX in H. cbv zeta in H. rewrite CO in H. cbn [Nat.eqb] in H. rewrite andb_false_r in H. discriminate.
Qed.
Lemma vobjX_Z s o s' : vobjX s o = Some s' -> vobjZ s (ZO o) = Some s'.
Proof.
  destruct o as [gs g|p g2|hs g]; cbn [vobjX vobjZ]; try (intro H; exact H).
  destruct (vfrzX s p g2) as [s1|] eqn:E; [|discriminate]. destruct (vfrzX_Z s p g2 s1 E) as (-> & -> & ->). intro H; exact H.
Qed.
Theorem vsweepX_Z os : forall s s', vsweepX s os = Some s' -> vsweepZ s (map ZO os) = Some s'.
Proof.
  induction os as [|o t IH]; intros s s' H; [exact H|]. cbn [vsweepX] in H. cbn [map vsweepZ].
  destruct (vobjX s o) as [s1|] eqn:E; [|discriminate]. rewrite (vobjX_Z s o s1 E). exact (IH s1 s' H).
Qed.
