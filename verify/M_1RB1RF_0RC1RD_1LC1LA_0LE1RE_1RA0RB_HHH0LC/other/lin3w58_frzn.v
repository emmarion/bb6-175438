From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e15_psi lin3e17_val lin3e82_word lin3e51_wake lin3e51_wakef lin3e93_frz lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e107_cfold lin3e98_frz0 lin3v07_zero.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition nchk (p : nat) (g2 : N) : bool := (Nat.leb 1 p && (bnE p <=? g2)%N)%bool.
Lemma nchk_ok p g2 : nchk p g2 = true -> 1 <= p /\ (bnE p <= g2)%N /\ True /\
  N.to_nat (bnE p) + rl (Tp :: T1 :: fzr p) = 8 * Lp p + 4 * p + 12.
Proof.
  unfold nchk. intro H. apply andb_true_iff in H as [H1 H2]. apply Nat.leb_le in H1. apply N.leb_le in H2.
  pose proof (frz_room0 p) as R. split; [exact H1|]. split; [exact H2|]. split; [exact I|]. unfold bnE. rewrite Nat2N.id. exact R.
Qed.
Definition vfrzN (s : sst) (p : nat) (g2 : N) : option sst :=
  let '(k, Hd, q, Iv) := s in
  let L := lval Hd q Iv in let qz := Z.of_nat q in let bz := Z.of_nat (bres Iv) in let room := Z.of_N (6 * LpN p) in
  match k with
  | KE => if (nchk p g2 && Nat.odd (bres Iv))%bool then
            match Hd with
            | [hd] => if ((Z.of_nat hd <=? 1) && (4 * (bz - 1) <=? L)
                          && (2 * L + 4 * (mfZ (Z.of_nat q) + 1) + 12 * qz + 14 <=? 8 * p4 q * (Z.of_nat hd + 1))
                          && (4 * (mfZ (Z.of_nat q) + 1) + 12 * qz + 12 <=? room))%Z
                      then Some (KE, [], S q, -2 * Iv - 4 + 8 * p4 q - room)%Z else None
            | _ => let F := (-2 * Iv - 4 + 4 * p4 q)%Z in let cb := (4 * (mfZ (Z.of_nat q) + 1) + 32 * qz + 8)%Z in
                   if ((1 <=? qz) && (4 * (bz - 1) <=? L) && (2 * L + 4 * (mfZ (Z.of_nat q) + 1) + 32 * qz + 10 <=? 8 * p4 q) && (cb <=? room))%Z
                   then (if (0 <=? F - cb)%Z then Some (KE, [0%nat], q, F - room)%Z
                         else if (F <? -5 * qz)%Z then Some (KE, [1%nat], q, F - room)%Z else None)
                   else None
            end
          else None
  | _ => None
  end.
Theorem vfrzN_ok s p g2 s1 : vfrzN s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN p)) (Db *> [S0]^^(N.to_nat (g2 - bnE p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL p (N.to_nat (g2 - bnE p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. pose proof HR as (Hne & LW & HH & HE).
  destruct (bres_spec Iv) as (d & Ed & Hb). unfold vfrzN in HV. cbn [cfgS clS].
  destruct k; try discriminate. cbn [isV kT] in *.
  destruct (nchk p g2 && Nat.odd (bres Iv))%bool eqn:C0; [|discriminate]. apply andb_true_iff in C0 as [CB CO].
  destruct (nchk_ok p g2 CB) as (Hp & Hg2 & _ & HN).
  assert (EB : bres Iv = 1 \/ bres Iv = 3).
  { destruct (bres Iv) as [|[|[|[|b]]]]; [discriminate|left; reflexivity|discriminate|right; reflexivity|lia]. }
  assert (Eg : N.to_nat g2 = N.to_nat (bnE p) + N.to_nat (g2 - bnE p)) by lia.
  assert (ER : Z.of_N (6 * LpN p) = Z.of_nat (6 * Lp p)) by (rewrite LpN_eq; lia).
  rewrite dts_dtsN, Eg. change (trainR (dts p) (Db *> [S0]^^(N.to_nat (g2 - bnE p)) *> ?r)) with (fbehind p (N.to_nat (g2 - bnE p)) r).
  set (g := N.to_nat (g2 - bnE p)) in *. set (Nb := N.to_nat (bnE p)) in *.
  assert (FIN : forall Hd' q' F cb (X : list ps), s1 = (KE, Hd', q', F - Z.of_N (6 * LpN p))%Z -> cb <= 6 * Lp p ->
            (forall l n r, exists n', cfgK KE Hd W l n ([S0]^^(N.to_nat G) *> r) -[tm]->* cfgK KE Hd X l n' ([S0]^^(bres Iv) *> r) /\
                                      n' + cl KE Hd X + bres Iv = n + cl KE Hd W + N.to_nat G) ->
            (exists Z kk c, Z <> [] /\ length Z = q' /\ hok Hd' = true /\ (Eh Hd' Z + Z.of_nat c = F)%Z /\ c <= cb /\
               forall l n r, cfgK KE Hd X l n ([S0]^^(bres Iv) *> fzB p ([S0]^^(Nb + g) *> r)) -[tm]->*
                             cfgK KE Hd' Z l (3 * kk + n) ([S0]^^(6 * Lp p - c) *> fbehind p g r)) ->
            forall l n r, exists W' G' n', Rep s1 W' G' /\
              cfgK KE Hd W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(Nb + g) *> r)) -[tm]->* cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> fbehind p g r) /\
              n' + clS s1 W' + N.to_nat G' + length (fbL p g) = n + cl KE Hd W + N.to_nat G + length (fzBL p (Nb + g))).
  { intros Hd' q' F cb X -> Hcb R LAW. rewrite ER.
    exact (fin_stepC KE Hd Iv W G KE Hd' q' F (6 * Lp p) cb X (fun r => fzB p ([S0]^^(Nb + g) *> r)) (fun r => fbehind p g r) _ _
             (fun r => fzB_L p (Nb + g) r) (fun r => fbehind_L p g r) R Hcb LAW). }
  destruct Hd as [|hd [|hd2 Hd]]; [| |discriminate HH].
  - destruct ((1 <=? Z.of_nat q) && (4 * (Z.of_nat (bres Iv) - 1) <=? lval [] q Iv) && (2 * lval [] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 10 <=? 8 * p4 q)
              && (4 * (mfZ (Z.of_nat q) + 1) + 32 * Z.of_nat q + 8 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools.
    destruct (landingC KE [] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
    assert (LAW : exists h' Z kk c, h' <= 1 /\ okG Z /\ (1 <= idx Z)%N /\ length Z = q /\
              (Eh [h'] Z + Z.of_nat c = -2 * Iv - 4 + 4 * 4 ^ Z.of_nat q)%Z /\ c <= 4 * (mf q + 1) + 32 * q + 8 /\
              forall l n r, cfgK KE [] X l n ([S0]^^(bres Iv) *> fzB p ([S0]^^(Nb + g) *> r)) -[tm]->*
                            cfgK KE [h'] Z l (3 * kk + n) ([S0]^^(6 * Lp p - c) *> fbehind p g r)).
    { destruct EB as [EB|EB]; rewrite EB in *.
      - destruct (frozen_tE_g1_law_nil p Hp Nb g HN X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
          as (h' & Z & kk & c & A0 & A1 & A2 & A3 & A4 & A5 & RL).
        rewrite LX in *. exists h', Z, kk, c. repeat split; try assumption; try lia.
      - destruct (frozen_tE_g3_law_nil p Hp Nb g HN X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
          as (h' & Z & kk & c & A0 & A1 & A2 & A3 & A4 & A5 & RL).
        rewrite LX in *. exists h', Z, kk, c. repeat split; try assumption; try lia. }
    destruct LAW as (h' & Z & kk & c & Hh' & A1 & A2 & A3 & A4 & A5 & RL).
    destruct (head_of Z h' _ A1 A2 Hh' eq_refl) as [D0 D1].
    assert (ES : s1 = (KE, [h'], q, -2 * Iv - 4 + 4 * 4 ^ Z.of_nat q - Z.of_N (6 * LpN p))%Z).
    { destruct (0 <=? -2 * Iv - 4 + 4 * 4 ^ Z.of_nat q - (4 * (Z.of_nat (mf q) + 1) + 32 * Z.of_nat q + 8))%Z eqn:C2.
      - bools. apply Some_inj in HV. subst s1. rewrite D0 by lia. reflexivity.
      - destruct (-2 * Iv - 4 + 4 * 4 ^ Z.of_nat q <? -5 * Z.of_nat q)%Z eqn:C3; [|discriminate]. bools. apply Some_inj in HV. subst s1.
        rewrite D1 by lia. reflexivity. }
    apply (FIN [h'] q (-2 * Iv - 4 + 4 * 4 ^ Z.of_nat q)%Z (4 * (mf q + 1) + 32 * q + 8) X ES ltac:(lia)).
    + intros l n r. apply R.
    + exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [cbn [hok]; apply Nat.leb_le; exact Hh'|].
      split; [lia|]. split; [lia|]. exact RL.
  - destruct ((Z.of_nat hd <=? 1) && (4 * (Z.of_nat (bres Iv) - 1) <=? lval [hd] q Iv)
              && (2 * lval [hd] q Iv + 4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 14 <=? 8 * p4 q * (Z.of_nat hd + 1))
              && (4 * (mfZ (Z.of_nat q) + 1) + 12 * Z.of_nat q + 12 <=? Z.of_N (6 * LpN p)))%Z eqn:C; [|discriminate]. bools. apply Some_inj in HV.
    destruct (landingC KE [hd] q Iv W G HR ltac:(lia)) as (X & HXne & LX & EX & EL & R). rewrite ?p4_eq, ?mq_Z, ?md_Z, ?mr_Z, ?mf_Z in *.
    apply (FIN [] (S q) (-2 * Iv - 4 + 8 * 4 ^ Z.of_nat q)%Z (4 * (mf q + 1) + 12 * q + 12) X (eq_sym HV) ltac:(lia)).
    + intros l n r. apply R.
    + destruct EB as [EB|EB]; rewrite EB in *.
      * destruct (frozen_tE_g1_law_hd p Hp Nb g HN hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
          as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
        rewrite LX in *. exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. exact RL.
      * destruct (frozen_tE_g3_law_hd p Hp Nb g HN hd X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
          as (Z & kk & c & A1 & A2 & A3 & A4 & A5 & RL).
        rewrite LX in *. exists Z, kk, c. split; [intro E0; subst Z; cbn [length] in A3; lia|]. split; [lia|]. split; [reflexivity|].
        split; [lia|]. split; [lia|]. exact RL.
Qed.
