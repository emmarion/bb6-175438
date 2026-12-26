From BusyCoq Require BB62 Helper TM.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3k_phi lin3b1_jump lin3d25_train lin3e50_btrain lin3e17_val lin3e82_word lin3e51_wake lin3e51_wakef lin3e93_frz lin3e93_sweep lin3e107_frzv.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e107_cfold lin3e126_frz2 lin3e126_foldz lin3e133_frzb.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition vfrzE (s : sst) (p : nat) (g2 : N) : option sst :=
  match s with
  | (K1, Hd, q, Iv) => if Nat.even (bres Iv) then (if bchkG p g2 then frz2F Hd q Iv (p - 1) else None) else None
  | _ => None
  end.
Theorem vfrzE_ok s p g2 s1 : vfrzE s p g2 = Some s1 -> forall W G, Rep s W G -> forall l n r, exists W' G' n', Rep s1 W' G' /\
  cfgS s W l n ([S0]^^(N.to_nat G) *> fzB p ([S0]^^(N.to_nat g2) *> r)) -[tm]->*
  cfgS s1 W' l n' ([S0]^^(N.to_nat G') *> trainR (map N.to_nat (dtsN (p - 1))) (Db *> [S0]^^(N.to_nat (g2 - bneedG p)) *> r)) /\
  n' + clS s1 W' + N.to_nat G' + length (fbL (p - 1) (N.to_nat (g2 - bneedG p))) = n + clS s W + N.to_nat G + length (fzBL p (N.to_nat g2)).
Proof.
  destruct s as [[[k Hd] q] Iv]. intros HV W G HR. unfold vfrzE in HV.
  destruct k; try discriminate HV.
  destruct (Nat.even (bres Iv)) eqn:CE; [|discriminate].
  assert (BL : bres Iv < 4) by (unfold bres; lia).
  assert (B02 : bres Iv = 0 \/ bres Iv = 2).
  { destruct (bres Iv) as [|[|[|[|b]]]]; [left; reflexivity|discriminate CE|right; reflexivity|discriminate CE|lia]. }
  destruct B02 as [CO|CO].
  2:{ assert (HZ : vfrzZ (K1, Hd, q, Iv) p g2 = Some s1) by (unfold vfrzZ; rewrite CO; exact HV).
      pose proof (vfrzZC_ok _ p g2 s1 HZ W G HR) as Q. unfold pZ, bnZ, isZ in Q. rewrite CO in Q. exact Q. }
  pose proof HR as (Hne & LW & HH & HE). cbn [cfgS clS kT isV] in *.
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
    destruct (frozen_t1_g0_law_nil (p - 1) Y Hp' EY Nb g HN X ltac:(lia) ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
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
    destruct (frozen_t1_g0_law_hd (p - 1) Y Hp' EY Nb g HN hd X ltac:(lia) HXne ltac:(lia) ltac:(rewrite LX; lia) ltac:(rewrite LX; lia))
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
