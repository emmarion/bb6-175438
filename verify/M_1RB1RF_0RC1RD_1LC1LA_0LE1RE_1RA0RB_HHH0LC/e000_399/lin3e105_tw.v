From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3b1_jump lin3e15_psi lin3e17_any lin3e50_sweep lin3e82_word lin3e93_sweep.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Definition sOf (h : nat) (P : nat) (Z : list ps) : N := if (h =? 1)%nat then (idx Z + 1)%N else (idx Z + LpN P + 1)%N.
Lemma endV h Z P l n r : okG Z -> length Z = P -> (h <= 1)%nat ->
  cfgK KV [h] Z l n r = rden (FVO P, sOf h P Z, N.of_nat n) l r.
Proof.
  intros HZ HL Hh. destruct (okG_blk Z HZ) as (_ & Hlt & HB). rewrite HL in Hlt, HB.
  unfold cfgK, rden, sOf. cbn [isV rin tin kT phiFN]. unfold phiVON, phiVO_hwN. rewrite Nat2N.id.
  destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb].
  - replace (idx Z + LpN P + 1 =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
    replace (idx Z + LpN P + 1 <=? LpN P)%N with false by (symmetry; apply N.leb_gt; lia).
    cbn [fst snd]. rewrite blkFast_eq. replace (idx Z + LpN P + 1 - LpN P - 1)%N with (idx Z) by lia. rewrite HB. reflexivity.
  - replace (idx Z + 1 =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
    replace (idx Z + 1 <=? LpN P)%N with true by (symmetry; apply N.leb_le; lia).
    cbn [fst snd]. rewrite blkFast_eq. replace (idx Z + 1 - 1)%N with (idx Z) by lia. rewrite HB. reflexivity.
Qed.
Lemma LpN3 P : (3 * Z.of_N (LpN P) + 1 = 4 ^ Z.of_nat (S P))%Z.
Proof.
  induction P as [|P IH]; [reflexivity|]. cbn [LpN].
  replace (Z.of_nat (S (S P))) with (Z.succ (Z.of_nat (S P))) by lia. rewrite Z.pow_succ_r by lia. lia.
Qed.
Lemma sOf_lb h Z P : okG Z -> length Z = P -> (h <= 1)%nat ->
  (Eh [h] Z + 4 ^ Z.of_nat (S P) - 1 <= 3 * Z.of_N (sOf h P Z))%Z /\ (sOf h P Z <= 2 * LpN P)%N.
Proof.
  intros HZ HL Hh. destruct (okG_blk Z HZ) as (Hf & Hlt & _). rewrite HL in Hlt.
  pose proof (idx3 Z Hf) as E3. rewrite Ew_Ev, HL in E3. pose proof (LpN3 P) as L3.
  unfold Eh, sOf, hv. rewrite HL. destruct h as [|[|h]]; [| |lia]; cbn [Nat.eqb]; split; lia.
Qed.
