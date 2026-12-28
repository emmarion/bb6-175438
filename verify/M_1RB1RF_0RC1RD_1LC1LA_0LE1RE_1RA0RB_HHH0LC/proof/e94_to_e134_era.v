(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From Coq Require Znumtheory Zpow_facts.
From L3 Require Import e83_to_e105_model e89_to_e493_accept e89_to_e701_range.
From L3 Require lin3e134_tok lin3e94_reg.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.

Module lin3e94_inst.
Import lin3e35_kap lin3e83_law lin3e89_tokj lin3e89_climb Znumtheory Zpow_facts lin3e94_reg.
Local Open Scope Z_scope.
Definition bandTb (ka i j : nat) : bool := 4 * (KRv ka + 6 - tokJ ka i j) <=? 3 * (p2 (4 * pK ka + 4) - (24 * pK ka + 40)).
Lemma bandTb_ok ka i j : (3 <= ka)%nat -> (bandTb ka i j = true <-> bandT ka i j).
Proof.
  intro Hk. unfold bandTb, bandT. rewrite Z.leb_le, (KR_val ka Hk), p2_pow.
  assert (E : 4 ^ Z.of_nat (PK ka) = 2 ^ (4 * pK ka + 4)).
  { unfold PK, pK. change 4 with (2 ^ 2) at 1. rewrite <- Z.pow_mul_r by lia. f_equal. lia. }
  rewrite E. replace (12 * Z.of_nat (PK ka) + 16) with (24 * pK ka + 40) by (unfold PK, pK; lia). reflexivity.
Qed.
End lin3e94_inst.

Module lin3e134_era.
Import lin3e83_law lin3e89_tokj Znumtheory Zpow_facts lin3e92_inv lin3e94_reg lin3e94_inst lin3e134_tok.
Local Open Scope Z_scope.
Section E.
Variable ka : nat.
Hypothesis Hk : (3 <= ka)%nat.
Notation A := (2 ^ pK ka).
Notation Y := (Yq ka).
Theorem bandT_Y i j : (2 <= j)%nat -> expOK i j -> (bandT ka i j <-> 160 * Y i j < A).
Proof.
  intros Hj He. rewrite <- (band_Y ka Hk i j Hj He), <- (bandTb_ok ka i j Hk). unfold bandTb. rewrite Z.leb_le.
  unfold lin3e89_tokj.KRv. rewrite !p2_pow. pose proof (p_big ka Hk) as Hp.
  replace (4 * pK ka + 9) with (pK ka + pK ka + pK ka + pK ka + 9) by lia.
  replace (4 * pK ka + 4) with (pK ka + pK ka + pK ka + pK ka + 4) by lia.
  rewrite !pw_add by lia. change (2 ^ 9) with 512. change (2 ^ 4) with 16.
  set (c4 := A * A * A * A). replace (A * A * A * A * 512) with (512 * c4) by (unfold c4; ring).
  replace (A * A * A * A * 16) with (16 * c4) by (unfold c4; ring). lia.
Qed.
Definition crossB (i j : nat) : bool := 5 * Y i j <? A.
Definition fullB (i j : nat) : bool := 4 * A <=? 15 * Y i j.
Definition vdT (i j : nat) : option nat := if fullB i j then None else Some (Klean ka i j).
End E.
End lin3e134_era.
