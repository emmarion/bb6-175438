From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e83_law lin3e89_tokj.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e92_inv lin3e94_reg lin3e94_inst lin3e134_tok.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
