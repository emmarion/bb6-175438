From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3k_phi lin3d16_seeds lin3d25_comp lin3m1_shed lin3d26_hand lin3d27_levels lin3e4_memo lin3e56_memo lin3e65_tail.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e3_memo.
Unset Lia Cache.
Unset Nia Cache.
Record chint : Type := mkCH { cQ : nat; cs : N; cn : N; ca : N; cH : N }.
Section Use.
Variables (tbl : list ecert) (l : Lv) (h : chint) (k nz : nat).
Hypothesis Htbl : Forall MemoOK tbl.
Definition tokB1Z (m : nat) : Z := (2 ^ muZ (pk (S m)) - 240 * Z.of_nat (Lp m) - 150)%Z.
Lemma tokB1_val m : Z.of_nat (tokB1 m) = tokB1Z m.
Proof.
  unfold tokB1, tokB1Z, mS.
  pose proof (wk_room (S m) ltac:(lia)) as Hw. replace (S m - 1)%nat with m in Hw by lia.
  pose proof (six_Lp (pk (S m))) as H6.
  unfold wk in *. lia.
Qed.
End Use.
