(* 2 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require Import e51_to_z07_low.
From L3 Require lin3e105_skel.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e111_marg.
Import lin3e82_word lin3e93_sweep.
Definition Mg (s : sst) (m : Z) : Prop :=
  let '(k, Hd, q, Iv) := s in
  match Hd with
  | [] => (m <= Iv <= 2 * p4 q - m)%Z \/ (2 * p4 q + m <= Iv <= 4 * p4 q - m)%Z
  | [hd] => hd <= 1 /\ (m <= Iv + Z.of_nat hd * (4 * p4 q) <= 4 * p4 q - m)%Z
  | _ => False
  end.
Lemma Mg_hok k Hd q Iv m : Mg (k, Hd, q, Iv) m -> hok Hd = true.
Proof. destruct Hd as [|h [|? ?]]; cbn [Mg]; intro M; [reflexivity|apply Nat.leb_le; lia|contradiction]. Qed.
Definition zl (s : sst) : Z := let '(k, Hd, q, Iv) := s in match Hd with [] => (2 * p4 q)%Z | _ => (4 * p4 q)%Z end.
Definition BQ (q : nat) : Z :=
  let z := Z.of_nat q in (8 * passesZ z + 80 * z + 400)%Z.
Lemma p4_pred q : 1 <= q -> p4 q = (4 * p4 (q - 1))%Z.
Proof. intro H. destruct q as [|q]; [lia|]. replace (S q - 1) with q by lia. apply lin3e93_sweep.fourS. Qed.
End lin3e111_marg.

Module lin3e111_int.
Import lin3e105_skel.
Lemma six_res j : rN (6 * lin3b1_jump.LpN j) = 2.
Proof. unfold rN. rewrite lin3e98_train.six_mod4. reflexivity. Qed.
End lin3e111_int.
