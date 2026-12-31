(* 1 former files, each a module of its old name. *)
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import Bool Arith List NArith ZArith Lia.
From L3 Require lin3d38_level0.
From L3 Require Import e111_conv_to_int e17_to_e54_endl.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope nat_scope.

Module lin3e123_tg.
Import lin3e51_wakef lin3e93_sweep lin3e105_skel lin3e111_marg.

Lemma BQ_ge q : (64 * Z.of_nat q + 400 <= BQ q)%Z.
Proof. unfold BQ, passesZ. lia. Qed.
Lemma BQ_lin q : BQ q=(104*Z.of_nat q+456)%Z.
Proof. unfold BQ,passesZ. lia. Qed.
Lemma BQ_up i j x : (BQ j<=x)%Z -> i<=j -> (BQ i<=x)%Z.
Proof. rewrite !BQ_lin. lia. Qed.
(* The linear costs are tiny against the range. *)
Lemma BQ_small q : 21 <= q -> (1073741824 * BQ q <= 2 * p4 q)%Z.
Proof.
  induction 1 as [|q Hq IH]; [vm_compute; discriminate|].
  rewrite lin3e93_sweep.fourS. unfold BQ, passesZ in *. lia.
Qed.
Definition zlK (K : skel) : Z := let '(k, hl, q, bp) := K in if Nat.eqb hl 0 then (2 * p4 q)%Z else (4 * p4 q)%Z.
Definition qK (K : skel) : nat := let '(k, hl, q, bp) := K in q.

Lemma zl_fits s K : fits s K -> zl s = zlK K.
Proof.
  destruct s as [[[k Hd] q] Iv], K as [[[k0 hl] q0] bp]. intros (<- & <- & <- & _). unfold zl, zlK. destruct Hd; reflexivity.
Qed.
Lemma zlK_ge K : (2 * p4 (qK K) <= zlK K)%Z.
Proof. destruct K as [[[k hl] q] bp]. unfold zlK, qK. pose proof (lin3e93_sweep.four_pos q). destruct (Nat.eqb hl 0); lia. Qed.
Definition mkGc (k : kd) (bp q : nat) : Z :=
  match k with
  | KE => match bp with 0 | 1 | 2 | 4 => 0%Z | _ => BQ q end
  | K1 => match bp with 0 => 0%Z | 2 | 4 => 4%Z | _ => BQ q end
  | KV => match bp with 0 => 0%Z | _ => BQ q end
  end.
Definition fzOK (p : nat) : Prop := fzcl p = 7 * p + 11.
End lin3e123_tg.
