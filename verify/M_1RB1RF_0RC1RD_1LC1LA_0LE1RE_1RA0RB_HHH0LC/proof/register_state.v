(* A register in the later part of the proof: its kind KE, K1 or KV, its head digit, its size and its reading. *)
From L3 Require train_left register_head.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
Import sweep_round register_round register_head.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
Export register_size(p4, p4_eq, fourS, four_pos, p4plus, compare_p4, p4_div, LpN_Z, Lp_Z, L_A, p4_pred, pow4_lin).
Local Open Scope nat_scope.
Inductive kd := KE | K1 | KV.
Definition isV (k : kd) : bool := match k with KV => true | _ => false end.
Definition kT (k : kd) : tailT := match k with KE => tE | _ => t1 end.
Definition sst : Type := (kd * list nat * nat * Z)%type.
Definition cfgK (k : kd) (Hd : list nat) (W : list ps) (l : side) (n : nat) (r : side) : Q * tape :=
  cfgR l n (rin (isV k) Hd W) (tc (tin (isV k) (kT k) W) *> r).
(* The form in letters: a word W behind the head digits, with G blanks to the next object. *)
Definition Letters (s : sst) (W : list ps) (G : N) : Prop :=
  let '(k, Hd, q, Iv) := s in W <> [] /\ length W = q /\ hok Hd = true /\ (Eh Hd W = Iv + Z.of_N G)%Z.
Definition bres (Iv : Z) : nat := Z.to_nat ((- Iv) mod 4).
Definition lval (Hd : list nat) (q : nat) (Iv : Z) : Z := (Iv + Z.of_nat (bres Iv) + hv Hd * p4 (S q))%Z.
Lemma bres_spec Iv : exists d, (- Iv = 4 * d + Z.of_nat (bres Iv))%Z /\ bres Iv < 4.
Proof.
  unfold bres.
  exists ((- Iv) / 4)%Z. split; lia.
Qed.
Lemma Some_inj {A} (a b : A) : Some a = Some b -> a = b.
Proof. intro H. injection H as H. exact H. Qed.
Definition dts_dtsN := train_left.dts_dtsN.
