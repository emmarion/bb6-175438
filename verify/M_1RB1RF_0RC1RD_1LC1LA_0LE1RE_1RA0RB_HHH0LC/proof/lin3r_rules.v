From BusyCoq Require Helper TM.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import String List.
From Coq Require BinInt BinNat. Strategy 1000 [BinInt.Z.sub BinInt.Z.div BinInt.Z.of_nat BinInt.Z.to_nat BinInt.Z.mul BinNat.N.mul]. (* conversion unfolds these last, here and in every file that loads this one *)
Import ListNotations.
From Coq Require Import BinInt PreOmega Zify.
(* a law stated from level 4 on, used where a level from 6 on is known *)
Lemma le_4_6 n : (6<=n)%nat -> (4<=n)%nat.
Proof. exact (PeanoNat.Nat.le_trans 4%nat 6%nat n (proj1 (PeanoNat.Nat.leb_le 4%nat 6%nat) eq_refl)). Qed.
(* lia, nia: the standard zify, cut for speed. Equations for Z.div, modulo, quot, rem, divide are sought only when one occurs after the translation to Z; of the hook in BusyCoq's Helper only the list part is kept: lia NO LONGER UNFOLDS pow2. *)
Ltac Zify.zify ::= intros; cbv beta iota zeta in *; lazymatch goal with H:[] <> _ |- _ => apply Helper.length_gt0_if_not_nil in H | H:[] = _ -> False |- _ => apply Helper.length_gt0_if_not_nil in H | _ => idtac end; zify_elim_let; zify_op; (zify_iter_specs); zify_saturate;
 repeat match goal with H:?T -> ?Q, H':?T |- _ => specialize (H H') end; let d t := match t with context[Z.div] => idtac | context[Z.modulo] => idtac | context[Z.quot] => idtac | context[Z.rem] => idtac | context[Z.divide] => idtac end in tryif once (match goal with |- ?G => d G | H:?T |- _ => d T end) then Z.to_euclidean_division_equations else idtac; zify_post_hook.
Ltac zify_std := intros; Zify.zify_pre_hook; zify_elim_let; zify_op; (Zify.zify_iter_specs); zify_saturate; Zify.zify_to_euclidean_division_equations; Zify.zify_post_hook. (* the standard one, for transparent proofs: Local Ltac Zify.zify ::= zify_std. *)
Definition tm := Eval compute in (TM_from_str "1RB1RF_0RC1RD_1LC1LA_0LE1RE_1RA0RB_---0LC").
Lemma c_hole : forall l r, l <* <[0] {{C}}> [1;0] *> r -[tm]->* l <* <[1;0] {{B}}> [0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_sw0 : forall l r, l {{B}}> [1;1;1] *> r -[tm]->* l <* <[1;1;0] {{B}}> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_sw1 : forall l r, l {{B}}> [0;1;1;1] *> r -[tm]->* l <* <[1;1;1;0] {{B}}> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_turn : forall l r, l <* <[1;1;1;0] {{B}}> [0;0] *> r -[tm]->* l {{C}}> [1;0;0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_desc : forall l r, l <* <[1] {{C}}> [1;0] *> r -[tm]->* l {{C}}> [1;0;0] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_merge : forall l r, l <* <[0;1;1;0] {{B}}> [0;0] *> r -[tm]->* l <* <[1;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
Lemma c_gadget : forall l r, l <* <[0;0] {{C}}> [1;0;0;0;1;1;1] *> r -[tm]->* l <* <[1;1;1;0;0] {{B}}> [0;1;1;1] *> r.
Proof. intros l r. es' & l r. Qed.
