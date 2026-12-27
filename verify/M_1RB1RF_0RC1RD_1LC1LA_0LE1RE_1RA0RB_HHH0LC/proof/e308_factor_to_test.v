(* 3 former files, each a module of its old name. *)
From Coq Require Import Arith ZArith Lia.
From L3 Require Import e115_to_e362_gate e184_to_e227_upper e213_to_e221_partial e26_to_e485_digits e83_to_e89_tokj e89_to_e701_range e94_to_e134_era.
Unset Lia Cache. Unset Nia Cache.

Module lin3e308_gate.
Import lin3e83_law lin3e134_era lin3e134_tok lin3e221_blocks lin3e221_full lin3e115_entry lin3e92_inv lin3e94_reg.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Definition amount ka i t := Yq ka i (2+t)%nat.
Lemma merge_amount ka i t : (3<=ka)%nat -> valOKh ka i (2+t) ->
 (mergeOK ka i t <-> 160*amount ka i t < 2^pK ka).
Proof.
 intros K V. pose proof (valOKh_exp ka K _ _ V) as E.
 unfold mergeOK, enables, bandR, amount.
 rewrite Z.leb_le, (cross_Y ka K i (2+t) ltac:(lia) E).
 pose proof (bandT_rem ka K i (2+t) ltac:(lia) E) as B.
 rewrite (bandT_Y ka K i (2+t) ltac:(lia) E) in B.
 pose proof (valOKh_valOK ka K _ _ V).
 pose proof (lin3e92_inv.Yq_pos ka K i (2+t) ltac:(lia) E).
 split.
 - intros (_ & _ & M). apply B. exact M.
 - intro L. split;[split;[assumption|lia]|split;[exact V|apply B; exact L]].
Qed.
Lemma amount_next ka i t : (3<=ka)%nat -> expOK i (2+t) ->
 amount ka (i+2) (S t) = 1021 * amount ka i t.
Proof.
 intros K E. unfold amount. replace (2+S t)%nat with (S (2+t)) by lia.
 exact (Yq_next ka K i (2+t) ltac:(lia) E).
Qed.
Lemma amount_two ka i t : (3<=ka)%nat -> expOK i (2+t) ->
 amount ka (i+2) t = 256 * amount ka i t.
Proof. intros K E. apply lin3e94_reg.Yq_i2; auto; lia. Qed.
End lin3e308_gate.

Module lin3e308_factor.
Import lin3e224_class lin3e92_inv lin3e308_gate.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Theorem four_amounts ka i t : (3<=ka)%nat -> largeExp ka i t ->
 amount ka (i+2) (S t) = 1021*amount ka i t /\
 amount ka (i+4) (S t) = 256*1021*amount ka i t /\
 amount ka (i+6) (S (S t)) = 1021*256*1021*amount ka i t /\
 amount ka (i+8) (S (S t)) = 68317413376*amount ka i t.
Proof.
 intros K E. unfold largeExp in E.
 replace (i+8)%nat with (i+6+2)%nat by lia.
 replace (i+6)%nat with (i+4+2)%nat by lia.
 replace (i+4)%nat with (i+2+2)%nat by lia.
 rewrite (amount_two ka (i+2+2+2) (S (S t))), (amount_next ka (i+2+2) (S t)),
  (amount_two ka (i+2) (S t)), (amount_next ka i t); try (unfold expOK;lia).
Qed.
End lin3e308_factor.

Module lin3e308_test.
Import lin3e224_class lin3e83_law lin3e134_tok lin3e35_wok lin3e221_blocks lin3e223_cycle lin3e92_inv lin3e308_gate lin3e308_factor.
Local Open Scope nat_scope. Local Open Scope Z_scope.
Lemma four_valid ka i t : largeExp ka i t ->
 forall x y, (4*i+8*y<=4*x+8*t)%nat -> valOKh ka x (2+y).
Proof.
 unfold largeExp, valOKh, hK. destruct (Nat.odd ka);lia.
Qed.
Theorem gates_test ka i t : (3<=ka)%nat -> largeExp ka i t ->
 (gates ka i t <-> 160*1021*256*1021*amount ka i t < 2^pK ka).
Proof.
 intros K E. pose proof (four_valid ka i t E) as V.
 destruct (four_amounts ka i t K E) as (B & C & D & _).
 pose proof (V (i+4)%nat (S t) ltac:(lia)) as H.
 pose proof (valOKh_valOK ka K _ _ H) as J.
 pose proof (lin3e92_inv.Yq_pos ka K i (2+t) ltac:(lia)
  (valOKh_exp ka K _ _ (V i t ltac:(lia)))) as P.
 change (0<amount ka i t) in P.
 unfold gates. rewrite !merge_amount by (try exact K;apply V;lia).
 unfold enables. rewrite (cross_Y ka K (i+4) (2+S t) ltac:(lia) (valOKh_exp ka K _ _ H)).
 fold (amount ka (i+4) (S t)). rewrite B,C,D.
 split.
 - intros (_ & _ & _ & L). lia.
 - intro L. split;[lia|]. split;[lia|]. split;[split;[exact J|lia]|lia].
Qed.
End lin3e308_test.
