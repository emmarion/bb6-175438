From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e83_law lin3e134_era lin3e134_tok lin3e221_blocks lin3e221_full lin3e115_entry lin3e92_inv lin3e94_reg.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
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
