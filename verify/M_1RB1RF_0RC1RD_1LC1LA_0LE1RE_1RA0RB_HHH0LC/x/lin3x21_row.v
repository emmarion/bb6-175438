From L3 Require lin3x17_row lin3x21_hit.
From Coq Require Import Znumtheory Zpow_facts.
From L3 Require Import lin3e28_cert lin3e38_k2.
From Coq Require Import Lia.
From BusyCoq Require Import Individual62 ES_v3.
From Coq Require Import List Arith NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3h30_ladder lin3e39_inst lin3e514_deficit lin3e223_place lin3e27_geo lin3h15_e504_hist lin3h22_values lin3e302_pure lin3e229_hit lin3e534_size.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Nia Cache.
Unset Lia Cache.
Local Opaque kap2K lam3 kap3K kapT lamT.
From L3 Require Import lin3e39_inst lin3e28_cert.
From Coq Require Import Znumtheory Zpow_facts.
Local Open Scope Z_scope.
Local Notation seedM ka := (vL lam2 (kap2K ka) (@lin3h15_e504_hist.due true ka 0)).
Lemma mixed_coef u : 4*lin3h22_values.wt (S u)-3*lin3h22_values.wt u=lin3h30_ladder.coefAt (S u) 1.
Proof.
 unfold lin3h30_ladder.coefAt. replace (S u-1)%nat with u by lia.
 pose proof (lin3h30_ladder.wt_add u 1) as A. replace (u+1)%nat with (S u) in A by lia. rewrite A.
 change (Z.of_nat 1) with 1. rewrite !Z.pow_1_r. generalize (lin3h22_values.wt u). generalize lam3. clear. intros l w. unfold muL. ring.
Qed.
Theorem hit_coef ka u k h b c d : lin3x21_hit.hitCert ka u k h -> (k<=u)%nat ->
 vL lam3 (kap3K ka) b=factor (upperP ka) lam2*(lin3h30_ladder.coefAt u k*seedM ka) ->
 vL lam3 (kap3K ka) c=factor (upperP ka) lam2*(lin3h30_ladder.coefAt (S u) k*seedM ka) ->
 0<=hitY (upstairs ka) b c d ->
 winC (lin3e534_size.extent ka) h h 0 (Z.to_N (hitY (upstairs ka) b c d) mod 4^N.of_nat (S h))=true.
Proof.
 intros H L Mb Mc Y. exact (H b c d (lin3x17_row.mass_two ka u k b L Mb) (lin3x17_row.mass_two ka (S u) k c ltac:(lia) Mc) Y).
Qed.
Theorem hit_mixed ka u h b c d : lin3x21_hit.hitCert ka (S u) 1 h ->
 vL lam3 (kap3K ka) b=factor (upperP ka) lam2*((4*lin3h22_values.wt (S u)-3*lin3h22_values.wt u)*seedM ka) ->
 vL lam3 (kap3K ka) c=factor (upperP ka) lam2*((4*lin3h22_values.wt (S (S u))-3*lin3h22_values.wt (S u))*seedM ka) ->
 0<=hitY (upstairs ka) b c d ->
 winC (lin3e534_size.extent ka) h h 0 (Z.to_N (hitY (upstairs ka) b c d) mod 4^N.of_nat (S h))=true.
Proof.
 intros H Mb Mc Y. rewrite mixed_coef in Mb,Mc. exact (hit_coef ka (S u) 1 h b c d H ltac:(lia) Mb Mc Y).
Qed.
