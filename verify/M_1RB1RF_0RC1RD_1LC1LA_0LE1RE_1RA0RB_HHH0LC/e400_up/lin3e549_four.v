From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e27_geo lin3e39_link lin3e524_update lin3e530_ledger.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Section Diagonal.
Variables l k r : Z.
Hypothesis L : 2<=l.
Local Notation pay := (passAt l k r).
Lemma same_marker q j : (j<=q)%nat ->
 pay (S q) j=scG l k (pay q j).
Proof.
 intro J. apply (Z.mul_reg_l _ _ (l-1));[lia|].
 apply (proj1 (Z.add_cancel_r _ _ k)). change (vL l k (pay (S q) j)=vL l k (scG l k (pay q j))).
 rewrite vL_scG. unfold passAt,inputAt.
 rewrite !exit_mass by lia. replace (S q-j)%nat with (S (q-j)) by lia.
 change (Nat.iter (S (q-j)) (scG l k) r) with (scG l k (Nat.iter (q-j) (scG l k) r)).
 rewrite vL_scG. ring.
Qed.
Lemma next_marker q j : (j<=q)%nat ->
 pay (S q) (S j)=reG l k (pay q j).
Proof.
 intro J. apply (Z.mul_reg_l _ _ (l-1));[lia|].
 apply (proj1 (Z.add_cancel_r _ _ k)). change (vL l k (pay (S q) (S j))=vL l k (reG l k (pay q j))).
 rewrite vL_reG. unfold passAt,inputAt.
 rewrite !exit_mass by lia. replace (S q-S j)%nat with (q-j)%nat by lia.
 rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. ring.
Qed.
Theorem cycle_payments q j : (j<=q)%nat ->
 let x:=pay q j in
 pay (S q) (S j)=reG l k x /\
 pay (S (S q)) (S (S j))=rbG l k x /\
 pay (S (S (S q))) (S (S j))=rcG l k x /\
 pay (S (S (S (S q)))) (S (S (S j)))=rdG l k x /\
 pay (S (S (S (S q)))) (S (S j))=T4G l k x.
Proof.
 intros J x. unfold rbG,rdG,T4G,rcG,x.
 rewrite (next_marker (S (S (S q))) (S (S j))) by lia.
 rewrite (same_marker (S (S (S q))) (S (S j))) by lia.
 rewrite (same_marker (S (S q)) (S (S j))) by lia.
 rewrite (next_marker (S q) (S j)),(next_marker q j) by lia.
 unfold reG,scG,muL. repeat split;ring.
Qed.
End Diagonal.
