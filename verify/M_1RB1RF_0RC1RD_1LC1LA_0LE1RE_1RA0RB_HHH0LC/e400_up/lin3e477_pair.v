From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e83_law lin3e134_tok lin3e451_guard lin3e477_index lin3e92_crossz.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma last_prices m irr :
 let ka:=(m+3)%nat in let i:=last_index m irr in
 (if Nat.even m then 5*Yq ka i 2<2^pK ka else 4*2^pK ka<=15*Yq ka i 2) /\
 4*2^pK ka<=15*Yq ka i 3.
Proof.
 intros ka i. pose proof (last_exp m irr) as E. fold i in E.
 pose proof (final_scale m irr) as F. cbv zeta in F. fold ka i in F.
 assert (K:(3<=ka)%nat) by (unfold ka;lia).
 assert (X:0<=expZ i (S 2)) by (unfold expZ in *;lia).
 pose proof (Yq_j1 ka K i 2 (le_n _) X) as J.
 assert (B:64<=uK ka) by (change (4^3<=4^Z.of_nat ka);apply Z.pow_le_mono_r;lia).
 assert (P:0<2^expZ i 2) by (apply Z.pow_pos_nonneg;lia).
 pose proof (Z.mul_le_mono_nonneg_l _ _ _ (Z.lt_le_incl _ _ P) B) as D.
 assert (Y:Yq ka i 2=2^expZ i 2*(87*1479)+2^expZ i 2*uK ka*(30*1479)).
 { unfold Yq. rewrite p2_pow.
   change (1479*cqK ka*1*2^expZ i 2=2^expZ i 2*(87*1479)+2^expZ i 2*uK ka*(30*1479)). unfold cqK. ring. }
 rewrite Z.mul_assoc in F. destruct (Nat.even m);split;lia.
Qed.
Lemma beyond_first ka i :
 (3<=ka)%nat -> 4*2^pK ka<=15*Yq ka i 3 ->
 forall j, (3<=j)%nat -> 0<=expZ i j ->
 tokJ ka i j<=14 /\ ~capK ka<=tokJ ka i j.
Proof.
 intros K H j J. assert (P:0<2^pK ka) by (apply Z.pow_pos_nonneg;unfold pK;lia).
 induction J as [|j J IH];intro X.
 - rewrite (full_Y ka K i 3 ltac:(lia) X),(cross_Y ka K i 3 ltac:(lia) X). lia.
 - pose proof (Yq_j1 ka K i j ltac:(lia) X) as D.
   pose proof (IH ltac:(unfold expZ in *;lia)) as [B _].
   rewrite (full_Y ka K i j ltac:(lia) ltac:(unfold expZ in *;lia)) in B.
   rewrite (full_Y ka K i (S j) ltac:(lia) X),(cross_Y ka K i (S j) ltac:(lia) X). lia.
Qed.
Theorem last_pair_split m irr :
 let ka:=(m+3)%nat in let i:=last_index m irr in
 (if Nat.even m then capK ka<=tokJ ka i 2 else tokJ ka i 2<=14) /\
 forall j, (2<=j)%nat -> 0<=expZ i j ->
 (capK ka<=tokJ ka i j <-> Nat.even m=true /\ j=2%nat).
Proof.
 intros ka i. assert (K:(3<=ka)%nat) by (unfold ka;lia).
 destruct (last_prices m irr) as [H B]. fold ka i in H,B.
 assert (E:0<=expZ i 2) by (unfold i;pose proof (last_exp m irr);lia).
 destruct (Nat.even m).
 - split;[apply (proj2 (cross_Y ka K i 2 (le_n _) E));exact H|].
   intros j J X. destruct (Nat.eq_dec j 2) as [->|N].
   + rewrite (cross_Y ka K i 2 (le_n _) E). tauto.
   + pose proof (proj2 (beyond_first ka i K B j ltac:(lia) X)). tauto.
 - split;[exact (proj1 (no_first ka i K E H 2 (le_n _) E))|].
   intros j J X. pose proof (proj2 (no_first ka i K E H j J X)). intuition discriminate.
Qed.
