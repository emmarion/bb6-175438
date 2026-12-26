From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From L3 Require Import lin3e26_step.
Import ListNotations.
From L3 Require Import lin3e212_place lin3e92_inv.
Local Open Scope Z_scope.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3t_round lin3b1_jump lin3r13_psi.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3r19_jump lin3e190_merge lin3e191_boundary lin3e194_cut lin3e212_short lin3e212_merge lin3e35_kap lin3e20_zone lin3e9_inv lin3e83_law lin3e115_entry.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition family ka := FE (PEof (PK ka)) tE.
Definition margin ka a v :=
 (lin3e212_merge.debit (PK ka) (remT ka (i6K ka a) 2) - Z.of_N (avail ka a v))%Z.
Definition target ka a v := (margin ka a v + psi (family ka) 0)%Z.
Definition indexAt ka a v := stopAt (family ka) (target ka a v).
Definition leftAt ka a v := remGap (family ka) (target ka a v).
Definition blocked ka a v :=
 let F:=family ka in let j:=indexAt ka a v in let h:=leftAt ka a v in
 (0<margin ka a v)%Z /\ (1<=j<=maxSN F)%N /\ h<=3 /\
 (N.of_nat h < usedFN F j 1)%N /\
 (Z.of_N (usedFN F j j) - Z.of_nat h = margin ka a v)%Z.
Definition contact ka a v l R rho n :=
 let F:=family ka in let j:=indexAt ka a v in let h:=leftAt ka a v in
 let B:=mass F rho (N.to_nat n) (N.to_nat (avail ka a v)) in
 scene F j (ls l (btoks [Z.to_N (tok1 ka (i6K ka a))])) (B-(cellsFN F j+h)) h R.
Lemma single_limit F j : famOK F -> (1<=j<=maxSN F)%N -> (usedFN F j 1<=4)%N.
Proof.
 intros K [A B]. rewrite <- (N2Nat.id j),maxSN_eq in B.
 pose proof (usedF_le4 F (N.to_nat j) K ltac:(lia) 1 ltac:(lia)) as L.
 pose proof (usedFN_eq F (N.to_nat j) 1) as E. rewrite N2Nat.id in E.
 change (N.of_nat 1) with 1%N in E. lia.
Qed.
Theorem contact_law ka a v rho n : shortfall ka a v rho n ->
 blocked ka a v /\ forall l R,
 merged ka a l (N.of_nat (tailgap ka a v)) R rho n -[tm]->*
 contact ka a v l R rho n.
Proof.
 intros (L & D & O & G & U & H).
 set (F:=family ka). set (b:=N.to_nat (avail ka a v)).
 set (t:=target ka a v). set (j:=indexAt ka a v). set (h:=leftAt ka a v).
 assert (K:famOK F) by (left;reflexivity).
 assert (B:(rho<=maxSN F)%N).
 { change (rho<=LpN (PEof (PK ka))-1)%N. lia. }
 assert (P:(0<margin ka a v)%Z) by (unfold margin;lia).
 assert (E:offset F rho b=t).
 { pose proof (used_psi F rho rho K B (N.le_refl _)) as C. rewrite N.sub_diag in C.
   unfold demand in D. unfold offset,b,t,target,margin. unfold F,family in *. lia. }
 assert (M:(t<=psi F (maxSN F))%Z).
 { pose proof (lin3e194_cut.increasing F rho _ K (N.le_refl _) B). unfold offset in E. lia. }
 destruct (exact_stop F t K M) as (A & J & W).
 change (cutoff F j h t) in A. change (j=0 \/ (1<=j /\ N.of_nat h < usedFN F j 1))%N in W.
 change (Z.of_N (usedFN F j j)-Z.of_nat h=deficit F t)%Z in J.
 assert (I:(j<>0)%N).
 { destruct A as (_ & R & _). unfold offset in R. unfold t,target in R.
   unfold F in R. intro Q. rewrite Q in R. lia. }
 destruct W as [W|[W Y]];[contradiction|].
 pose proof (proj1 A) as S1. pose proof (single_limit F j K (conj W S1)).
 split.
 - unfold blocked. cbv zeta. fold F j h. split;[exact P|]. split;[exact (conj W S1)|]. split;[lia|]. split;[exact Y|].
   rewrite J. unfold deficit,t,target,F. ring.
 - intros l R. unfold contact. cbv zeta. fold F j h b.
   exact (land F j h t rho (N.to_nat n) b _ R _ K A B E eq_refl).
Qed.
