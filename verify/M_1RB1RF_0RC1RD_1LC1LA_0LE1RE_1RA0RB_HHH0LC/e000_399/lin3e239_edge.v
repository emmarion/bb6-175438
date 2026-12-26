From BusyCoq Require TM.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3b1_jump lin3b2_rle lin3r13_psi lin3r19_jump lin3e9_unit lin3e20_zone lin3e27_merge.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import Coq.NArith.NArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
From L3 Require Import lin3e236_deposit lin3e213_train.
Import ListNotations.
From L3 Require Import lin3e190_merge lin3e212_merge lin3e213_contact lin3e220_boundary lin3e238_guard lin3e238_cross lin3e238_down lin3e239_band lin3e93_sweep.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition mass4 ka r h :=
 let P:=front3 ka in
 Z.to_nat (r+OGc (S P) (KR P) true-PEc (S P) (KR P) true-7+Z.of_nat h).
Lemma merged_values ka r rho m h :
 (rho<LpN (even4 ka))%N -> merged4 ka r rho m -> 4<=h ->
 let q:=even4 ka in let F:=evenF q in
 (rho<=maxSN F)%N /\ debt q rho (h-4)=debt4 ka r h /\
 mass F rho (N.to_nat m) (h-4)=mass4 ka r h.
Proof.
 intros J (O & D) H q F.
 assert (A:(rho<=maxSN F)%N) by (change (rho<=LpN (even4 ka)-1)%N;lia).
 pose proof (used_psi F rho rho (or_introl eq_refl) A (N.le_refl _)) as E.
 rewrite N.sub_diag in E.
 assert (V:PEof (front3 ka)=q) by (unfold q,even4,PEof;lia).
 change (psi F rho=charge4 ka r) in D. unfold charge4 in D.
 split;[exact A|]. split.
 - unfold debt,debt4,lin3e212_merge.debit. rewrite V. unfold F,evenF in E,D. unfold evenF. lia.
 - replace ((128*4^Z.of_nat (front3 ka)+1)*r)%Z
      with (128*4^Z.of_nat (front3 ka)*r+r)%Z in O by ring.
   unfold mass,mass4. cbv zeta. unfold psi in D. lia.
Qed.
Theorem fourth_contact ka r rho m h Rt l :
 3<=ka -> allows3 ka r -> 4<=h -> (2*Z.of_nat h<=p4 (even4 ka))%Z ->
 (rho<LpN (even4 ka))%N -> merged4 ka r rho m ->
 let q:=even4 ka in let D:=debt4 ka r h in let B:=mass4 ka r h in
 (p4 q<=2*D /\ 2*D<3*p4 q)%Z /\ ready q D B /\
 down4 ka l rho m h Rt -[tm]->* point q D B l (den Rt 0inf).
Proof.
 intros K R H V J M q D B.
 pose proof (band4 ka r h K R V) as T. fold q D in T.
 destruct (merged_values _ _ _ _ _ J M H) as (A & E & W).
 pose proof (signed_contact q rho (N.to_nat m) (h-4) 0 l (den Rt 0inf) A) as P.
 fold q D B in E,W. cbv zeta in P. rewrite E,W in P.
 destruct P as (Run & Cut).
 destruct (select_contact _ _ _ _ _ _ _ Cut) as (_ & _ & _ & Ready).
 pose proof (four_pos q).
 split;[exact T|]. split;[apply Ready;clear - T H0;lia|exact Run].
Qed.
