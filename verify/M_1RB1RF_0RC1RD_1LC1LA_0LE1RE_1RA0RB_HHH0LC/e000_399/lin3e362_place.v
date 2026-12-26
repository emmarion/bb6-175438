From BusyCoq Require TM.
From Coq Require Import List Arith NArith ZArith Lia.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3r_rules lin3r_round lin3k_phi lin3e35_kap lin3e36_res lin3b1_jump.
Import ListNotations.
From L3 Require Import lin3e17_val lin3e36_resK lin3e89_pop lin3e12_place lin3e212_merge lin3e83_law lin3e9_unit lin3e9_inv lin3e115_entry lin3s3_ret lin3e212_short lin3e362_gate lin3e115_e2 lin3e89_climb lin3e92_inv.
Local Open Scope Z_scope.
Local Open Scope nat_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition price10 ka a :=
 let P:=PK ka in
 (KR P-4*remT ka (i6K ka a) 2+(8*Z.of_N (LpN P)-3*Z.of_nat P-4))%Z.
Definition tokens10 ka a :=
 [Z.to_N (tokJ ka (i6K ka a) 2);Z.to_N (tok1 ka (i6K ka a))].
Definition placed10 ka a l w r :=
 walkS l (tokens10 ka a) (N.of_nat (6*Lp (PK ka)+2)) (trainS (PK ka) (N.of_nat w) r).
Theorem place_two ka nn a m w l r :
 3<=ka -> fitsK ka nn -> a+4<=nn -> can_enter ka a ->
 4096<=m -> (Z.of_nat m-1=price10 ka a+Z.of_nat w)%Z ->
 walkS (lin3e212_short.two_more ka a l) [Z.to_N (tok1 ka (i4K ka a))] (N.of_nat (5+m)) r -[tm]->+
 placed10 ka a l w r.
Proof.
 intros K F J (G & V & D) M W.
 pose proof (tok1_ge ka nn K F a ltac:(lia)) as Y.
 set (X:=Z.to_N (tok1 ka (i4K ka a))).
 assert (E:Z.of_N X=tok1 ka (i0K ka+a)) by (unfold X,i4K;lia).
 set (g:=Z.to_nat (tok1 ka (i4K ka a)-2-roomK ka (a+2))).
 assert (L:(Z.of_N X-2=Z.of_nat g+roomK ka (a+2))%Z).
 { unfold g. unfold i4K in *. lia. }
 destruct (frontS ka nn K F a l X (N.of_nat (m+3)) r g J E ltac:(unfold X,i4K;lia) L
   V D ltac:(lia)) as (_ & S1 & Tok & Val & _ & Run).
 fold (i6K ka a) in S1,Tok,Val,Run.
 set (P:=PK ka) in *. set (i:=i6K ka a) in *.
 set (s1:=exS P (Z.to_N (remT ka i 2))) in *.
 set (n1:=exN P (Z.to_N (remT ka i 2))) in *.
 assert (Pl:placeB P s1 (N.of_nat (m+3)-4) = Some (N.of_nat w)).
 { apply placeB_K;[exact K|exact S1|]. unfold price10 in W. fold P i in W. fold P. lia. }
 pose proof (e12_placeB P s1 n1 _ _ (ls l (btoks [Z.to_N (tok1 ka i)])) r
  ltac:(unfold P,PK;lia) Pl) as R.
 rewrite dts_train in R by (unfold P,PK;lia).
 replace (N.of_nat (m+3)+2)%N with (N.of_nat (5+m)) in Run by lia.
 eapply progress_trans;[exact Run|].
 unfold placed10,walkS,tokens10,trainS. fold P i. rewrite Nat2N.id.
 change (btoks [Z.to_N (tokJ ka i 2); Z.to_N (tok1 ka i)]) with
   ([2;N.to_nat (Z.to_N (tokJ ka i 2))]++btoks [Z.to_N (tok1 ka i)]).
 rewrite ls_app3. replace (N.to_nat (Z.to_N (tokJ ka i 2))) with
   (6+3*N.to_nat s1+N.to_nat n1) by lia.
 exact R.
Qed.
