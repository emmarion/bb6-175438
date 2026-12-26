From Coq Require Import ZArith Lia Arith List.
From L3 Require Import lin3e9_inv lin3e229_hit lin3e35_kap lin3e38_lvl lin3e270_range lin3e272_residue lin3e267_law lin3e580_sound lin3e581_range lin3e581_gate.
Local Open Scope N_scope.
Local Open Scope nat_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem upper_accepts ka i b c d :
 let j:=childH ka i in
 (6<=ka)%nat -> (2<=i)%nat -> (2*S j<=PbK ka)%nat -> (j<=PL ka 2)%nat ->
 b mod mZ j=residue ka j i -> c mod mZ j=residue ka j i ->
 let Y:=hitValue (sizeAt ka i) d (hitCost (sizeAt ka i) b c) in 0<=Y ->
 allGate (2*S (sizeAt ka i)+2) j j 0 (Z.to_N Y mod 4^N.of_nat (S j))=true.
Proof.
 intros j K I J U B C Y Y0.
 assert (E:Y mod mZ j=bill ka i mod mZ j)
   by exact (collision_residue ka i j b c d ltac:(lia) J U B C).
 assert (F:(Z.to_N (bill ka i mod mZ j)=(Z.to_N Y mod 4^N.of_nat (S j)))%N).
 { rewrite <-E. apply N2Z.inj. rewrite N2Z.inj_mod,N2Z.inj_pow,nat_N_Z.
   rewrite !Z2N.id by (try exact Y0;apply Z.mod_pos_bound,mZ_pos). reflexivity. }
 rewrite <-F. exact (bill_gate ka i K I).
Qed.
