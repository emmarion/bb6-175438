From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e324_norm lin3e323_relay lin3e324_price.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition lineR i := (101-18*i)%nat.
Definition testR i :=
 let j:=lineR i in
 Z.leb (costR (Nat.pred j)*lam2^Z.of_nat i*(1005*rc)) (rs*1*capR (Nat.pred j) 4000) &&
 Z.leb (rs*1*capR j 15000) (costR j*lam2^Z.of_nat i*(995*rc)).
Lemma prices : List.forallb testR (List.seq 0 6)=true.
Proof. vm_compute. reflexivity. Qed.
Theorem six_prices i : (i<6)%nat -> front_cost 5 3 8 (196+i) (lineR i).
Proof.
 intro L. pose proof (proj1 (List.forallb_forall _ _) prices i
   (proj2 (List.in_seq 6 0 i) ltac:(lia))) as E.
 unfold testR in E. apply Bool.andb_true_iff in E.
 exact (front_price i (lineR i) (conj (proj1 (Z.leb_le _ _) (proj1 E)) (proj1 (Z.leb_le _ _) (proj2 E)))).
Qed.
