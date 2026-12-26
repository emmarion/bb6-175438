From L3 Require lin3e1b_fastphi2.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require Import lin3t_round lin3k_phi lin3b1_jump lin3c2_coll lin3m3_child lin3r13_psi lin3s7_blk lin3e0_fastphi lin3e19_can lin3e19_cert lin3e28_crit.
From Coq Require Import List Arith Lia NArith ZArith Bool.
Import ListNotations.
From L3 Require Import lin3e28_cert lin3e272_suffix lin3e272_cert.
Local Open Scope N_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition frozenGate (n k0 j k:nat) y :=
 let M:=p4 (S j) in let yl:=(y+1) mod M in
 let ea:=(M-(2*y+2) mod M) mod M in let eb:=(4*ea+8) mod M in
 Nat.leb 1 k0 && Nat.leb k0 j && (2*N.of_nat k0+N.of_nat j+2<=?N.of_nat n) &&
 (8*N.of_nat n+7<=?p4 k0) && crB4 n j ea && crB n j eb &&
 (y mod 4=?3) && freezeB n j yl && head1B k (lowW yl j) (8*N.of_nat n).
Theorem gate_child P rho gbc c Yd Y k0 j k :
  (2 <= P)%nat -> rho <= LpN (S P) - 1 -> 4 <= gbc ->
  dsweep (VplN (S P)) tE = Some (Yd, tE, c) ->
  rts_eqb Yd (enc (lin3e1b_fastphi2.phiONW2 P (2 * lin3e0_fastphi.LpF P - 2))) = true ->
  (Z.of_N Y = psi (FE (S P) tE) rho - Z.of_N gbc + (4 * Z.of_nat (S P) + 8))%Z ->
  2 * Y <= 5 * p4 (S P) -> frozenGate (S P) k0 j k (Y mod p4 (S j)) = true ->
  exists ct sf inc, childChk P rho gbc ct = Some ((2 * P + 3)%nat, sf, 4%nat, inc, c) /\ sf <= 2 * LpN (2 * P + 3).
Proof.
 intros P0 R G S0 E V U H. unfold frozenGate in H. cbv zeta in H.
 apply andb_prop in H as [H B]. apply andb_prop in H as [H W].
 apply andb_prop in H as [H A]. apply andb_prop in H as [H D].
 apply andb_prop in H as [H C]. apply andb_prop in H as [H T].
 apply andb_prop in H as [H L]. apply andb_prop in H as [K J].
 apply N.eqb_eq in A. rewrite mod4_low in A.
 apply N.leb_le in T,L. apply Nat.leb_le in K,J.
 exact (cert_num_frozen P rho gbc c Yd Y k0 j k P0 R G S0 E V U A K J
   ltac:(clear - L;lia) T C D W B).
Qed.
