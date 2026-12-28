From L3 Require Import d25_to_s5_absorb e237_to_xx0_contact e270_to_e615_leaf e28_to_e28_merge e40_to_e273_merge e424_to_e580_sound e9_to_e16_pi
 r_to_t_count.
(* The window test implies childReady for 0 <= Y and 15Y+16 <= 44*4^n (root_edge). *)
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62 ES_v3.
From L3 Require lin3e36_deb lin3k_phi lin3b1_jump lin3s7_blk lin3e19_can lin3e19_cert.
Import lin3e36_deb lin3e28_cert lin3e582_route.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Theorem all_edge n a j k Y : 0<=Y -> 15*Y<44*4^Z.of_nat n ->
 lin3e580_sound.allGate n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true -> childReady n Y.
Proof. intros B T W P rho g H A R G E. exact (lin3e580_sound.all_sharp P n rho g Y a j k H A R G E B T W). Qed.
Theorem root_edge n a j k Y :
 0<=Y -> 15*Y+16<=44*4^Z.of_nat n ->
 winC n a j k (Z.to_N Y mod 4^N.of_nat (S j))=true -> childReady n Y.
Proof.
 intros B T W. apply (all_edge n a j k Y B); [lia|]. unfold lin3e580_sound.allGate,lin3e273_merge.gate. rewrite W. reflexivity.
Qed.
