From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require Import lin3k_phi lin3s7_blk lin3e9_inv lin3e35_wok lin3e92_wok.
Import ListNotations.
From L3 Require Import lin3e485_digits lin3e485_word.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma radix e : Z.of_N (4^N.of_nat e)=4^Z.of_nat e.
Proof. rewrite N2Z.inj_pow,nat_N_Z. reflexivity. Qed.
Lemma digit_formula ka d m : (d+2*m=ka)%nat ->
 15*Z.of_N (Tv (digits d m))+Z.of_N (extra d)*mZ (ka+7)=
 320*4^Z.of_nat ka-32+128673*4^Z.of_nat (2*m+3).
Proof.
 intro E. pose proof (lead_value d) as F.
 pose proof (altT_Tv [pB;pD] m) as A.
 change (15*Tv (altT [pB;pD] m)+32*4^N.of_nat 2=15*32+32*4^N.of_nat (2*m+2))%N in A.
 apply (f_equal Z.of_N) in A,F.
 rewrite !N2Z.inj_add,!N2Z.inj_mul,!radix in A,F.
 rewrite N2Z.inj_mul,radix in A. rewrite radix in F.
 change (15*Z.of_N (Tv (altT [pB;pD] m))+512=480+32*4^Z.of_nat (2*m+2)) in A.
 change (15*Z.of_N (Tv (lead d))+Z.of_N (extra d)*4^Z.of_nat (S (length (lead d)))=
  514660+20*4^Z.of_nat d) in F.
 unfold digits,prefix_word. rewrite lin3e92_wok.Tv_app,N2Z.inj_add,N2Z.inj_mul,
   radix,altT_len. change (length [pB;pD]) with 2%nat.
 assert (V:mZ (ka+7)=4^Z.of_nat (S (length (lead d)))*4^Z.of_nat (2*m+2)).
 { unfold mZ. rewrite <-Z.pow_add_r by lia. rewrite lead_length. f_equal. lia. }
 assert (X:16*4^Z.of_nat ka=4^Z.of_nat d*4^Z.of_nat (2*m+2)).
 { change 16 with (4^2). rewrite <-!Z.pow_add_r by lia. f_equal. lia. }
 assert (Y:4^Z.of_nat (2*m+3)=4*4^Z.of_nat (2*m+2)).
 { rewrite <-Z.pow_succ_r by lia. f_equal. lia. }
 rewrite V,Y. pose proof (f_equal (fun a=>a*4^Z.of_nat (2*m+2)) F) as G.
 cbn beta in G. ring_simplify in G. ring_simplify. lia.
Qed.
