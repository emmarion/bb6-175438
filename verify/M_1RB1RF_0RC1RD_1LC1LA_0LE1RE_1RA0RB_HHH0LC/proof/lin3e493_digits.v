From L3 Require Import e26_to_e485_digits e485_to_e486_res e493_head_to_word e92_to_e509_factor.
From Coq Require Import List Arith Lia NArith ZArith Bool.
From BusyCoq Require Import Individual62.
From L3 Require lin3k_phi lin3s7_blk lin3e9_inv lin3e93_sweep.
Import lin3k_phi lin3s7_blk lin3e9_inv lin3e92_wok lin3e35_wok lin3e493_head lin3e485_value lin3e493_slack lin3e93_sweep.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Lemma word_value ka j d q p m :
 prefix_ok j d q p -> (d+2*m=ka)%nat ->
 exists c,15*Z.of_N (Tv (digit p m))+c*mZ (ka+q)=
 320*p4 ka-32+Z.of_N (coeff j)*p4 (2*m+2).
Proof.
 intros (Q & L & _ & _ & _ & c & F) E. exists (Z.of_N c).
 pose proof (altT_Tv [pB;pD] m) as A.
 change (15*Tv (altT [pB;pD] m)+32*4^N.of_nat 2=15*32+32*4^N.of_nat (2*m+2))%N in A.
 unfold target in F.
 apply (f_equal Z.of_N) in A,F.
 rewrite !N2Z.inj_add,!N2Z.inj_mul,!lin3e485_value.radix in A.
 rewrite !N2Z.inj_add,!N2Z.inj_mul,!lin3e485_value.radix in F.
 change (15*Z.of_N (Tv (altT [pB;pD] m))+512=480+32*4^Z.of_nat (2*m+2)) in A.
 change (15*Z.of_N (Tv p)+32+Z.of_N c*4^Z.of_nat (S (length p))=
  Z.of_N (coeff j)+20*4^Z.of_nat d) in F.
 unfold digit,body. rewrite lin3e92_wok.Tv_app,N2Z.inj_add,N2Z.inj_mul,
   lin3e485_value.radix,altT_len. change (length [pB;pD]) with 2%nat.
 assert (V:mZ (ka+q)=4^Z.of_nat (S (length p))*4^Z.of_nat (2*m+2)).
 { unfold mZ. rewrite <-Z.pow_add_r by lia. f_equal. lia. }
 assert (X:16*4^Z.of_nat ka=4^Z.of_nat d*4^Z.of_nat (2*m+2)).
 { change 16 with (4^2). rewrite <-!Z.pow_add_r by lia. f_equal. lia. }
 rewrite V,!p4_eq. pose proof (f_equal (fun a=>a*4^Z.of_nat (2*m+2)) F) as G.
 cbn beta in G. ring_simplify in G. ring_simplify. lia.
Qed.
