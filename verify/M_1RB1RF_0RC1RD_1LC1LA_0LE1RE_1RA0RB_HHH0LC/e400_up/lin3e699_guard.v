From L3 Require lin3e223_cycle lin3e27_geo lin3e308_gate lin3e308_test lin3e35_kap lin3e502_date lin3e525_relay lin3e653_find lin3e83_law.
From Coq Require Import Arith Lia List ZArith NArith.
From L3 Require Import lin3e27_geo lin3e35_kap lin3e83_law lin3e223_cycle lin3e308_gate lin3e308_test lin3e502_date lin3e525_relay lin3e653_find.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Local Opaque Yq pK P0K lin3e137_cnt.cntA.
Definition charge k q := 160*1021*256*1021*(Yq k 20 5*lam2^Z.of_nat (q+2)).
Definition turnsOK k q := charge k q <? 2^pK k.
Definition lastTurn k := boundary_at (turnsOK k) (P0K k).
Local Transparent Yq.
Lemma meter_formula k q :
 lin3e308_gate.amount k (20+8*q) (3+2*q)=Yq k 20 5*lam2^Z.of_nat q.
Proof.
 unfold lin3e308_gate.amount,Yq. rewrite !p2_pow.
 replace (Z.of_nat (2+(3+2*q)-2)) with (3+2*Z.of_nat q) by lia.
 replace (4*Z.of_nat (20+8*q)-6-8*(3+2*Z.of_nat q)) with (50+16*Z.of_nat q) by lia.
 change (4*Z.of_nat 20-6-8*Z.of_nat (5-2)) with 50.
 change (Z.of_nat (5-2)) with 3. change lam2 with (1021^2*2^16).
 rewrite (Z.pow_mul_l (1021^2) (2^16)), !Z.pow_add_r by lia.
 rewrite (Z.pow_mul_r 1021 2),(Z.pow_mul_r 2 16) by lia. ring.
Qed.
Lemma gates_exact k q :
 (7<=k)%nat -> (first_date k<=q+2)%nat ->
 (gates k (20+8*(q+2)) (3+2*(q+2)) <-> turnsOK k q=true).
Proof.
 intros K L. rewrite (gates_test k _ _ ltac:(lia) (current_range k _ L)).
 unfold turnsOK,charge. rewrite Z.ltb_lt,meter_formula. reflexivity.
Qed.
