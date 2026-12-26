From Coq Require Import List Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e38_k2 lin3e321_compare lin3e324_norm lin3e324_price lin3e374_dates lin3e446_band lin3e446_cuts lin3e461_prices.
Local Open Scope nat_scope.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition band_test i :=
 let j:=line6 i in
 Z.leb (s800*1*capR j 20000) (costR j*lam2^Z.of_nat i*(995*c800)) &&
 Z.leb (costR j*lam2^Z.of_nat i*(1005*c800)) (s800*1*capR j 24500).
Lemma tests23 : forallb band_test (seq 1 23)=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Local Opaque remB v800 kap2K.
Theorem prices23 i : (1<=i<24)%nat ->
 let j:=line6 i in let r:=remB 6 false 24 (800+i) in
 capR j 20000*sizeR 6<=costR j*vL lam2 (kap2K 6) r<=capR j 24500*sizeR 6.
Proof.
 intros I j r. pose proof (proj1 (forallb_forall _ _) tests23 i
   (proj2 (in_seq 23 1 i) ltac:(lia))) as E.
 unfold band_test in E. apply Bool.andb_true_iff in E.
 destruct E as [D V]. apply Z.leb_le in D,V.
 assert (S:0<s800) by (apply Z.ltb_lt;vm_compute;reflexivity).
 assert (X:0<=sizeR 6) by (unfold sizeR; apply Z.pow_nonneg;clear;lia).
 assert (F:0<=lam2^Z.of_nat i) by (clear;apply Z.pow_nonneg;unfold lam2;lia).
 assert (G:forall j,0<=costR j) by (clear;intro;unfold costR;apply Z.mul_nonneg_nonneg;[lia|apply Z.pow_nonneg;unfold muL,lam2;lia]).
 split.
 - exact (compare_down _ _ _ _ _ _ _ _ _ S Z.lt_0_1 X F (G _) (proj1 band800) (ratio6 i) D).
 - exact (compare_up _ _ _ _ _ _ _ _ _ S Z.lt_0_1 X F (G _) (proj2 band800) (ratio6 i) V).
Qed.
