From Coq Require Import Arith ZArith Lia.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e321_band lin3e321_compare lin3e438_compare.
Local Open Scope Z_scope.
Unset Lia Cache.
Unset Nia Cache.
Definition in_price j V :=
 deno j 20000*unit_size 6<=num j*V<=deno j 24900*unit_size 6.
Definition pair_test j f :=
 let a:=num j*f*muL lam2^417 in let b:=sixR*(lamNext lam2*lam2^418) in
 (Z.leb (b*deno j 20000) (a*(995*sixC)) &&
 Z.leb (a*(1005*sixC)) (b*deno j 24900))%bool.
Lemma test93 : pair_test 93 1=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Lemma test19 : pair_test 19 (lamT 1)=true.
Proof. vm_cast_no_check (eq_refl true). Qed.
