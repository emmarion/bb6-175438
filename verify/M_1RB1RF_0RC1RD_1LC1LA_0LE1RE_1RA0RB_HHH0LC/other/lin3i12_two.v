From L3 Require lin3e27_geo lin3e39_inst lin3e549_normal lin3e549_second lin3e554_source lin3e595_mass.
From Coq Require Import Arith Lia ZArith NArith.
From L3 Require Import lin3e27_geo lin3e39_inst lin3e549_second lin3e549_normal lin3e554_source.
Local Open Scope Z_scope.
Local Opaque lamT kapT lin3e227_upper.tollL.
Local Open Scope Z_scope.
Local Opaque Z.pow lin3e35_kap.P0K.
From L3 Require Import lin3e595_mass.
Local Open Scope Z_scope.
Local Opaque Z.pow lin3e35_kap.P0K lamT kapT lin3e227_upper.tollL lam3.
Lemma second_start k : (7<=k)%nat -> vL lam3 (kap3K k) (initialUpper k)=basePrice k.
Proof.
 intro K. rewrite initial_mass by lia. unfold regularPrice. rewrite Z.pow_0_r,Z.mul_1_l. reflexivity.
Qed.
